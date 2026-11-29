package main // main package so the program builds into an executable

import ( // standard library imports only
	"bufio"           // buffered reading so the PDF signature can be peeked
	"bytes"           // byte comparison helpers
	"crypto/sha256"   // hashing document URLs for unique filenames
	"encoding/base64" // decoding base64 bodies stored in the HAR file
	"encoding/hex"    // turning hashes into text
	"encoding/json"   // parsing HAR and OData JSON
	"fmt"             // formatting strings and errors
	"io"              // streaming and limited reads
	"log"             // built-in console logging
	"net"             // dialer settings for the HTTP client
	"net/http"        // HTTP client and headers
	"net/url"         // URL escaping and unescaping
	"os"              // files, directories and exit codes
	"path/filepath"   // building file paths
	"regexp"          // pattern matching on URLs and filenames
	"strings"         // string helpers
	"time"            // timeouts and delays
) // end of imports

const ( // fixed settings, since the program takes no user arguments
	harFilePath          = "mysds_henkel_com.har" // input HAR file located next to the program
	outputDirectoryPath  = "PDFs"                 // folder that receives the downloaded PDFs
	httpRequestTimeout   = 5 * time.Minute        // overall timeout for one HTTP request
	delayBetweenRequests = 200 * time.Millisecond // polite pause between requests
	maximumRedirects     = 10                     // redirect limit for the HTTP client
	maximumAPIBodyBytes  = 64 << 20               // upper bound for an API response body (64 MiB)
) // end of constants

// ---------------------------------------------------------------- logging

var applicationLogger = log.New(os.Stdout, "", log.LstdFlags|log.Lmicroseconds) // logger printing to the console with timestamps

func logDebug(format string, arguments ...interface{}) { // logs detailed debug information
	applicationLogger.Printf("[DEBUG] "+format, arguments...) // prints the message with a DEBUG tag
} // end of logDebug

func logInfo(format string, arguments ...interface{}) { // logs normal progress information
	applicationLogger.Printf("[INFO]  "+format, arguments...) // prints the message with an INFO tag
} // end of logInfo

func logWarn(format string, arguments ...interface{}) { // logs recoverable problems
	applicationLogger.Printf("[WARN]  "+format, arguments...) // prints the message with a WARN tag
} // end of logWarn

func logError(format string, arguments ...interface{}) { // logs failures
	applicationLogger.Printf("[ERROR] "+format, arguments...) // prints the message with an ERROR tag
} // end of logError

// ---------------------------------------------------------------- HAR file

type HARFile struct { // top level of a HAR file
	Log HARLog `json:"log"` // the "log" object
} // end of HARFile

type HARLog struct { // the HAR log object
	Entries []HAREntry `json:"entries"` // every recorded request/response pair
} // end of HARLog

type HAREntry struct { // one recorded request/response pair
	Request  HARRequest  `json:"request"`  // the recorded request
	Response HARResponse `json:"response"` // the recorded response
} // end of HAREntry

type HARHeader struct { // one HTTP header
	Name  string `json:"name"`  // header name
	Value string `json:"value"` // header value
} // end of HARHeader

type HARRequest struct { // recorded request details
	Method  string      `json:"method"`  // HTTP method
	URL     string      `json:"url"`     // complete request URL
	Headers []HARHeader `json:"headers"` // request headers
} // end of HARRequest

type HARResponse struct { // recorded response details
	Status  int        `json:"status"`  // HTTP status code
	Content HARContent `json:"content"` // response body information
} // end of HARResponse

type HARContent struct { // recorded response body
	MimeType string `json:"mimeType"` // body MIME type
	Text     string `json:"text"`     // body text (possibly base64)
	Encoding string `json:"encoding"` // "base64" when the text is encoded
} // end of HARContent

type PropertyValueSetRequest struct { // one unique PropertyValueSet URL found in the HAR
	URL          string      // complete original URL
	Headers      http.Header // headers that are safe to replay
	RecordedBody []byte      // response recorded in the HAR, used as a fallback
} // end of PropertyValueSetRequest

func loadHARFile(path string) (*HARFile, error) { // reads and parses the HAR file
	rawContent, err := os.ReadFile(path) // reads the whole HAR file
	if err != nil {                      // the file could not be read
		return nil, fmt.Errorf("reading HAR file %q: %w", path, err) // returns a descriptive error
	} // end of read error check
	var harFile HARFile                                          // target structure for parsing
	if err := json.Unmarshal(rawContent, &harFile); err != nil { // parses the JSON
		return nil, fmt.Errorf("parsing HAR file %q: %w", path, err) // returns a descriptive error
	} // end of parse error check
	return &harFile, nil // returns the parsed HAR file
} // end of loadHARFile

func (entry HAREntry) decodedResponseBody() []byte { // returns the recorded response body as bytes
	if entry.Response.Content.Text == "" { // nothing was recorded
		return nil // no body available
	} // end of empty check
	if strings.EqualFold(entry.Response.Content.Encoding, "base64") { // body is base64 encoded
		decoded, err := base64.StdEncoding.DecodeString(entry.Response.Content.Text) // decodes the body
		if err != nil {                                                              // decoding failed
			logWarn("could not base64-decode recorded response for %s: %v", entry.Request.URL, err) // reports the problem
			return nil                                                                              // no usable body
		} // end of decode error check
		return decoded // returns the decoded bytes
	} // end of base64 branch
	return []byte(entry.Response.Content.Text) // plain text body
} // end of decodedResponseBody

func buildReplayHeaders(recordedHeaders []HARHeader) http.Header { // keeps only headers that are safe to replay
	replayableHeaderNames := map[string]bool{ // allow-list of header names
		"accept":                true, // response format wanted
		"accept-language":       true, // preferred language
		"dataserviceversion":    true, // OData version header
		"maxdataserviceversion": true, // OData max version header
		"referer":               true, // page that issued the request
		"user-agent":            true, // browser identification
		"x-requested-with":      true, // AJAX marker header
	} // end of allow-list
	replayHeaders := http.Header{}           // result header set
	for _, header := range recordedHeaders { // loops over recorded headers
		if strings.HasPrefix(header.Name, ":") { // skips HTTP/2 pseudo headers
			continue // moves to the next header
		} // end of pseudo header check
		if replayableHeaderNames[strings.ToLower(header.Name)] { // header is on the allow-list
			replayHeaders.Set(header.Name, header.Value) // keeps the header
		} // end of allow-list check
	} // end of header loop
	return replayHeaders // returns the filtered headers
} // end of buildReplayHeaders

func collectPropertyValueSetRequests(entries []HAREntry) []PropertyValueSetRequest { // finds every unique PropertyValueSet URL
	seenURLs := map[string]bool{}          // remembers URLs already collected
	var requests []PropertyValueSetRequest // collected unique requests
	for _, entry := range entries {        // loops over all HAR entries
		if !strings.Contains(entry.Request.URL, "PropertyValueSet") { // ignores other endpoints
			continue // moves to the next entry
		} // end of endpoint check
		if seenURLs[entry.Request.URL] { // duplicate URL
			logDebug("duplicate PropertyValueSet URL ignored: %s", entry.Request.URL) // logs the duplicate
			continue                                                                  // skips the duplicate
		} // end of duplicate check
		seenURLs[entry.Request.URL] = true                                // marks the URL as seen
		logInfo("discovered PropertyValueSet URL: %s", entry.Request.URL) // logs the discovery
		requests = append(requests, PropertyValueSetRequest{              // stores the request
			URL:          entry.Request.URL,                         // complete original URL
			Headers:      buildReplayHeaders(entry.Request.Headers), // replayable headers
			RecordedBody: entry.decodedResponseBody(),               // recorded response for fallback
		}) // end of append
	} // end of entry loop
	return requests // returns the unique requests
} // end of collectPropertyValueSetRequests

func deriveGatewayBaseURL(entries []HAREntry) string { // finds the URL prefix in front of the entity set name
	for _, entitySetName := range []string{"PropertyValueSet", "DocContent2Set"} { // tries both entity sets in priority order
		for _, entry := range entries { // loops over all entries
			position := strings.Index(entry.Request.URL, entitySetName) // locates the entity set name
			if position > 0 {                                           // found in this URL
				return entry.Request.URL[:position] // returns everything before it, e.g. https://host/SAP_GATEWAY/
			} // end of position check
		} // end of entry loop
	} // end of entity set loop
	return "" // nothing found
} // end of deriveGatewayBaseURL

// ---------------------------------------------------------------- OData handling

func extractODataResults(responseBody []byte) ([]map[string]interface{}, error) { // supports OData v2 and v4 JSON shapes
	var root map[string]interface{}                             // decoded JSON root object
	if err := json.Unmarshal(responseBody, &root); err != nil { // parses the JSON
		return nil, fmt.Errorf("malformed JSON: %w", err) // reports malformed JSON
	} // end of parse check
	if dataNode, found := root["d"]; found { // OData v2 wrapper "d"
		switch typedNode := dataNode.(type) { // inspects the type of "d"
		case map[string]interface{}: // "d" is an object
			if resultsNode, hasResults := typedNode["results"]; hasResults { // has a results collection
				return convertToObjectList(resultsNode), nil // returns the collection items
			} // end of results check
			return []map[string]interface{}{typedNode}, nil // single entity response
		case []interface{}: // "d" is directly an array
			return convertToObjectList(typedNode), nil // returns the array items
		} // end of type switch
	} // end of "d" handling
	if valueNode, found := root["value"]; found { // OData v4 wrapper "value"
		return convertToObjectList(valueNode), nil // returns the collection items
	} // end of "value" handling
	return nil, fmt.Errorf("JSON does not contain an OData d.results or value collection") // unsupported shape
} // end of extractODataResults

func convertToObjectList(node interface{}) []map[string]interface{} { // converts a JSON array into a list of objects
	var objects []map[string]interface{}              // result list
	if list, isList := node.([]interface{}); isList { // node is an array
		for _, element := range list { // loops over array elements
			if object, isObject := element.(map[string]interface{}); isObject { // element is an object
				objects = append(objects, object) // keeps the object
			} // end of object check
		} // end of element loop
	} // end of array check
	return objects // returns the objects
} // end of convertToObjectList

func lookupStringField(object map[string]interface{}, fieldName string) (string, bool) { // case-insensitive string field lookup
	for key, value := range object { // loops over the object's keys
		if strings.EqualFold(key, fieldName) { // key matches ignoring case
			text, isText := value.(string) // only string values are accepted, preserving leading zeros
			return text, isText            // returns the value and whether it was a string
		} // end of key check
	} // end of key loop
	return "", false // field not present
} // end of lookupStringField

type DiscoveryContext struct { // remembers property values (countries, languages, ...) per application id
	valuesByApplication map[string]map[string][]string // appid -> UPPERCASE property -> ordered unique values
	applicationOrder    []string                       // application ids in order of first appearance
} // end of DiscoveryContext

func newDiscoveryContext() *DiscoveryContext { // creates an empty context
	return &DiscoveryContext{valuesByApplication: map[string]map[string][]string{}} // initialised map
} // end of newDiscoveryContext

func (context *DiscoveryContext) addPropertyRecord(record map[string]interface{}) { // stores one PropertyValueSet record
	applicationID, _ := lookupStringField(record, "Appid")             // application id of the record
	propertyName, hasProperty := lookupStringField(record, "Property") // property name, e.g. LAISO
	propertyValue, hasValue := lookupStringField(record, "Value")      // property value, e.g. EN
	if !hasProperty || !hasValue {                                     // record is not a property/value pair
		return // nothing to store
	} // end of validity check
	propertyName = strings.ToUpper(propertyName)                        // normalises the property name
	if _, known := context.valuesByApplication[applicationID]; !known { // first time this application id is seen
		context.valuesByApplication[applicationID] = map[string][]string{}         // creates its property map
		context.applicationOrder = append(context.applicationOrder, applicationID) // remembers the order
	} // end of new application handling
	for _, existingValue := range context.valuesByApplication[applicationID][propertyName] { // checks existing values
		if existingValue == propertyValue { // value already stored
			return // avoids duplicates
		} // end of duplicate check
	} // end of existing value loop
	context.valuesByApplication[applicationID][propertyName] = append(context.valuesByApplication[applicationID][propertyName], propertyValue) // stores the value
} // end of addPropertyRecord

func (context *DiscoveryContext) valuesFor(applicationID, propertyName string) []string { // returns stored values of a property
	return context.valuesByApplication[applicationID][strings.ToUpper(propertyName)] // looks up the values
} // end of valuesFor

func (context *DiscoveryContext) knownApplicationIDs() []string { // returns all application ids seen so far
	return context.applicationOrder // ordered list of application ids
} // end of knownApplicationIDs

// ---------------------------------------------------------------- document URLs

var documentFieldOrder = []string{"Appid", "Matnr", "Matnrcomp", "Subid", "Subidrep", "Subidcomp", "Sbgvid", "Laiso"} // key order of DocContent2Set

var ( // precompiled regular expressions
	documentKeyListPattern  = regexp.MustCompile(`DocContent2Set\(([^)]*)\)`) // captures the key list inside DocContent2Set(...)
	documentKeyValuePattern = regexp.MustCompile(`(\w+)='((?:[^']|'')*)'`)    // captures Name='Value' pairs
	unsafeFilenamePattern   = regexp.MustCompile(`[^A-Za-z0-9._-]+`)          // characters not allowed in filenames
) // end of regular expressions

type DocumentIdentifier map[string]string // field name -> value for one document

type DocumentCandidate struct { // a document URL ready to be downloaded
	URL        string             // complete document URL
	Identifier DocumentIdentifier // the keys the URL was built from
	Source     string             // where the identifiers were discovered
} // end of DocumentCandidate

func (identifier DocumentIdentifier) buildDocumentURL(gatewayBaseURL string) string { // builds the DocContent2Set URL
	keyValuePairs := make([]string, 0, len(documentFieldOrder)) // collects Name='Value' parts
	for _, fieldName := range documentFieldOrder {              // loops over the keys in the required order
		escapedValue := url.PathEscape(strings.ReplaceAll(identifier[fieldName], "'", "''"))   // doubles quotes, then URL-escapes
		keyValuePairs = append(keyValuePairs, fmt.Sprintf("%s='%s'", fieldName, escapedValue)) // empty values stay as ''
	} // end of field loop
	return gatewayBaseURL + "DocContent2Set(" + strings.Join(keyValuePairs, ",") + ")/DocContent2Data/$value" // assembles the final URL
} // end of buildDocumentURL

func canonicalDocumentFieldName(rawName string) (string, bool) { // maps any capitalisation to the canonical key name
	for _, fieldName := range documentFieldOrder { // loops over known keys
		if strings.EqualFold(fieldName, rawName) { // matches ignoring case
			return fieldName, true // returns the canonical name
		} // end of match check
	} // end of key loop
	return "", false // not a document key
} // end of canonicalDocumentFieldName

func parseDocumentIdentifierFromURL(rawURL string) (DocumentIdentifier, bool) { // extracts keys from a DocContent2Set URL in the HAR
	keyListMatch := documentKeyListPattern.FindStringSubmatch(rawURL) // finds the key list
	if keyListMatch == nil {                                          // not a DocContent2Set URL
		return nil, false // nothing to parse
	} // end of match check
	identifier := DocumentIdentifier{}                                                        // result identifier
	for _, pair := range documentKeyValuePattern.FindAllStringSubmatch(keyListMatch[1], -1) { // loops over Name='Value' pairs
		fieldName, known := canonicalDocumentFieldName(pair[1]) // normalises the key name
		if !known {                                             // unknown key
			continue // ignores it
		} // end of known check
		unescapedValue, err := url.PathUnescape(pair[2]) // decodes percent escapes
		if err != nil {                                  // decoding failed
			unescapedValue = pair[2] // keeps the raw value
		} // end of decode check
		identifier[fieldName] = strings.ReplaceAll(unescapedValue, "''", "'") // restores doubled quotes
	} // end of pair loop
	return identifier, len(identifier) > 0 // success only if something was found
} // end of parseDocumentIdentifierFromURL

func findDocumentIdentifiers(node interface{}, collected *[]DocumentIdentifier) { // recursively finds objects that carry document keys
	switch typedNode := node.(type) { // inspects the JSON node type
	case map[string]interface{}: // JSON object
		_, hasMaterial := lookupStringField(typedNode, "Matnr")  // has a material number
		_, hasSubstance := lookupStringField(typedNode, "Subid") // has a substance id
		if hasMaterial && hasSubstance {                         // looks like a document record
			identifier := DocumentIdentifier{}             // new identifier
			for _, fieldName := range documentFieldOrder { // copies every known key
				if value, found := lookupStringField(typedNode, fieldName); found { // key present as string
					identifier[fieldName] = value // keeps the exact value
				} // end of found check
			} // end of field loop
			*collected = append(*collected, identifier) // stores the identifier
		} // end of document record handling
		for _, childNode := range typedNode { // searches nested values
			findDocumentIdentifiers(childNode, collected) // recursion into the child
		} // end of child loop
	case []interface{}: // JSON array
		for _, childNode := range typedNode { // loops over elements
			findDocumentIdentifiers(childNode, collected) // recursion into the element
		} // end of element loop
	} // end of type switch
} // end of findDocumentIdentifiers

func expandIdentifier(identifier DocumentIdentifier, context *DiscoveryContext, expandLanguages bool) []DocumentIdentifier { // fills missing Appid/Laiso from API data
	applicationIDs := []string{identifier["Appid"]} // starts with the identifier's own Appid
	if identifier["Appid"] == "" {                  // Appid missing
		applicationIDs = context.knownApplicationIDs()                                                    // tries every known application id
		logDebug("document identifier has no Appid; trying all known application ids %v", applicationIDs) // logs the guess
	} // end of Appid check
	var expanded []DocumentIdentifier              // result list
	for _, applicationID := range applicationIDs { // loops over application ids
		languages := []string{identifier["Laiso"]}        // starts with the identifier's own language
		if identifier["Laiso"] == "" || expandLanguages { // language missing or variants requested
			for _, language := range context.valuesFor(applicationID, "LAISO") { // loops over known languages
				if language != identifier["Laiso"] { // avoids repeating the original
					languages = append(languages, language) // adds the language variant
				} // end of repeat check
			} // end of language loop
			if identifier["Laiso"] == "" && len(languages) > 1 { // original was empty and variants exist
				languages = languages[1:] // drops the empty placeholder
			} // end of placeholder removal
		} // end of language expansion
		for _, language := range languages { // creates one identifier per language
			copied := DocumentIdentifier{}       // independent copy
			for key, value := range identifier { // copies all fields
				copied[key] = value // copies one field
			} // end of copy loop
			copied["Appid"] = applicationID     // sets the application id
			copied["Laiso"] = language          // sets the language
			expanded = append(expanded, copied) // stores the copy
		} // end of language loop
	} // end of application loop
	return expanded // returns all variants
} // end of expandIdentifier

func buildFilename(candidate DocumentCandidate) string { // deterministic, filesystem-safe, unique filename
	var nameParts []string                                                                         // readable parts of the name
	for _, fieldName := range []string{"Appid", "Matnr", "Subid", "Subidrep", "Sbgvid", "Laiso"} { // fields used in the name
		if value := candidate.Identifier[fieldName]; value != "" { // skips empty values
			nameParts = append(nameParts, unsafeFilenamePattern.ReplaceAllString(value, "_")) // sanitises the part
		} // end of empty check
	} // end of field loop
	readablePart := strings.Join(nameParts, "_") // joins the parts
	if len(readablePart) > 150 {                 // keeps names reasonably short
		readablePart = readablePart[:150] // truncates the readable part
	} // end of length check
	urlDigest := sha256.Sum256([]byte(candidate.URL))   // hashes the full URL for uniqueness
	digestPart := hex.EncodeToString(urlDigest[:])[:10] // first 10 hex characters
	if readablePart == "" {                             // no identifier fields available
		return digestPart + ".pdf" // name consists of the hash only
	} // end of empty name check
	return readablePart + "_" + digestPart + ".pdf" // readable part plus hash
} // end of buildFilename

// ---------------------------------------------------------------- summary

type ExecutionSummary struct { // counters printed at the end
	HAREntriesInspected            int   // entries read from the HAR
	PropertyValueSetURLsDiscovered int   // unique PropertyValueSet URLs
	SuccessfulAPIRequests          int   // API requests that succeeded
	FailedAPIRequests              int   // API requests that failed
	APIRecordsProcessed            int   // records parsed from API responses
	UniqueDocumentURLsDiscovered   int   // unique document URLs
	ValidPDFDocumentsIdentified    int   // responses verified as PDF
	PDFsDownloaded                 int   // PDFs written to disk
	PDFsSkippedAlreadyExisting     int   // PDFs skipped because the file exists
	NonPDFResponsesSkipped         int   // responses that were not PDFs
	FailedDownloads                int   // downloads that failed
	TotalDownloadedBytes           int64 // total size of new PDFs
} // end of ExecutionSummary

func formatByteCount(byteCount int64) string { // human readable size
	const unit = 1024     // bytes per kibibyte
	if byteCount < unit { // small sizes stay in bytes
		return fmt.Sprintf("%d B", byteCount) // plain bytes
	} // end of small size check
	divisor, exponent := int64(unit), 0                                       // scaling factor and unit index
	for remaining := byteCount / unit; remaining >= unit; remaining /= unit { // finds the right unit
		divisor *= unit // scales up
		exponent++      // next unit
	} // end of scaling loop
	return fmt.Sprintf("%.2f %ciB", float64(byteCount)/float64(divisor), "KMGTPE"[exponent]) // formatted size
} // end of formatByteCount

func (summary *ExecutionSummary) print() { // prints the final report
	logInfo("==================== EXECUTION SUMMARY ====================")                                                                       // header line
	logInfo("HAR entries inspected:                 %d", summary.HAREntriesInspected)                                                            // HAR entries
	logInfo("PropertyValueSet URLs discovered:      %d", summary.PropertyValueSetURLsDiscovered)                                                 // API URLs
	logInfo("Successful API requests:               %d", summary.SuccessfulAPIRequests)                                                          // API successes
	logInfo("Failed API requests:                   %d", summary.FailedAPIRequests)                                                              // API failures
	logInfo("API response records processed:        %d", summary.APIRecordsProcessed)                                                            // API records
	logInfo("Unique PDF document URLs discovered:   %d", summary.UniqueDocumentURLsDiscovered)                                                   // document URLs
	logInfo("Valid PDF documents identified:        %d", summary.ValidPDFDocumentsIdentified)                                                    // valid PDFs
	logInfo("PDFs downloaded:                       %d", summary.PDFsDownloaded)                                                                 // downloaded PDFs
	logInfo("PDFs skipped (already exist):          %d", summary.PDFsSkippedAlreadyExisting)                                                     // existing PDFs
	logInfo("Non-PDF responses skipped:             %d", summary.NonPDFResponsesSkipped)                                                         // non-PDF responses
	logInfo("Failed downloads:                      %d", summary.FailedDownloads)                                                                // failed downloads
	logInfo("Total size of downloaded PDFs:         %s (%d bytes)", formatByteCount(summary.TotalDownloadedBytes), summary.TotalDownloadedBytes) // total size
	logInfo("===========================================================")                                                                       // footer line
} // end of print

// ---------------------------------------------------------------- downloading

var pdfSignature = []byte("%PDF-") // every real PDF starts with these bytes

func (application *Application) buildDocumentHeaders() http.Header { // headers used for PDF requests
	documentHeaders := application.baseHeaders.Clone() // copies the headers recorded in the HAR
	if documentHeaders == nil {                        // nothing recorded
		documentHeaders = http.Header{} // starts with an empty set
	} // end of nil check
	documentHeaders.Del("DataServiceVersion")                  // OData header is not needed for $value
	documentHeaders.Del("MaxDataServiceVersion")               // OData header is not needed for $value
	documentHeaders.Set("Accept", "application/pdf,*/*;q=0.8") // asks for PDF content
	return documentHeaders                                     // returns the headers
} // end of buildDocumentHeaders

func (application *Application) downloadDocument(candidate DocumentCandidate) { // validates and downloads one document
	filename := buildFilename(candidate)                                        // deterministic filename
	finalPath := filepath.Join(application.config.OutputDirectory, filename)    // full destination path
	logInfo("document URL: %s", candidate.URL)                                  // logs the URL
	logDebug("generated filename: %s (source: %s)", filename, candidate.Source) // logs the filename and origin

	if existingInfo, err := os.Stat(finalPath); err == nil && existingInfo.Size() > 0 { // file already downloaded
		logInfo("SKIPPED (already exists): %s, size %d bytes", filename, existingInfo.Size()) // logs the skip
		application.summary.PDFsSkippedAlreadyExisting++                                      // counts the skip
		return                                                                                // nothing more to do
	} // end of existing file check

	request, err := http.NewRequest(http.MethodGet, candidate.URL, nil) // builds the GET request
	if err != nil {                                                     // request could not be built
		logError("could not build request for %s: %v", candidate.URL, err) // logs the failure
		application.summary.FailedDownloads++                              // counts the failure
		return                                                             // gives up on this document
	} // end of request build check
	request.Header = application.buildDocumentHeaders() // attaches the headers

	response, err := application.client.Do(request) // sends the request (redirects are followed)
	if err != nil {                                 // network failure
		logError("request failed for %s: %v", candidate.URL, err) // logs the failure
		application.summary.FailedDownloads++                     // counts the failure
		return                                                    // gives up on this document
	} // end of request check
	defer response.Body.Close() // always closes the response body

	contentType := response.Header.Get("Content-Type")                                                                       // reads the content type
	logInfo("HTTP status: %s | Content-Type: %q | Content-Length: %d", response.Status, contentType, response.ContentLength) // logs response details
	if response.Request != nil && response.Request.URL.String() != candidate.URL {                                           // a redirect happened
		logDebug("final URL after redirects: %s", response.Request.URL.String()) // logs the final URL
	} // end of redirect log
	if response.StatusCode != http.StatusOK { // HTTP error
		logError("unexpected HTTP status %d for %s", response.StatusCode, candidate.URL) // logs the error
		application.summary.FailedDownloads++                                            // counts the failure
		return                                                                           // gives up on this document
	} // end of status check

	bufferedBody := bufio.NewReaderSize(response.Body, 64*1024) // buffered reader allowing a peek
	leadingBytes, _ := bufferedBody.Peek(64)                    // looks at the first bytes without consuming them
	if !bytes.HasPrefix(leadingBytes, pdfSignature) {           // not a PDF
		logWarn("NOT A PDF, skipped (no %%PDF- signature). Content-Type %q, first bytes: %q", contentType, leadingBytes) // logs the skip
		application.summary.NonPDFResponsesSkipped++                                                                     // counts the skip
		return                                                                                                           // nothing to save
	} // end of signature check
	loweredContentType := strings.ToLower(contentType)                                                         // normalises the content type
	if !strings.Contains(loweredContentType, "pdf") && !strings.Contains(loweredContentType, "octet-stream") { // unexpected header
		logWarn("PDF signature found although Content-Type is %q; trusting the file signature", contentType) // warns about the mismatch
	} // end of content type check
	logDebug("valid PDF signature found") // confirms validity

	writtenBytes, err := application.streamToFile(bufferedBody, finalPath, response.ContentLength) // streams the body to disk
	if err != nil {                                                                                // download failed
		logError("download failed for %s: %v", candidate.URL, err) // logs the failure
		application.summary.FailedDownloads++                      // counts the failure
		return                                                     // gives up on this document
	} // end of stream check
	if writtenBytes == 0 { // the final file appeared concurrently
		return // nothing new was written
	} // end of concurrent file check
	application.summary.ValidPDFDocumentsIdentified++                // counts the valid PDF
	application.summary.PDFsDownloaded++                             // counts the download
	application.summary.TotalDownloadedBytes += writtenBytes         // adds to the total size
	logInfo("DOWNLOADED: %s, size %d bytes", filename, writtenBytes) // logs the success
} // end of downloadDocument

func (application *Application) streamToFile(source io.Reader, finalPath string, expectedLength int64) (int64, error) { // safe streaming download
	temporaryFile, err := os.CreateTemp(application.config.OutputDirectory, "download-*.part") // temporary file in the output folder
	if err != nil {                                                                            // creation failed
		return 0, fmt.Errorf("creating temporary file: %w", err) // reports the error
	} // end of create check
	temporaryPath := temporaryFile.Name() // remembers the temporary path
	completed := false                    // becomes true once the file was renamed
	defer func() {                        // cleanup that runs on every exit
		if !completed { // download did not finish
			temporaryFile.Close()                                 // closes the file handle
			os.Remove(temporaryPath)                              // deletes the partial file
			logDebug("temporary file removed: %s", temporaryPath) // logs the cleanup
		} // end of cleanup check
	}() // end of deferred cleanup

	writtenBytes, err := io.Copy(temporaryFile, source) // streams the body directly to disk
	if err != nil {                                     // interrupted download
		return 0, fmt.Errorf("streaming body to disk: %w", err) // reports the error
	} // end of copy check
	if expectedLength > 0 && writtenBytes != expectedLength { // size does not match Content-Length
		return 0, fmt.Errorf("incomplete download: received %d of %d bytes", writtenBytes, expectedLength) // reports truncation
	} // end of length check
	if err := temporaryFile.Sync(); err != nil { // flushes data to disk
		return 0, fmt.Errorf("syncing temporary file: %w", err) // reports the error
	} // end of sync check
	if !endsWithPDFTrailer(temporaryFile, writtenBytes) { // no end-of-file marker found
		logWarn("no %%%%EOF marker in the last 1 KiB of %s; file may have trailing data", finalPath) // warns only
	} // end of trailer check
	if err := temporaryFile.Close(); err != nil { // closes the file
		return 0, fmt.Errorf("closing temporary file: %w", err) // reports the error
	} // end of close check
	if _, statErr := os.Stat(finalPath); statErr == nil { // final file exists already
		logWarn("final file appeared during download, not overwriting: %s", finalPath) // never overwrites
		return 0, nil                                                                  // signals that nothing was written
	} // end of overwrite check
	if err := os.Rename(temporaryPath, finalPath); err != nil { // atomically publishes the file
		return 0, fmt.Errorf("renaming temporary file: %w", err) // reports the error
	} // end of rename check
	completed = true         // prevents cleanup from deleting the final file
	return writtenBytes, nil // returns the size
} // end of streamToFile

func endsWithPDFTrailer(file *os.File, fileSize int64) bool { // checks for %%EOF near the end of the file
	tailSize := int64(1024)  // number of bytes to inspect
	if fileSize < tailSize { // small file
		tailSize = fileSize // inspects the whole file
	} // end of size check
	tailBytes := make([]byte, tailSize)                                                   // buffer for the tail
	if _, err := file.ReadAt(tailBytes, fileSize-tailSize); err != nil && err != io.EOF { // reads the tail
		return false // unreadable tail
	} // end of read check
	return bytes.Contains(tailBytes, []byte("%%EOF")) // true when the marker exists
} // end of endsWithPDFTrailer

// ---------------------------------------------------------------- application workflow

type Config struct { // runtime settings
	HARFilePath     string        // HAR input path
	OutputDirectory string        // download folder
	RequestTimeout  time.Duration // timeout per HTTP request
	RequestDelay    time.Duration // pause between requests
} // end of Config

type Application struct { // shared state of one run
	config      Config            // settings
	client      *http.Client      // single reused HTTP client
	summary     *ExecutionSummary // counters
	context     *DiscoveryContext // property values from the API
	baseHeaders http.Header       // headers recorded in the HAR
} // end of Application

func newHTTPClient(timeout time.Duration) *http.Client { // creates the single configured HTTP client
	transport := &http.Transport{ // custom transport with timeouts
		Proxy:                 http.ProxyFromEnvironment,                                                         // honours proxy environment variables
		DialContext:           (&net.Dialer{Timeout: 15 * time.Second, KeepAlive: 30 * time.Second}).DialContext, // connection timeout
		TLSHandshakeTimeout:   15 * time.Second,                                                                  // TLS timeout
		ResponseHeaderTimeout: 45 * time.Second,                                                                  // wait limit for response headers
		MaxIdleConnsPerHost:   4,                                                                                 // connection reuse
	} // end of transport
	return &http.Client{ // the client
		Transport: transport, // uses the transport above
		Timeout:   timeout,   // overall request timeout
		CheckRedirect: func(redirectRequest *http.Request, previousRequests []*http.Request) error { // redirect policy
			if len(previousRequests) >= maximumRedirects { // too many redirects
				return fmt.Errorf("stopped after %d redirects", maximumRedirects) // aborts the request
			} // end of redirect limit check
			logDebug("redirect #%d to %s", len(previousRequests), redirectRequest.URL) // logs the redirect
			return nil                                                                 // follows the redirect
		}, // end of redirect policy
	} // end of client
} // end of newHTTPClient

func runApplication(config Config) (*ExecutionSummary, error) { // runs the complete workflow
	application := &Application{ // builds the shared state
		config:  config,                               // settings
		client:  newHTTPClient(config.RequestTimeout), // reusable client
		summary: &ExecutionSummary{},                  // empty counters
		context: newDiscoveryContext(),                // empty context
	} // end of state

	logInfo("reading HAR file: %s", config.HARFilePath) // announces the input
	harFile, err := loadHARFile(config.HARFilePath)     // reads the HAR file
	if err != nil {                                     // HAR file unusable
		return application.summary, err // stops with the error
	} // end of HAR check
	application.summary.HAREntriesInspected = len(harFile.Log.Entries)            // records the entry count
	logInfo("HAR entries inspected: %d", application.summary.HAREntriesInspected) // logs the entry count

	if err := os.MkdirAll(config.OutputDirectory, 0o755); err != nil { // creates the PDFs folder if missing
		return application.summary, fmt.Errorf("creating output directory: %w", err) // stops with the error
	} // end of directory check
	logInfo("output directory ready: %s", config.OutputDirectory) // confirms the folder

	requests := collectPropertyValueSetRequests(harFile.Log.Entries)   // finds unique PropertyValueSet URLs
	application.summary.PropertyValueSetURLsDiscovered = len(requests) // records the count
	logInfo("unique PropertyValueSet URLs: %d", len(requests))         // logs the count
	if len(requests) > 0 {                                             // at least one request exists
		application.baseHeaders = requests[0].Headers // reuses its headers for PDF requests
	} // end of header reuse

	apiRecords := application.requestPropertyValueSets(requests) // calls every API URL
	for _, record := range apiRecords {                          // loops over all records
		application.context.addPropertyRecord(record) // stores countries, languages, ...
	} // end of record loop
	for _, applicationID := range application.context.knownApplicationIDs() { // loops over application ids
		logDebug("application %q: %d RVLID values, languages %v", applicationID, // logs what was learned
			len(application.context.valuesFor(applicationID, "RVLID")), // number of country values
			application.context.valuesFor(applicationID, "LAISO"))      // language values
	} // end of application loop

	gatewayBaseURL := deriveGatewayBaseURL(harFile.Log.Entries)                                  // derives the gateway prefix from the HAR
	logInfo("gateway base URL derived from HAR: %q", gatewayBaseURL)                             // logs the prefix
	candidates := application.discoverDocuments(harFile.Log.Entries, apiRecords, gatewayBaseURL) // builds all document URLs
	application.summary.UniqueDocumentURLsDiscovered = len(candidates)                           // records the count
	logInfo("unique PDF document URLs discovered: %d", len(candidates))                          // logs the count
	if len(candidates) == 0 {                                                                    // nothing to download
		logWarn("no document identifiers (Matnr/Subid/...) were found in the HAR file or in the API responses.")                                  // explains why
		logWarn("record a HAR while searching for a product and opening an SDS so the search request and a DocContent2Set request are captured.") // explains the fix
	} // end of empty check

	for index, candidate := range candidates { // processes every document
		logInfo("--- document %d of %d ---", index+1, len(candidates)) // progress line
		application.downloadDocument(candidate)                        // validates and downloads it
		time.Sleep(config.RequestDelay)                                // pauses between requests
	} // end of document loop
	return application.summary, nil // returns the counters
} // end of runApplication

func (application *Application) requestPropertyValueSets(requests []PropertyValueSetRequest) []map[string]interface{} { // calls every PropertyValueSet URL
	var allRecords []map[string]interface{} // all collected records
	for index, request := range requests {  // loops over the URLs
		logInfo("API request %d of %d: GET %s", index+1, len(requests), request.URL) // progress line
		records, err := application.fetchRecords(request)                            // performs the live request
		if err != nil {                                                              // request or parsing failed
			application.summary.FailedAPIRequests++ // counts the failure
			logError("API request failed: %v", err) // logs the failure
			if len(request.RecordedBody) == 0 {     // no recorded fallback
				continue // moves to the next URL
			} // end of fallback availability check
			logWarn("using the response recorded in the HAR file instead") // announces the fallback
			records, err = extractODataResults(request.RecordedBody)       // parses the recorded response
			if err != nil {                                                // recorded response also unusable
				logError("recorded response is unusable: %v", err) // logs the problem
				continue                                           // moves to the next URL
			} // end of fallback parse check
		} else { // live request worked
			application.summary.SuccessfulAPIRequests++ // counts the success
		} // end of success handling
		logDebug("records in response: %d", len(records))       // logs the record count
		application.summary.APIRecordsProcessed += len(records) // adds to the total
		allRecords = append(allRecords, records...)             // keeps the records
		time.Sleep(application.config.RequestDelay)             // pauses between requests
	} // end of request loop
	return allRecords // returns every record
} // end of requestPropertyValueSets

func (application *Application) fetchRecords(propertyRequest PropertyValueSetRequest) ([]map[string]interface{}, error) { // one live API call
	request, err := http.NewRequest(http.MethodGet, propertyRequest.URL, nil) // builds the GET request
	if err != nil {                                                           // request could not be built
		return nil, fmt.Errorf("building request: %w", err) // reports the error
	} // end of build check
	request.Header = propertyRequest.Headers.Clone() // replays the recorded headers
	if request.Header == nil {                       // no headers recorded
		request.Header = http.Header{} // starts with an empty set
	} // end of nil check
	if request.Header.Get("Accept") == "" { // no Accept header recorded
		request.Header.Set("Accept", "application/json") // asks for JSON
	} // end of Accept check
	response, err := application.client.Do(request) // sends the request
	if err != nil {                                 // network failure
		return nil, err // reports the error
	} // end of send check
	defer response.Body.Close()                                                                         // always closes the body
	logInfo("HTTP status: %s | Content-Type: %q", response.Status, response.Header.Get("Content-Type")) // logs response details
	if response.StatusCode < 200 || response.StatusCode > 299 {                                         // HTTP error
		bodyPreview, _ := io.ReadAll(io.LimitReader(response.Body, 300))               // reads a short preview for the log
		return nil, fmt.Errorf("HTTP status %d: %q", response.StatusCode, bodyPreview) // reports the error
	} // end of status check
	responseBody, err := io.ReadAll(io.LimitReader(response.Body, maximumAPIBodyBytes)) // reads the JSON body with a size cap
	if err != nil {                                                                     // read failure
		return nil, fmt.Errorf("reading response body: %w", err) // reports the error
	} // end of read check
	logDebug("response body size: %d bytes", len(responseBody)) // logs the size
	return extractODataResults(responseBody)                    // parses the OData JSON
} // end of fetchRecords

func (application *Application) discoverDocuments(entries []HAREntry, apiRecords []map[string]interface{}, gatewayBaseURL string) []DocumentCandidate { // builds all unique document URLs
	seenURLs := map[string]bool{}                                                                  // remembers URLs already added
	var candidates []DocumentCandidate                                                             // result list
	addCandidates := func(identifiers []DocumentIdentifier, source string, expandLanguages bool) { // helper that adds identifiers
		for _, identifier := range identifiers { // loops over identifiers
			for _, expanded := range expandIdentifier(identifier, application.context, expandLanguages) { // fills Appid/Laiso
				documentURL := expanded.buildDocumentURL(gatewayBaseURL) // builds the URL
				if seenURLs[documentURL] {                               // duplicate URL
					continue // skips it
				} // end of duplicate check
				seenURLs[documentURL] = true                                                                               // marks it as seen
				logInfo("discovered document URL (%s): %s", source, documentURL)                                           // logs the discovery
				candidates = append(candidates, DocumentCandidate{URL: documentURL, Identifier: expanded, Source: source}) // stores the candidate
			} // end of expansion loop
		} // end of identifier loop
	} // end of addCandidates

	for _, entry := range entries { // source 1 and 2: the HAR entries
		if strings.Contains(entry.Request.URL, "DocContent2Set(") { // a document request recorded in the HAR
			if identifier, found := parseDocumentIdentifierFromURL(entry.Request.URL); found { // reads its keys
				addCandidates([]DocumentIdentifier{identifier}, "HAR request URL", true) // adds it, repeated per language
			} // end of parse check
			continue // moves to the next entry
		} // end of document URL handling
		if strings.Contains(entry.Request.URL, "PropertyValueSet") { // property lists never hold document keys
			continue // moves to the next entry
		} // end of property list check
		responseBody := entry.decodedResponseBody()                                  // recorded response body
		var decoded interface{}                                                      // generic JSON value
		if len(responseBody) == 0 || json.Unmarshal(responseBody, &decoded) != nil { // empty or not JSON
			continue // moves to the next entry
		} // end of JSON check
		var identifiers []DocumentIdentifier           // identifiers found in this body
		findDocumentIdentifiers(decoded, &identifiers) // searches the JSON
		if len(identifiers) > 0 {                      // something found
			logDebug("%d document records found in HAR response for %s", len(identifiers), entry.Request.URL) // logs the finding
		} // end of finding log
		addCandidates(identifiers, "HAR response body", false) // adds them
	} // end of entry loop

	var apiIdentifiers []DocumentIdentifier // identifiers found in live API responses
	for _, record := range apiRecords {     // source 3: live API records
		findDocumentIdentifiers(record, &apiIdentifiers) // searches each record
	} // end of record loop
	addCandidates(apiIdentifiers, "API response", false) // adds them
	return candidates                                    // returns all unique candidates
} // end of discoverDocuments

// ---------------------------------------------------------------- entry point

func main() { // program entry point, no command line arguments are used
	config := Config{ // fixed configuration
		HARFilePath:     harFilePath,          // input HAR file
		OutputDirectory: outputDirectoryPath,  // output folder
		RequestTimeout:  httpRequestTimeout,   // request timeout
		RequestDelay:    delayBetweenRequests, // pause between requests
	} // end of configuration
	summary, err := runApplication(config) // runs the workflow
	if summary != nil {                    // counters are available
		summary.print() // prints the final summary
	} // end of summary check
	if err != nil { // a fatal error occurred
		logError("application stopped: %v", err) // logs the error
		os.Exit(1)                               // exits with a failure code
	} // end of error check
} // end of main
