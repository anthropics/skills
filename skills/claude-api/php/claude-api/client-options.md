# Client Options - PHP

## Timeouts and retries

`new Client()` has no `timeout:` or `maxRetries:` argument: both are options in `requestOptions:`. The SDK doesn't enforce `'timeout'`, so that option alone has no effect. A real timeout is set on the HTTP client:

```php
use Anthropic\Client;
use GuzzleHttp\Client as GuzzleClient;

$client = new Client(requestOptions: [
    'transporter' => new GuzzleClient(['timeout' => 5.0]),  // seconds
    'maxRetries' => 2,  // the default
]);
```

`requestOptions:` also works per request, on `create()` and the other methods. A timed-out attempt is retried, so wall-clock time can reach the timeout times (`maxRetries` + 1), plus backoff. The call then throws `Anthropic\Core\Exceptions\APIConnectionException`. On `createStream()` the timeout limits only the wait for the response to start. To set it per request there, use `'streamingTransporter' => new GuzzleClient(['timeout' => 5.0, 'stream' => true])`: `'transporter'` is ignored, and without `'stream' => true` nothing arrives until the whole response has, and the timeout limits the whole stream. To limit a stall mid-stream, also set `'read_timeout'` on the Guzzle client; that error comes from the HTTP client, not the SDK.

## Request headers

For a key that isn't scoped to one workspace, pass `workspaceID:` on each `create()` call, or set the header for the whole client with a middleware. The middleware's header also reaches the tool runner and the Managed Agents methods, and a `workspaceID:` on a call still wins over it. Don't use the client's `extraHeaders` for this: the tool runner and the Managed Agents methods send their own `extraHeaders`, which replace the client's.

```php
use Psr\Http\Message\RequestInterface;
use Psr\Http\Message\ResponseInterface;

$workspaceMiddleware = function (RequestInterface $request, callable $next): ResponseInterface {
    if (!$request->hasHeader('anthropic-workspace-id')) {
        $request = $request->withHeader('anthropic-workspace-id', 'wrkspc_...');
    }

    return $next($request);
};

$client = new Client(requestOptions: ['middleware' => [$workspaceMiddleware]]);
```

## Raw responses and headers

`->raw` returns the HTTP response. Its methods take one array of the usual camelCase keys, not named arguments, and `parse()` gives the normal result:

```php
$response = $client->messages->raw->create([
    'model' => 'claude-opus-5-5',
    'maxTokens' => 1024,
    'messages' => [['role' => 'user', 'content' => 'Hello']],
]);

echo $response->getHeaderLine('anthropic-ratelimit-requests-remaining'), "\n";
echo $response->getHeaderLine('anthropic-ratelimit-tokens-reset'), "\n";
$message = $response->parse();
```

`$client->beta->messages->raw` works the same way, with `'betas'` as a key. There is no `withRawResponse()`. On an error, read the headers from the exception's `$e->response`.

## List paging

A list call returns a page, and `foreach` over a page yields pages, not items. Use `pagingEachItem()` to fetch every item, or `getItems()` for the current page only:

```php
foreach ($client->models->list()->pagingEachItem() as $model) {
    echo $model->id, "\n";
}
```

`$client->models->retrieve($id)` fetches one model; its `maxInputTokens` is the context window.
