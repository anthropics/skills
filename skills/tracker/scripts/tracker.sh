#!/usr/bin/env bash
# tracker.sh - zero-dependency transport for the universal tracker skill.
# Uses curl; parses JSON with jq when present, else python3.
set -euo pipefail

CRED_FILE="${TRACKER_CRED_FILE:-$HOME/.config/tracker/credentials}"
BIND_FILE=".tracker.yml"

die() { echo "tracker: $*" >&2; exit 1; }

# --- config resolution: env > .tracker.yml > credentials file ---------------
cfg() { # cfg KEY -> prints value from binding file
  local key="$1"
  [ -f "$BIND_FILE" ] || return 1
  sed -n "s/^${key}:[[:space:]]*//p" "$BIND_FILE" | head -1 | tr -d '"'
}

load_creds() {
  [ -f "$CRED_FILE" ] || return 0
  # shellcheck disable=SC1090
  . "$CRED_FILE"
}

resolve() { # sets BACKEND URL TOKEN USER EMAIL
  load_creds
  BACKEND="${TRACKER_BACKEND:-$(cfg backend || true)}"
  URL="${TRACKER_URL:-$(cfg url || true)}"
  TOKEN="${TRACKER_TOKEN:-${JIRA_TOKEN:-}}"
  USER_="${TRACKER_USER:-}"
  EMAIL="${TRACKER_EMAIL:-${JIRA_EMAIL:-}}"
  [ -n "$BACKEND" ] || return 1
  # local-md needs no URL; every hosted backend does
  if [ "$BACKEND" = local-md ]; then URL="${URL:-local}"; return 0; fi
  [ -n "$URL" ] || return 1
}

jsonget() { # jsonget <expr> - jq path or python3 fallback
  if command -v jq >/dev/null 2>&1; then
    jq -r "$1"
  else
    python3 -c '
import json,sys
d=json.load(sys.stdin)
expr=sys.argv[1]
for part in expr.strip(".").split("."):
    if part: d=d[int(part)] if part.isdigit() else d.get(part)
    if d is None: break
print(d if d is not None else "")' "$1"
  fi
}

api() { # api METHOD PATH [data-json-file]
  local method="$1" path="$2" data="${3:-}"
  local url="${URL%/}$path"
  local args=(-sS -X "$method" -H "Content-Type: application/json")
  case "$BACKEND" in
    jira-cloud) args+=(-u "$EMAIL:$TOKEN") ;;
    jira-server|github) args+=(-H "Authorization: Bearer $TOKEN") ;;
    gitlab) args+=(-H "PRIVATE-TOKEN: $TOKEN") ;;
  esac
  [ -n "$data" ] && args+=(-d @"$data")
  curl "${args[@]}" "$url"
}

# --- commands ----------------------------------------------------------------

cmd_config() {
  if resolve; then
    echo "backend=$BACKEND url=$URL source=resolved"
    [ -f "$BIND_FILE" ] && echo "binding=$BIND_FILE"
    [ -f "$CRED_FILE" ] && echo "credentials=$CRED_FILE"
  else
    echo "unconfigured: run 'tracker.sh setup <url> <token> [email]'"
    exit 2
  fi
}

cmd_setup() {
  local url="${1:?usage: setup <url> <token> [email]}" token="${2:?}" email="${3:-}"
  local backend
  if [[ "$url" == *.atlassian.net* ]]; then
    backend=jira-cloud
  elif curl -sS -o /dev/null -w '%{http_code}' "$url/api/v4/version" -H "PRIVATE-TOKEN: $token" 2>/dev/null | grep -q 200; then
    backend=gitlab
  elif [[ "$url" == *github.com* || "$url" == *github.* ]]; then
    backend=github
  else
    # probe jira serverInfo to split cloud vs server
    local st
    st=$(curl -sS "$url/rest/api/2/serverInfo" -u ":$token" 2>/dev/null \
         | jsonget '.deploymentType')
    [ "$st" = "Cloud" ] && backend=jira-cloud || backend=jira-server
  fi
  mkdir -p "$(dirname "$CRED_FILE")"
  umask 077
  { echo "export TRACKER_TOKEN='$token'";
    [ -n "$email" ] && echo "export TRACKER_EMAIL='$email'"; } > "$CRED_FILE"
  chmod 600 "$CRED_FILE"
  printf 'backend: %s\nurl: %s\n' "$backend" "$url" > "$BIND_FILE"
  echo "configured backend=$backend url=$url (credentials: $CRED_FILE, chmod 600)"
}

cmd_get() {
  resolve || die "unconfigured"
  local key="${1:?usage: get <KEY>}"
  case "$BACKEND" in
    jira-cloud)  api GET "/rest/api/3/issue/$key?fields=summary,status,assignee,comment" ;;
    jira-server) api GET "/rest/api/2/issue/$key?fields=summary,status,assignee,comment" ;;
    gitlab)      api GET "/api/v4/projects/$(cfg project_id)/issues/$key" ;;
    github)      api GET "/repos/$(cfg repo)/issues/$key" ;;
    local-md)    cat ".tracker/issues/$key.md" ;;
  esac
}

cmd_comment() {
  resolve || die "unconfigured"
  local key="${1:?usage: comment <KEY> <body-file>}" body="${2:?}"
  [ -f "$body" ] || die "body file not found: $body"
  local payload="$body"
  case "$BACKEND" in
    jira-cloud)
      # caller must supply an ADF JSON file for cloud; markdown is rejected
      payload="$body"
      api POST "/rest/api/3/issue/$key/comment" "$payload" ;;
    jira-server)
      local f; f=$(mktemp)
      python3 -c 'import json,sys; print(json.dumps({"body": open(sys.argv[1]).read()}))' "$body" > "$f"
      api POST "/rest/api/2/issue/$key/comment" "$f"; rm -f "$f" ;;
    gitlab)
      local f; f=$(mktemp)
      python3 -c 'import json,sys; print(json.dumps({"body": open(sys.argv[1]).read()}))' "$body" > "$f"
      api POST "/api/v4/projects/$(cfg project_id)/issues/$key/notes" "$f"; rm -f "$f" ;;
    github)
      local f; f=$(mktemp)
      python3 -c 'import json,sys; print(json.dumps({"body": open(sys.argv[1]).read()}))' "$body" > "$f"
      api POST "/repos/$(cfg repo)/issues/$key/comments" "$f"; rm -f "$f" ;;
    local-md)
      local t=".tracker/issues/$key.md"
      grep -q '^## Comments' "$t" 2>/dev/null || printf '\n## Comments\n' >> "$t"
      printf '\n### %s %s\n\n' "$(date +%F)" "${USER:-agent}" >> "$t"
      cat "$body" >> "$t" ;;
  esac
  echo "posted to $key"
}

cmd_transitions() {
  resolve || die "unconfigured"
  local key="${1:?usage: transitions <KEY>}"
  case "$BACKEND" in
    jira-cloud)  api GET "/rest/api/3/issue/$key/transitions" | jsonget '.transitions[].name' ;;
    jira-server) api GET "/rest/api/2/issue/$key/transitions" | jsonget '.transitions[].name' ;;
    gitlab|github) echo "close"; echo "reopen" ;;
    local-md)    echo "todo in-progress in-review done" ;;
  esac
}

cmd_transition() {
  resolve || die "unconfigured"
  local key="${1:?}" name="${2:?}"
  case "$BACKEND" in
    jira-cloud|jira-server)
      local ver=2; [ "$BACKEND" = jira-cloud ] && ver=3
      local id
      id=$(api GET "/rest/api/$ver/issue/$key/transitions" \
           | jsonget ".transitions[] | select(.to.name==\"$name\" or .name==\"$name\") | .id" \
           | head -1)
      [ -n "$id" ] || die "no transition matching '$name'"
      local f; f=$(mktemp)
      printf '{"transition":{"id":"%s"}}' "$id" > "$f"
      api POST "/rest/api/$ver/issue/$key/transitions" "$f"; rm -f "$f" ;;
    gitlab)
      local f; f=$(mktemp)
      case "$name" in done|close) echo '{"state_event":"close"}' > "$f";; *) echo '{"state_event":"reopen"}' > "$f";; esac
      api PUT "/api/v4/projects/$(cfg project_id)/issues/$key" "$f"; rm -f "$f" ;;
    github)
      local f; f=$(mktemp)
      case "$name" in done|close) echo '{"state":"closed"}' > "$f";; *) echo '{"state":"open"}' > "$f";; esac
      api PATCH "/repos/$(cfg repo)/issues/$key" "$f"; rm -f "$f" ;;
    local-md)
      sed -i "s/^status:.*/status: $name/" ".tracker/issues/$key.md" ;;
  esac
  echo "transitioned $key -> $name"
}

cmd_log() {
  local key="${1:?usage: log <KEY>  (entry text on stdin)}"
  mkdir -p .tracker
  { echo "## $(date +'%F %T')"; cat; echo; } >> ".tracker/$key.md"
  echo "logged to .tracker/$key.md"
}

case "${1:-help}" in
  config)      cmd_config ;;
  setup)       shift; cmd_setup "$@" ;;
  get)         shift; cmd_get "$@" ;;
  comment)     shift; cmd_comment "$@" ;;
  transitions) shift; cmd_transitions "$@" ;;
  transition)  shift; cmd_transition "$@" ;;
  log)         shift; cmd_log "$@" ;;
  *) echo "usage: tracker.sh {config|setup|get|comment|transitions|transition|log}" ;;
esac
