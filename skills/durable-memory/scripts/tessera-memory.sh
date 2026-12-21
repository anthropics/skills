#!/usr/bin/env bash
# tessera-memory.sh — tiny wrapper around the tessera CLI for durable-memory skills.
# Usage:
#   tessera-memory.sh read <path>                 print a stored file to stdout
#   tessera-memory.sh write <path>                upload stdin to <path> (--json)
#   tessera-memory.sh list [prefix]               JSON list (tessera list --json)
#   tessera-memory.sh search <pattern> [--content] JSON search (tessera find --json)
set -euo pipefail

usage() {
  sed -n '2,7p' "$0" | sed 's/^# \{0,1\}//' >&2
  exit 2
}

[ $# -ge 1 ] || usage
cmd="$1"
shift

tmp=""
cleanup() { if [ -n "$tmp" ]; then rm -rf "$tmp"; fi; }
trap cleanup EXIT

case "$cmd" in
  read)
    [ $# -eq 1 ] || usage
    tmp="$(mktemp -d)"
    tessera download "$1" --out "$tmp/out" >/dev/null
    cat "$tmp/out"
    ;;
  write)
    [ $# -eq 1 ] || usage
    tmp="$(mktemp -d)"
    cat >"$tmp/in"
    tessera upload "$tmp/in" --as "$1" --json
    ;;
  list)
    tessera list ${1:+"$1"} --json
    ;;
  search)
    [ $# -ge 1 ] || usage
    pattern="$1"; shift
    if [ "${1:-}" = "--content" ]; then
      tessera find "$pattern" --content --json
    else
      tessera find "$pattern" --json
    fi
    ;;
  *)
    usage
    ;;
esac
