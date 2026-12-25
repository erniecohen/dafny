#!/bin/sh
# Fetch one commit or refspec from origin, with the history cut at the given depth (default 1):
#
#   shallow-fetch.sh <commit or refspec> [<depth>]
#
# A shallow fetch can fail transiently ("shallow file has changed since we read it"), so it is
# tried three times. The last failure is this script's exit status.
set -u
for pause in 5 15; do
  git fetch --no-tags --refmap= --depth="${2:-1}" origin "$1" && exit 0
  sleep "$pause"
done
exec git fetch --no-tags --refmap= --depth="${2:-1}" origin "$1"
