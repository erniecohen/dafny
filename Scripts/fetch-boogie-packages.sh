#!/bin/sh
# Download the Boogie packages this line builds against into Binaries/boogie-packages, the
# local NuGet source that nuget.config names, and check each against
# Scripts/boogie-packages.sha256.  Run it once before the first build; it downloads only
# what is missing or does not match.
#
# The packages are Boogie 3.5.5 with the fix for boogie-org/boogie#1168, fixes to its
# printer, opt-in split-setup options, repairs to /typeEncoding:m monomorphization and the
# opt-in /cacheBackground, /scheduleByImplementation and /monomorphicSharedLiterals,
# CheckerPool.Release(Program), and 64-bit per-VC and implementation resource counts,
# the 14 packages of revision v3.5.5+review.cd626498 of
# https://github.com/erniecohen/boogie. This companion revision must be published
# before merging, and Scripts/boogie-packages.sha256 must be checked against the
# published SHA256SUMS.
set -eu
release=https://github.com/erniecohen/boogie/releases/download/v3.5.5%2Breview.cd626498
root=$(cd "$(dirname "$0")/.." && pwd)
sums="$root/Scripts/boogie-packages.sha256"
feed="$root/Binaries/boogie-packages"
if command -v sha256sum >/dev/null 2>&1; then sha() { sha256sum "$1" | cut -c1-64; }
else sha() { shasum -a 256 "$1" | cut -c1-64; }
fi
mkdir -p "$feed"
n=0
while read -r sum name; do
  [ -n "$sum" ] || continue
  f="$feed/$name"
  if [ ! -f "$f" ] || [ "$(sha "$f")" != "$sum" ]; then
    curl -fsSL --retry 3 -o "$f.part" "$release/$name"
    got=$(sha "$f.part")
    if [ "$got" != "$sum" ]; then
      rm -f "$f.part"
      echo "$name: sha256 $got, expected $sum" >&2
      exit 1
    fi
    mv "$f.part" "$f"
  fi
  n=$((n + 1))
done < "$sums"
echo "$n Boogie packages in $feed, each matching Scripts/boogie-packages.sha256"
