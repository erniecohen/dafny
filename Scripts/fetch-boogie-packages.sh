#!/bin/sh
# Download the Boogie packages this line builds against into Binaries/boogie-packages, the
# local NuGet source that nuget.config names, and check each against
# Scripts/boogie-packages.sha256.  Run it once before the first build; it downloads only
# what is missing or does not match.  Then it checks the copies of these packages already in
# the global packages folder ($NUGET_PACKAGES, else ~/.nuget/packages), which a restore
# prefers to the feed, and fails if any differs from its checksum.
#
# The packages are Boogie 3.5.5 with the fix for boogie-org/boogie#1168, fixes to its
# printer, opt-in split-setup options, repairs to /typeEncoding:m monomorphization and the
# opt-in /cacheBackground, /scheduleByImplementation and /monomorphicSharedLiterals,
# CheckerPool.Release(Program), 64-bit per-VC and implementation resource counts, and
# repairs to interval inference, builtin names, lambda lifting, solver start-up, scheduler
# shutdown and the where clauses of call results, the 14 packages of revision v3.5.5+review.45a4b7fb of
# https://github.com/erniecohen/boogie. Scripts/boogie-packages.sha256 is
# that release's SHA256SUMS.
set -eu
release=https://github.com/erniecohen/boogie/releases/download/v3.5.5%2Breview.45a4b7fb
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

# A restore takes a package from the global packages folder whenever that folder holds its
# id and version, without asking the feed above.  An entry left by a different build with
# the same version string would be used in place of the pinned bytes, so check every entry
# that is already there.  Nothing here deletes anything.
cache=${NUGET_PACKAGES:-$HOME/.nuget/packages}
stale=0
while read -r sum name; do
  [ -n "$sum" ] || continue
  base=${name%.nupkg}
  id=$(printf '%s\n' "$base" | sed 's/\.[0-9].*//')
  version=${base#"$id".}
  lid=$(printf '%s' "$id" | tr '[:upper:]' '[:lower:]')
  lversion=$(printf '%s' "$version" | tr '[:upper:]' '[:lower:]')
  dir="$cache/$lid/$lversion"
  [ -d "$dir" ] || continue
  cached="$dir/$lid.$lversion.nupkg"
  if [ ! -f "$cached" ]; then
    echo "$name: $dir has no $lid.$lversion.nupkg to check; remove $dir and restore again" >&2
    stale=$((stale + 1))
  elif [ "$(sha "$cached")" != "$sum" ]; then
    echo "$name: the global packages folder holds different bytes (sha256 $(sha "$cached"), expected $sum); remove $dir and restore again" >&2
    stale=$((stale + 1))
  fi
done < "$sums"
if [ "$stale" -ne 0 ]; then
  echo "$stale Boogie packages in $cache do not match Scripts/boogie-packages.sha256" >&2
  exit 1
fi
