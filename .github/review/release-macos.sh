#!/bin/sh
# Build the osx-arm64 binary of a release tag on an Apple-silicon Mac and add it to the
# tag's GitHub release as a manual fallback.
#
#   release-macos.sh <tag> <work dir>
#
# Needs gh (logged in), git, curl, zip, shasum, a .NET 10 SDK with the .NET 8 runtime
# (DOTNET_ROOT), and a JDK 17 (JAVA_HOME).  The steps are those of review.yml's
# `binaries` job: restore into a fresh global packages folder, publish self-contained,
# check the bundled Boogie's commit, the version and one verification with Z3 5.1.0,
# zip.  Then the zip is uploaded, and SHA256SUMS and the sha256 block of the notes are
# rewritten to list both zips.
set -eu
export MSBUILDDISABLENODEREUSE=1
tag=$1
work=$2
repo=erniecohen/dafny
version=${tag#v}
revision=${version#*+}
name=dafny-$version-osx-arm64.zip

test "$(uname -s)-$(uname -m)" = Darwin-arm64
gh release view "$tag" --repo "$repo" > /dev/null  # the release CI made
mkdir -p "$work"
cd "$work"
rm -rf src out
git clone -q --filter=blob:none --depth 1 --branch "$tag" "https://github.com/$repo.git" src
# Capture before filtering: a derivation failure must stop the release.
out=$(cd src && sh .github/review/version.sh)
printf '%s\n' "$out" | grep -qx "version=$version"
# Restore into an empty global packages folder of this run's own, never a shared cache.
rm -rf nuget-packages && mkdir nuget-packages
NUGET_PACKAGES=$PWD/nuget-packages
export NUGET_PACKAGES
(cd src && sh Scripts/fetch-boogie-packages.sh)
(cd src && dotnet msbuild Source/DafnyCore/DafnyCore.csproj -t:RunCoco -p:Configuration=Release \
  -m:1 -p:NuGetAudit=false -p:UseSharedCompilation=false -nodeReuse:false)
(cd src && dotnet publish Source/Dafny/Dafny.csproj -c Release -r osx-arm64 --self-contained \
  -o ../out/dafny -m:1 -p:NuGetAudit=false -p:UseSharedCompilation=false -nodeReuse:false \
  -p:GeneratePackageOnBuild=false -p:SourceRevisionId="$revision" \
  -p:PathMap="$PWD=/_/" -p:ContinuousIntegrationBuild=true)
rm -f out/dafny/*.pdb
mv out/dafny/Dafny out/dafny/dafny
for f in LICENSE.txt NOTICES.txt REVIEW.md; do if [ -f "src/$f" ]; then cp "src/$f" out/dafny/; fi; done
python3 src/.github/review/check-boogie-provenance.py out/dafny
solver=$(sh src/.github/review/setup-z3.sh 5.1.0 release-z3)
test "$(out/dafny/dafny --version | head -1)" = "$version"
out/dafny/dafny verify --solver-path "$solver" \
  src/Source/IntegrationTests/TestFiles/LitTests/LitTest/git-issues/git-issue-6537.dfy
(cd src && sh .github/review/package-b3-worker.sh osx-arm64 ../out/dafny "$revision" "$solver" ../out/dafny/dafny)
rm -f "$name"
(cd out && zip -qr -X "../$name" dafny)
python3 src/Scripts/check-b3-install.py "$name"
(cd src && python3 .github/review/check-distribution.py ../out/dafny --archive "../$name")

rm -rf assets && mkdir assets
gh release download "$tag" --repo "$repo" --pattern '*linux-x64.zip' --dir assets
cp "$name" assets/
(cd assets && shasum -a 256 dafny-*.zip > ../SHA256SUMS)
gh release upload "$tag" --repo "$repo" --clobber "$name" SHA256SUMS
gh release view "$tag" --repo "$repo" --json body --jq .body |
  python3 -c '
import re, sys
body = sys.stdin.read()
sums = open("SHA256SUMS").read()
print(re.sub(r"(sha256:\n\n```\n).*?(```)", lambda m: m.group(1) + sums + m.group(2), body, flags=re.S), end="")
' > notes.md
gh release edit "$tag" --repo "$repo" --notes-file notes.md
cat SHA256SUMS
