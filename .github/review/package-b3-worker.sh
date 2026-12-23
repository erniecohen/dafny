#!/bin/sh
# Add B3 to an existing release tree using its checkout's worker and a pinned Z3.
set -eu
rid=$1
distribution=$2
revision=$3
solver=$4
translator=$(cd "$(dirname "$5")" && pwd)/$(basename "$5")
worker="$distribution/b3"

# A separate apphost and runtime keep worker publication out of the native
# Dafny publish graph. Translate with the release verifier for the build host
# even when the worker is being cross-published.
dotnet publish Source/DafnyB3.Worker/DafnyB3.Worker.csproj -m:1 -c Release -r "$rid" --self-contained \
  -o "$worker" -p:NuGetAudit=false -p:UseSharedCompilation=false -nodeReuse:false \
  -p:GeneratePackageOnBuild=false -p:PathMap="$PWD=/_/" -p:ContinuousIntegrationBuild=true \
  -p:SourceRevisionId="$revision" -p:B3ReleaseTranslator="$translator"
rm -f "$worker"/*.pdb
install -m 755 "$solver" "$worker/z3"
cp "$(dirname "$solver")/../LICENSE.txt" "$worker/Z3-LICENSE.txt"
cp ThirdParty/B3/LICENSE "$worker/B3-LICENSE.txt"
