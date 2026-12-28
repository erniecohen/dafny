
# Invoking the CLI this way just to stay platform-independent
DAFNY = dotnet run --project ../Dafny --no-build --roll-forward LatestMajor --

NO_VERIFY := false # Use make update-binary NO_VERIFY=true to generate the binaries without verification
DOO_FILE_SOURCE=build/DafnyStandardLibraries.doo
DOO_FILE_TARGET=binaries/DafnyStandardLibraries.doo

all: check-binary test check-format check-examples

verify:
	$(DAFNY) verify src/Std/dfyconfig.toml
	make -C src/Std/TargetSpecific verify-all

build-binary:
	$(DAFNY) build $(VERIFY_OPTIONS) -t:lib --hidden-no-verify=$(NO_VERIFY) src/Std/dfyconfig.toml --output:${DOO_FILE_SOURCE}

# The certified core under --modular-termination (https://github.com/erniecohen/dafny/issues/211):
# a library with a modular termination record, tied to this build of Dafny and its Z3.
# See modular-termination/README.md.
build-modular-termination:
	$(DAFNY) build -t:lib modular-termination/dfyconfig.toml --output:build/DafnyStandardLibraries-modular-termination.doo

# The well-founded orders of decreases clauses (https://github.com/erniecohen/dafny/issues/245):
# a library of its own, loaded with the standard library only under --decreases-orders.
# See orders/README.md.
ORDERS_DOO_SOURCE=build/DafnyStandardLibraries-orders.doo
ORDERS_DOO_TARGET=binaries/DafnyStandardLibraries-orders.doo

build-orders:
	$(DAFNY) build $(VERIFY_OPTIONS) -t:lib --hidden-no-verify=$(NO_VERIFY) orders/dfyconfig.toml --output:${ORDERS_DOO_SOURCE}

update-orders: build-orders
	cp ${ORDERS_DOO_SOURCE} ${ORDERS_DOO_TARGET}

check-binary: build-binary
	unzip -o ${DOO_FILE_SOURCE} -d build/current
	unzip -o ${DOO_FILE_TARGET} -d build/previous
	diff build/previous build/current
# Explicitly check for --hidden-no-verify since Dafny itself doesn't
	grep "hidden-no-verify = false" build/current/manifest.toml || \
		(echo "ERROR: doo file built with --hidden-no-verify, rebuild without this option" && exit 1)
	make -C src/Std/TargetSpecific check-binary-all

# check-binary-contents and check-orders-contents compare a committed archive with one built from
# the current sources. They compare contents, because zip metadata differs between builds.
SOLVER_VERSION=5.1.0

# $(call unpack-archives,<name>,<committed archive>), after a build into build/contents/<name>/rebuilt.doo
define unpack-archives
	mkdir build/contents/$(1)/committed build/contents/$(1)/rebuilt
	unzip -qo $(2) -d build/contents/$(1)/committed
	unzip -qo build/contents/$(1)/rebuilt.doo -d build/contents/$(1)/rebuilt
endef

# $(call compare-archives,<name>,<committed archive>,<target that rebuilds it>)
define compare-archives
	@if ! diff -r build/contents/$(1)/committed build/contents/$(1)/rebuilt > build/contents/$(1)/differences; then \
		head -n 200 build/contents/$(1)/differences; \
		echo "ERROR: $(2) does not match its sources. In the archive:"; \
		diff -rq build/contents/$(1)/committed build/contents/$(1)/rebuilt; \
		echo "If the sources are right, rebuild the archive with Z3 ${SOLVER_VERSION} and commit it:"; \
		echo "  make -C Source/DafnyStandardLibraries $(3) VERIFY_OPTIONS=\"--solver-path <z3-${SOLVER_VERSION}>\""; \
		exit 1; \
	fi
endef

# The main archive is rebuilt without verifying it again: this is for CI, which has verified the
# sources already. A build without verification writes "hidden-no-verify = true" and names no solver.
# Replace these entries of the rebuilt manifest by those of a build verified with the pinned solver,
# which the committed archive must have.
check-binary-contents:
	rm -rf build/contents/main
	mkdir -p build/contents/main
	$(MAKE) build-binary NO_VERIFY=true DOO_FILE_SOURCE=build/contents/main/rebuilt.doo
	$(call unpack-archives,main,${DOO_FILE_TARGET})
	awk '{ sub(/^hidden-no-verify = true$$/, "hidden-no-verify = false"); print } \
		/^dafny_version = / { print "solver_identifier = \"Z3\""; print "solver_version = \"${SOLVER_VERSION}\"" }' \
		build/contents/main/rebuilt/manifest.toml > build/contents/main/manifest.toml
	mv build/contents/main/manifest.toml build/contents/main/rebuilt/manifest.toml
	$(call compare-archives,main,${DOO_FILE_TARGET},update-binary)

# The orders archive is rebuilt with verification, which it cannot be built without. Its manifest has
# a modular termination record, which must be there but is not compared: it names the exact build of
# Dafny and the solver binary, so it changes with nearly every change to Dafny, and loading the
# library does not use it. Only the contents of the record's own table and of its table of semantic
# options are left out; the exports, and any other table, are compared.
check-orders-contents:
	rm -rf build/contents/orders
	mkdir -p build/contents/orders
	$(MAKE) build-orders NO_VERIFY=false ORDERS_DOO_SOURCE=build/contents/orders/rebuilt.doo
	$(call unpack-archives,orders,${ORDERS_DOO_TARGET})
	@grep -qxF '[modular_termination]' build/contents/orders/committed/manifest.toml || \
		(echo "ERROR: ${ORDERS_DOO_TARGET} has no modular termination record in manifest.toml; rebuild it with update-orders" && exit 1)
	for side in committed rebuilt; do \
		awk '/^\[/ { print; skip = ($$0 == "[modular_termination]" || $$0 == "[modular_termination.semantic_options]"); next } \
			!skip { print }' build/contents/orders/$$side/manifest.toml > build/contents/orders/manifest.toml && \
		mv build/contents/orders/manifest.toml build/contents/orders/$$side/manifest.toml || exit 1; \
	done
	$(call compare-archives,orders,${ORDERS_DOO_TARGET},update-orders)

update-binary: build-binary
	cp ${DOO_FILE_SOURCE} ${DOO_FILE_TARGET}
	make -C src/Std/TargetSpecific update-binary-all
# Rebuild Dafny to pick up the new embedded assets
	dotnet build ../Dafny.sln

# For now we only have examples and no dedicated tests.
# We will likely want a test directory as well,
# with deeper coverage of module functionality.

test-cs:
	$(DAFNY) test $(VERIFY_OPTIONS) -t:cs examples/dfyconfig.toml examples/BoundedInts/NonDefault.cs --output:build/stdlibexamples --coverage-report:build/testcoverage
	$(DAFNY) test $(VERIFY_OPTIONS) -t:cs examples/nondeterministic/dfyconfig.toml --output:build/stdlibexamples_nondeterministic --coverage-report:build/nondeterministic_testcoverage
	TARGETLANG=cs make -C src/Std/TargetSpecific test

test-java:
	$(DAFNY) test $(VERIFY_OPTIONS) -t:java examples/dfyconfig.toml examples/BoundedInts/Externs/NonDefault.java --output:build/stdlibexamples
# Iterators aren't supported on Java so we can't test the nondeterministic examples
	TARGETLANG=java make -C src/Std/TargetSpecific test

test-go:
	$(DAFNY) test $(VERIFY_OPTIONS) -t:go examples/dfyconfig.toml examples/BoundedInts/NonDefault.go --output:build/stdlibexamples
	$(DAFNY) test $(VERIFY_OPTIONS) -t:go examples/nondeterministic/dfyconfig.toml --output:build/stdlibexamples_nondeterministic
	TARGETLANG=go make -C src/Std/TargetSpecific test

test-py:
	$(DAFNY) test $(VERIFY_OPTIONS) -t:py examples/dfyconfig.toml examples/BoundedInts/NonDefault.py --output:build/stdlibexamples
	$(DAFNY) test $(VERIFY_OPTIONS) -t:py examples/nondeterministic/dfyconfig.toml --output:build/stdlibexamples_nondeterministic
	TARGETLANG=py make -C src/Std/TargetSpecific test

test-js:
	$(DAFNY) test $(VERIFY_OPTIONS) -t:js examples/dfyconfig.toml examples/BoundedInts/NonDefault.js --output:build/stdlibexamples
	$(DAFNY) test $(VERIFY_OPTIONS) -t:js examples/nondeterministic/dfyconfig.toml --output:build/stdlibexamples_nondeterministic
	TARGETLANG=js make -C src/Std/TargetSpecific test

test: test-cs test-java test-go test-py test-js

# We only generate coverage from the C# tests
coverage: test-cs

format:
	$(DAFNY) format $(VERIFY_OPTIONS) .

check-format:
	$(DAFNY) format $(VERIFY_OPTIONS) . --check

check-examples:
	cd build && ../scripts/check-examples `find .. -name '*.md'`

clean:
	rm -rf build

# On-only checked Std; never use --hidden-no-verify for these certificates.
Z3 ?= z3
CHECKED_CORES ?= 3
build-checked-standard-libraries:
	python3 modular-termination/overlay/build-checked.py --dafny '$(DAFNY)' --solver '$(Z3)' --cores $(CHECKED_CORES)

# Opt-in function domains, checked from source (issue 374).
verify-function-domains:
	$(DAFNY) verify function-domains/dfyconfig.toml
