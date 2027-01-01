set shell := ["bash", "-eu", "-c"]

bridge_bin := "rust/target/debug/vertical-poo-bridge"

# Example recipes follow the source publisher or project area.
mod example 'Examples/Justfile'
import 'Tests/Conformance.just'
import 'Tests/Manifests.just'
import 'Tests/Artifacts.just'
import 'Benchmarks/Justfile'

default:
    @just --list

update:
    lake update

sync: update
    just check

# Inspect the public module inventory of the exact LeanPOO revision in Lake.
lean-poo-api:
    @rg -n '^import LeanPoo\.' .lake/packages/LeanPoo/LeanPoo.lean

# Search that same revision by declaration name or API term.
lean-poo-api-find query:
    @rg -n -i --glob '*.lean' -e {{quote(query)}} .lake/packages/LeanPoo/LeanPoo

build:
    @if [ "${VERTICAL_POO_PREBUILT:-0}" != "1" ]; then lake build VerticalPooSpec; fi

build-examples:
    @if [ "${VERTICAL_POO_PREBUILT:-0}" != "1" ]; then lake build VerticalPooSpec Examples caseManifestsNative exampleRunnersNative; fi

build-productions: check-lean-layers
    @if [ "${VERTICAL_POO_PREBUILT:-0}" != "1" ]; then lake build VerticalPooSpec Productions conformanceFixturesNative; fi

build-bridge:
    @if [ "${VERTICAL_POO_PREBUILT:-0}" != "1" ] || [ ! -x {{bridge_bin}} ]; then cargo build --locked --quiet -p vertical-poo-bridge --manifest-path Cargo.toml; fi

# Single upfront Lake + Rust debug build shared by orchestrated check recipes.
build-all: check-lean-layers
    lake build VerticalPooSpec Examples Productions Tests caseManifestsNative conformanceFixturesNative conformanceChecksNative exampleRunnersNative binance2026ExportNative policyReuseNative
    cargo build --locked --quiet -p vertical-poo-bridge --manifest-path Cargo.toml

check-docs:
    emacs --batch -Q --eval '(progn (require (quote org-element)) (dolist (file (append (list "README.org") (directory-files-recursively "VerticalPooSpec" "\\.org$") (directory-files-recursively "docs" "\\.org$") (directory-files-recursively "Examples" "\\.org$") (directory-files-recursively "Productions" "\\.org$") (directory-files-recursively "rust" "\\.org$") (directory-files-recursively "Tests" "\\.org$") (directory-files-recursively "Benchmarks" "\\.org$"))) (with-temp-buffer (insert-file-contents file) (org-mode) (org-element-parse-buffer))) (princ "ORG-OK"))'

# Full verification gate: builds Lake + Rust bridge ONCE, skips release micro-benchmarks
# (run those explicitly via `just bench-all` or `.github/workflows/native-performance.yml`).
check: build-all
    @export VERTICAL_POO_PREBUILT=1; \
      pids=(); \
      just check-functional-consumers & pids+=($!); \
      just check-tests & pids+=($!); \
      just check-docs & pids+=($!); \
      just check-policy-reuse & pids+=($!); \
      rc=0; for p in "${pids[@]}"; do wait "$p" || rc=1; done; test "$rc" -eq 0; \
      just check-conformance; \
      just check-cedar-language; \
      just check-mission-comparison; \
      just check-vertical-examples; \
      just check-authorization-delta-proof

# Parallelized vertical production example suite (reuses prebuilt Lake/Rust artifacts).
check-vertical-examples: build-examples build-bridge
    @export VERTICAL_POO_PREBUILT=1; \
      pids=(); \
      (just example governance attested-views && \
       just example aws financial-services lakehouse && \
       just example aws financial-services multi-account-banking && \
       just example aws financial-services claim-settlement && \
       just example aws financial-services reconciliation) & pids+=($!); \
      (just example aws agentic-platform expense && \
       just example enterprise agent cross-agent-egress && \
       just example enterprise agent department-synthesis && \
       just example cloud pipeline-google-threat && \
       just example cloud pipeline-google-deployment && \
       just example cloud data-protection-google-sdp) & pids+=($!); \
      (just example health prior-authorization && \
       just example health prior-authorization-internal-channels && \
       just example health pseudonymization && \
       just example health multi-hospital-ai && \
       just example health model-stewardship && \
       just example health my-health-record && \
       just example health australian-emr && \
       just example health united-states-payer) & pids+=($!); \
      rc=0; for p in "${pids[@]}"; do wait "$p" || rc=1; done; exit "$rc"

# Dedicated release/native benchmark suite (kept separate from everyday `just check`).
bench-all: bench-functional-allocation bench-functional-native

# Lean feedback without running every Cedar/Rust scenario.
check-quick:
    lake build VerticalPooSpec Tests

# Fast Business DSL & Challenge vertical production audit gate.
check-business-dsl: check-lean-layers
    lake build VerticalPooSpec Productions conformanceFixturesNative
    @VERTICAL_POO_PREBUILT=1 just _check-conformance-fixtures

check-lean: check-lean-layers
    lake build VerticalPooSpec Productions Tests Examples conformanceFixturesNative policyReuseNative
    @export VERTICAL_POO_PREBUILT=1; \
      pids=(); \
      just check-functional-consumers & pids+=($!); \
      just _check-conformance-fixtures & pids+=($!); \
      just check-policy-reuse & pids+=($!); \
      rc=0; for p in "${pids[@]}"; do wait "$p" || rc=1; done; test "$rc" -eq 0; \
      just check-authorization-delta-proof

check-lean-layers:
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test check-lean-layers
