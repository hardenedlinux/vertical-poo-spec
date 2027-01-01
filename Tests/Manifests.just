# Build and verify every Examples module via Lake's native parallel incremental cache.
check-examples:
    lake build Examples

prepare-cedar-manifest: build-examples
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-cedar-manifest

prepare-source-case-manifests: build-examples
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-source-case-manifests

prepare-wearable-triage-manifest: build-examples
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-wearable-triage-manifest

prepare-language-manifest: build-examples
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-language-manifest

prepare-network-manifest: prepare-source-case-manifests
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-network-manifest

prepare-country-manifest: build-examples
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-country-manifest

prepare-purchase-manifest: build-examples
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-purchase-manifest

prepare-delegated-manifest: prepare-purchase-manifest
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-delegated-manifest

prepare-delegated-matrix: prepare-delegated-manifest
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-delegated-matrix

prepare-payment-manifest: build-examples
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-payment-manifest

prepare-agent-manifest: build-examples
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-agent-manifest

prepare-agent-chain-manifest: prepare-agent-manifest
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-agent-chain-manifest

prepare-agent-payment-manifest: prepare-agent-manifest
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-agent-payment-manifest

prepare-agent-data-flow-manifest: prepare-agent-manifest
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-agent-data-flow-manifest

prepare-bounded-session-manifest: build-examples
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-bounded-session-manifest

prepare-shared-budget-manifest: build-examples
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-shared-budget-manifest

prepare-supplier-transition-manifest: build-examples
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-supplier-transition-manifest

prepare-vla-command-manifest: build-examples
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-vla-command-manifest

prepare-mission-successor-manifest: build-examples
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-mission-successor-manifest

check-mission-comparison: prepare-mission-successor-manifest build-bridge
    @if [ "${VERTICAL_POO_PREBUILT:-0}" != "1" ]; then lake build exampleRunnersNative; fi
    timeout --signal=TERM --kill-after=3s 120s .lake/build/bin/exampleRunnersNative mission-maintenance-comparison > .lake/build/mission-maintenance-manifest.json
    {{bridge_bin}} check-direct Examples/Enterprise/Vehicle/Mission/DirectPolicies < .lake/build/mission-successor-manifest.json
    {{bridge_bin}} check-direct Examples/Enterprise/Vehicle/Mission/DirectChangePolicies < .lake/build/mission-maintenance-manifest.json

prepare-extension-manifest: build-examples
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-extension-manifest

prepare-tenant-device-manifest: build-examples
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-tenant-device-manifest

prepare-all-manifests: build-examples
    uv run --project python --package vertical-poo-py-test --locked vertical-poo-py-test prepare prepare-all-manifests
