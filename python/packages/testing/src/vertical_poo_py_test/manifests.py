"""Named Lean exports used by the conformance recipes."""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess

from .lean_env import fresh_native_manifests_binary, lean_run_command


BUILD = Path(".lake/build")
MANIFEST = Path("Examples/Manifests.lean")


def manifest(selector: str, filename: str | None = None) -> tuple[Path, str, Path]:
    return MANIFEST, selector, BUILD / (filename or f"{selector}-manifest.json")


def source(path: str, filename: str, selector: str = "") -> tuple[Path, str, Path]:
    return Path(path), selector, BUILD / filename


PREPARE: dict[str, list[tuple[Path, str, Path | None]]] = {
    "prepare-agent-payment-validated-manifest": [manifest("agent-payment-validated")],
    "prepare-schema-bound-scenarios": [
        manifest("scope-pattern-validated"),
        manifest("namespaced-enum-validated"),
        manifest("agent-data-flow-validated"),
        manifest("network-validated"),
        manifest("country-approval-validated"),
    ],
    "prepare-attested-schema-evolution": [
        manifest("attested-schema-evolution", "attested-schema-evolution.json")
    ],
    "prepare-cedar-manifest": [
        manifest("ticket-sharing"),
        source("Examples/Governance/ExpandedPolicy.lean", "expanded-policy.json"),
    ],
    "prepare-source-case-manifests": [manifest("clinical"), manifest("attested")],
    "prepare-wearable-triage-manifest": [manifest("wearable-triage")],
    "prepare-language-manifest": [manifest("scope-pattern")],
    "prepare-network-manifest": [manifest("network")],
    "prepare-country-manifest": [manifest("country-approval")],
    "prepare-purchase-manifest": [manifest("purchase-approval")],
    "prepare-delegated-manifest": [
        manifest("delegated-approval"),
        source("Examples/Enterprise/Procurement/PublishedPolicy.lean", "delegated-published.json"),
    ],
    "prepare-delegated-matrix": [manifest("delegated-matrix")],
    "prepare-payment-manifest": [
        manifest("payment-release"),
        source("Examples/Enterprise/Payment/PublishedPayment.lean", "payment-published.json"),
    ],
    "prepare-agent-manifest": [manifest("agent-delegation")],
    "prepare-agent-chain-manifest": [manifest("agent-chain")],
    "prepare-agent-payment-manifest": [manifest("agent-payment")],
    "prepare-agent-data-flow-manifest": [manifest("agent-data-flow")],
    "prepare-bounded-session-manifest": [manifest("bounded-session")],
    "prepare-shared-budget-manifest": [manifest("shared-budget")],
    "prepare-supplier-transition-manifest": [manifest("supplier-transition")],
    "prepare-vla-command-manifest": [manifest("vla-command")],
    "prepare-mission-successor-manifest": [manifest("mission-successor")],
    "prepare-extension-manifest": [manifest("extension-coverage")],
    "prepare-tenant-device-manifest": [manifest("tenant-device")],
    "prepare-all-manifests": [
        (MANIFEST, "all", None),
        source("Examples/Governance/ExpandedPolicy.lean", "expanded-policy.json"),
        source("Examples/Enterprise/Procurement/PublishedPolicy.lean", "delegated-published.json"),
        source("Examples/Enterprise/Payment/PublishedPayment.lean", "payment-published.json"),
        source("Examples/Governance/TemplateSourceExport.lean", "template-source-bundle.json"),
        source("Examples/Governance/TemplateSourceExport.lean", "mixed-template-source-bundle.json", "mixed"),
    ],
}


def _run_entry(
    repository: Path,
    native_manifests: Path | None,
    entry: tuple[Path, str, Path | None],
) -> Path | None:
    path, selector, output = entry
    if path == MANIFEST and native_manifests is not None:
        command = [
            "timeout", "--signal=TERM", "--kill-after=3s", "120s",
            str(native_manifests),
        ]
        if selector:
            command.append(selector)
        env = None
    else:
        args = (selector,) if selector else ()
        command, env = lean_run_command(repository, path, *args)
    if output is None:
        subprocess.run(command, cwd=repository, env=env, check=True)
        return None
    target = repository / output
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("wb") as stream:
        subprocess.run(command, cwd=repository, env=env, stdout=stream, check=True)
    return output


def prepare(name: str, repository: Path) -> None:
    repository = repository.resolve()
    entries = PREPARE[name]
    native_manifests = fresh_native_manifests_binary(repository)
    sequential = [e for e in entries if e[2] is None]
    parallel = [e for e in entries if e[2] is not None]
    for entry in sequential:
        _run_entry(repository, native_manifests, entry)
    if len(parallel) <= 1:
        for entry in parallel:
            out = _run_entry(repository, native_manifests, entry)
            if out is not None:
                print(f"prepared {out}")
        return
    workers = min(len(parallel), max(2, min(8, os.cpu_count() or 2)))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        outputs = list(pool.map(lambda e: _run_entry(repository, native_manifests, e), parallel))
    for out in outputs:
        if out is not None:
            print(f"prepared {out}")
