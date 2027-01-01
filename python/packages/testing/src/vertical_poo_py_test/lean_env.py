"""Cached Lean environment and staleness-checked native manifest runner."""

from __future__ import annotations

from functools import lru_cache
import os
from pathlib import Path
import shutil
import subprocess


BUILD = Path(".lake/build")
MANIFEST_SOURCE = Path("Examples/Manifests.lean")
MANIFEST_OLEAN = BUILD / "lib/lean/Examples/Manifests.olean"
MANIFEST_NATIVE = BUILD / "bin/caseManifestsNative"
CHECKS_OLEAN = BUILD / "lib/lean/Tests/ConformanceChecksMain.olean"
CHECKS_NATIVE = BUILD / "bin/conformanceChecksNative"
LEAN_FLAGS = ("-M", "2048", "-T", "10000000")


@lru_cache(maxsize=8)
def resolve_lean_env(repository_str: str) -> tuple[str, str] | None:
    """Resolve `(lean_binary, LEAN_PATH)` once per process and repository."""
    inherited_path = os.environ.get("LEAN_PATH", "")
    inherited_lean = shutil.which("lean")
    if inherited_path and inherited_lean:
        return inherited_lean, inherited_path
    probed = subprocess.run(
        ["lake", "--no-build", "env", "sh", "-c", 'printf "%s\\n%s" "$(which lean)" "$LEAN_PATH"'],
        cwd=repository_str,
        capture_output=True,
        text=True,
        check=False,
    )
    if probed.returncode != 0:
        return None
    lines = probed.stdout.splitlines()
    if len(lines) >= 2 and lines[0] and lines[1]:
        return lines[0], lines[1]
    return None


def lean_run_command(
    repository: Path, source: Path | str, *args: str, timeout_seconds: int = 120
) -> tuple[list[str], dict[str, str]]:
    """Build a bounded `lean --run` command reusing a single cached `LEAN_PATH`."""
    repo_str = str(repository.resolve())
    resolved = resolve_lean_env(repo_str)
    prefix = ["timeout", "--signal=TERM", "--kill-after=3s", f"{timeout_seconds}s"]
    if resolved is not None:
        lean_bin, lean_path = resolved
        env = {**os.environ, "LEAN_PATH": lean_path}
        return [*prefix, lean_bin, *LEAN_FLAGS, "--run", str(source), *args], env
    return [
        *prefix, "lake", "--no-build", "env", "lean", *LEAN_FLAGS, "--run", str(source), *args
    ], dict(os.environ)


def fresh_native_manifests_binary(repository: Path) -> Path | None:
    """Return `caseManifestsNative` when present and at least as fresh as `Manifests.olean`."""
    binary = repository / MANIFEST_NATIVE
    if not binary.is_file() or not os.access(binary, os.X_OK):
        return None
    olean = repository / MANIFEST_OLEAN
    if olean.is_file() and binary.stat().st_mtime < olean.stat().st_mtime:
        return None
    return binary


def fresh_native_checks_binary(repository: Path, source: Path | str | None = None) -> Path | None:
    """Return `conformanceChecksNative` when present and at least as fresh as its oleans."""
    binary = repository / CHECKS_NATIVE
    if not binary.is_file() or not os.access(binary, os.X_OK):
        return None
    bin_mtime = binary.stat().st_mtime
    main_olean = repository / CHECKS_OLEAN
    if main_olean.is_file() and bin_mtime < main_olean.stat().st_mtime:
        return None
    if source is not None:
        source_path = Path(source)
        if source_path.suffix == ".lean":
            source_olean = repository / BUILD / "lib/lean" / source_path.with_suffix(".olean")
            if source_olean.is_file() and bin_mtime < source_olean.stat().st_mtime:
                return None
    return binary
