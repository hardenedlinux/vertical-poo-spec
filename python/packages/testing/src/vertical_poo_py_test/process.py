"""Typed process adapter for the Rust bridge's current JSON CLI."""

from dataclasses import dataclass
from functools import lru_cache
import os
from pathlib import Path
import subprocess
from typing import Sequence


class BridgeError(RuntimeError):
    """A Rust bridge command failed without producing an admitted receipt."""


DEFAULT_COMMAND = (
    "cargo", "run", "--locked", "--quiet", "-p", "vertical-poo-bridge",
    "--manifest-path", "Cargo.toml", "--",
)
BRIDGE_BINARY = Path("rust/target/debug/vertical-poo-bridge")


@lru_cache(maxsize=8)
def _ensure_bridge_binary(repository_str: str) -> str | None:
    """Build `vertical-poo-bridge` at most once per process and return its path."""
    repo = Path(repository_str)
    binary = repo / BRIDGE_BINARY
    if os.environ.get("VERTICAL_POO_PREBUILT") == "1" and binary.is_file() and os.access(binary, os.X_OK):
        return str(binary)
    built = subprocess.run(
        ["cargo", "build", "--locked", "--quiet", "-p", "vertical-poo-bridge", "--manifest-path", "Cargo.toml"],
        cwd=repo, capture_output=True, check=False,
    )
    if built.returncode == 0 and binary.is_file() and os.access(binary, os.X_OK):
        return str(binary)
    return None


@dataclass(frozen=True)
class RustBridge:
    repository: Path
    command: tuple[str, ...] = DEFAULT_COMMAND

    def _effective_command(self) -> list[str]:
        if self.command == DEFAULT_COMMAND:
            binary = _ensure_bridge_binary(str(self.repository.resolve()))
            if binary is not None:
                return [binary]
        return [*self.command]

    def run(
        self,
        operation: str | None = None,
        *,
        arguments: Sequence[str] = (),
        input_file: Path | None = None,
        output_file: Path | None = None,
    ) -> bytes:
        """Run one bridge operation, preserving its exact stdin and stdout bytes."""
        command = self._effective_command()
        if operation is not None:
            command.append(operation)
        command.extend(arguments)
        data = input_file.read_bytes() if input_file is not None else None
        result = subprocess.run(
            command, cwd=self.repository, input=data, capture_output=True, check=False,
        )
        if result.returncode != 0:
            detail = result.stderr.decode("utf-8", errors="replace").strip()
            raise BridgeError(f"Rust bridge {operation or 'default'} failed ({result.returncode}): {detail}")
        if output_file is not None:
            output_file.parent.mkdir(parents=True, exist_ok=True)
            output_file.write_bytes(result.stdout)
        return result.stdout
