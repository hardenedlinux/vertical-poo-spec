"""Semantic guards on the public Lean projection fixture."""

import os
from pathlib import Path
import tempfile
import unittest

from vertical_poo_py_test.checks import _projection
from vertical_poo_py_test.lean_env import fresh_native_checks_binary


class ProjectionTests(unittest.TestCase):
    def test_requires_root_to_start_a_two_hop_lineage(self) -> None:
        root = {"mandateId": "root"}
        child = {"mandateId": "child"}
        _projection({"mandate": root, "offer": {}, "lineage": [root, child]})
        with self.assertRaises(ValueError):
            _projection({"mandate": root, "offer": {}, "lineage": [child, root]})

    def test_rejects_derived_verification_in_any_claim(self) -> None:
        root = {"mandateId": "root"}
        child = {"mandateId": "child", "verified": True}
        with self.assertRaises(ValueError):
            _projection({"mandate": root, "offer": {}, "lineage": [root, child]})

    def test_fresh_native_checks_binary_respects_olean_mtime(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            binary = repo / ".lake/build/bin/conformanceChecksNative"
            main_olean = repo / ".lake/build/lib/lean/Tests/ConformanceChecksMain.olean"
            src_olean = repo / ".lake/build/lib/lean/Tests/AgenticAI/Commerce/Projection.olean"
            for path in (binary, main_olean, src_olean):
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b"stub")
            binary.chmod(0o755)
            os.utime(main_olean, (1000, 1000))
            os.utime(src_olean, (1000, 1000))
            os.utime(binary, (1010, 1010))
            self.assertEqual(
                fresh_native_checks_binary(repo, "Tests/AgenticAI/Commerce/Projection.lean"),
                binary,
            )
            os.utime(src_olean, (1020, 1020))
            self.assertIsNone(
                fresh_native_checks_binary(repo, "Tests/AgenticAI/Commerce/Projection.lean")
            )


if __name__ == "__main__":
    unittest.main()
