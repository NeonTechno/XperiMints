"""Reproducible structured storage for discovery runs."""
from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, is_dataclass
from pathlib import Path
from typing import Any

import numpy as np

from .types import Conjecture, DiscoveryConfig


REPO_ROOT = Path(__file__).resolve().parents[2]


def _json_safe(value: Any) -> Any:
    if is_dataclass(value):
        return _json_safe(asdict(value))
    if isinstance(value, np.generic):
        return value.item()
    if isinstance(value, np.ndarray):
        return value.tolist()
    if isinstance(value, Path):
        return str(value)
    if isinstance(value, dict):
        return {str(key): _json_safe(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [_json_safe(item) for item in value]
    return value


class ResultStore:
    def __init__(self, output_dir: str, run_id: str) -> None:
        root = Path(output_dir)
        if not root.is_absolute():
            root = REPO_ROOT / root
        self.run_dir = root / run_id

    def write_run(
        self,
        config: DiscoveryConfig,
        records: list[dict[str, Any]],
        conjectures: list[Conjecture],
        summary: dict[str, Any],
    ) -> None:
        self.run_dir.mkdir(parents=True, exist_ok=True)
        payloads = {
            "config.json": _json_safe(config.to_dict()),
            "conjectures.json": _json_safe(conjectures),
            "summary.json": _json_safe(summary),
        }
        for filename, payload in payloads.items():
            (self.run_dir / filename).write_text(
                json.dumps(payload, indent=2, sort_keys=True, allow_nan=False) + "\n"
            )
        with (self.run_dir / "records.jsonl").open("w") as handle:
            for record in records:
                handle.write(json.dumps(
                    _json_safe(record), sort_keys=True, allow_nan=False
                ) + "\n")
        files = ["config.json", "records.jsonl", "conjectures.json", "summary.json"]
        manifest = {
            "run_id": config.run_id,
            "seed": config.seed,
            "files": {
                filename: hashlib.sha256((self.run_dir / filename).read_bytes()).hexdigest()
                for filename in files
            },
        }
        (self.run_dir / "manifest.json").write_text(
            json.dumps(manifest, indent=2, sort_keys=True) + "\n"
        )
