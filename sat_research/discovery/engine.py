"""Command-line orchestration for the discovery engine scaffold."""
from __future__ import annotations

import argparse
import json
import random
from pathlib import Path
from typing import Any

from ..instances import FAMILIES, Instance
from .agents import (
    CriticAgent,
    DiscoveryAgent,
    ExperimentalAgent,
    ResearchCoordinator,
    VerificationAgent,
)
from .candidates import builtin_registry
from .storage import REPO_ROOT, ResultStore
from .types import DiscoveryConfig


def generate_instances(config: DiscoveryConfig) -> list[Instance]:
    rng = random.Random(config.seed)
    instances: list[Instance] = []
    for family in config.families:
        if family not in FAMILIES:
            raise ValueError(f"unknown instance family: {family}")
        for n in config.n_values:
            for _ in range(config.instances_per_family):
                seed = rng.randrange(1 << 30)
                inst = FAMILIES[family](n, seed)
                instances.append(inst)
    return instances


def split_instances(
    instances: list[Instance], test_fraction: float, seed: int
) -> tuple[list[Instance], list[Instance]]:
    if len(instances) < 2:
        raise ValueError("at least two instances are required for a train/test split")
    rng = random.Random(seed + 7919)
    indices = list(range(len(instances)))
    rng.shuffle(indices)
    test_count = max(1, int(round(len(instances) * test_fraction)))
    test_count = min(test_count, len(instances) - 1)
    test_indices = set(indices[:test_count])
    train = [inst for index, inst in enumerate(instances) if index not in test_indices]
    test = [inst for index, inst in enumerate(instances) if index in test_indices]
    return train, test


def run_discovery(config: DiscoveryConfig, instances: list[Instance] | None = None) -> dict[str, Any]:
    if instances is None:
        instances = generate_instances(config)
    train, test = split_instances(instances, config.test_fraction, config.seed)
    registry = builtin_registry()
    coordinator = ResearchCoordinator(
        registry=registry,
        discovery=DiscoveryAgent(registry, config.seed),
        experimental=ExperimentalAgent(registry),
        verification=VerificationAgent(config.max_enumeration_n),
        critic=CriticAgent(registry),
    )
    store = ResultStore(config.output_dir, config.run_id)
    return coordinator.run(config, train, test, store)


def _load_config(path: Path) -> DiscoveryConfig:
    if not path.is_absolute():
        path = REPO_ROOT / path
    return DiscoveryConfig.from_dict(json.loads(path.read_text()))


def main() -> None:
    parser = argparse.ArgumentParser(description="Run the XperiMints discovery-engine scaffold")
    parser.add_argument("--config", default="configs/discovery_engine.json")
    parser.add_argument("--output-dir")
    parser.add_argument("--run-id")
    parser.add_argument("--rounds", type=int)
    args = parser.parse_args()
    config = _load_config(Path(args.config))
    if args.output_dir is not None:
        config.output_dir = args.output_dir
    if args.run_id is not None:
        config.run_id = args.run_id
    if args.rounds is not None:
        config.rounds = args.rounds
    summary = run_discovery(config)
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
