"""Typed interfaces for the discovery-engine scaffold."""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any


@dataclass
class Candidate:
    candidate_id: str
    kind: str
    description: str
    parameters: dict[str, Any] = field(default_factory=dict)
    revision: int = 0
    parent_id: str | None = None


@dataclass
class CandidateEvaluation:
    prediction: bool | int | float | None
    target: str
    representation_size: int | None = None
    operations: int | None = None
    preprocessing_seconds: float = 0.0
    solving_seconds: float = 0.0
    decoding_seconds: float = 0.0
    total_seconds: float = 0.0
    verification_seconds: float = 0.0
    details: dict[str, Any] = field(default_factory=dict)
    error: str | None = None
    skipped: bool = False


@dataclass
class ExperimentalRun:
    candidate: Candidate
    evaluations: list[CandidateEvaluation]
    fit_details: dict[str, Any] = field(default_factory=dict)


@dataclass
class VerificationReport:
    correct: bool | None
    expected: bool | int | None
    observed: bool | int | float | None
    method: str
    details: dict[str, Any] = field(default_factory=dict)


@dataclass
class Critique:
    candidate_id: str
    counterexamples: list[dict[str, Any]] = field(default_factory=list)
    weaknesses: list[str] = field(default_factory=list)


@dataclass
class Conjecture:
    conjecture_id: str
    candidate_id: str
    statement: str
    status: str
    evidence: list[dict[str, Any]] = field(default_factory=list)
    proof_status: str = "not_formalized"


@dataclass
class DiscoveryConfig:
    seed: int = 11
    rounds: int = 1
    candidates_per_round: int = 2
    families: list[str] = field(default_factory=lambda: [
        "random", "equiv_chain", "equiv_chain_unsat",
    ])
    n_values: list[int] = field(default_factory=lambda: [6, 8])
    instances_per_family: int = 2
    test_fraction: float = 0.5
    max_enumeration_n: int = 12
    output_dir: str = "results/discovery"
    run_id: str = "discovery-seed11"

    def __post_init__(self) -> None:
        if self.rounds < 1:
            raise ValueError("rounds must be positive")
        if self.candidates_per_round < 1:
            raise ValueError("candidates_per_round must be positive")
        if not 0.0 < self.test_fraction < 1.0:
            raise ValueError("test_fraction must be between zero and one")
        if self.max_enumeration_n < 1:
            raise ValueError("max_enumeration_n must be positive")
        if self.instances_per_family < 1:
            raise ValueError("instances_per_family must be positive")
        if not self.n_values or any(n < 1 for n in self.n_values):
            raise ValueError("n_values must contain positive integers")
        if not self.families:
            raise ValueError("families must not be empty")

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> DiscoveryConfig:
        known = {f for f in cls.__dataclass_fields__}
        return cls(**{k: v for k, v in data.items() if k in known})

    def to_dict(self) -> dict[str, Any]:
        return {
            "seed": self.seed,
            "rounds": self.rounds,
            "candidates_per_round": self.candidates_per_round,
            "families": list(self.families),
            "n_values": list(self.n_values),
            "instances_per_family": self.instances_per_family,
            "test_fraction": self.test_fraction,
            "max_enumeration_n": self.max_enumeration_n,
            "output_dir": self.output_dir,
            "run_id": self.run_id,
        }
