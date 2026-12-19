"""Candidate specification registry for discovery agents."""
from __future__ import annotations

from dataclasses import dataclass
from typing import Callable

from ..instances import Instance
from .types import Candidate, CandidateEvaluation


Evaluator = Callable[[Instance, Candidate], CandidateEvaluation]
Fitter = Callable[[list[Instance], Candidate], tuple[Candidate, dict]]


@dataclass
class CandidateSpec:
    kind: str
    description: str
    target: str
    max_n: int
    evaluator: Evaluator
    fitter: Fitter | None = None
    exponential: bool = False
    conjecture: str = ""


class CandidateRegistry:
    def __init__(self) -> None:
        self._specs: dict[str, CandidateSpec] = {}

    def register(self, spec: CandidateSpec) -> None:
        if spec.kind in self._specs:
            raise ValueError(f"duplicate candidate kind: {spec.kind}")
        if spec.target not in {"sat", "nsat"}:
            raise ValueError(f"unsupported target: {spec.target}")
        self._specs[spec.kind] = spec

    def get(self, kind: str) -> CandidateSpec:
        return self._specs[kind]

    def kinds(self) -> list[str]:
        return list(self._specs)

    def specs(self) -> list[CandidateSpec]:
        return list(self._specs.values())
