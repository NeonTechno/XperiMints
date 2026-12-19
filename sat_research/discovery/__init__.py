"""AI-discovered representation exploration scaffold."""
from .agents import (
    CriticAgent,
    DiscoveryAgent,
    ExperimentalAgent,
    ResearchCoordinator,
    VerificationAgent,
)
from .candidates import builtin_registry
from .engine import generate_instances, run_discovery, split_instances
from .storage import ResultStore
from .types import (
    Candidate,
    CandidateEvaluation,
    Conjecture,
    Critique,
    DiscoveryConfig,
    ExperimentalRun,
    VerificationReport,
)

__all__ = [
    "Candidate",
    "CandidateEvaluation",
    "Conjecture",
    "CriticAgent",
    "Critique",
    "DiscoveryAgent",
    "DiscoveryConfig",
    "ExperimentalAgent",
    "ExperimentalRun",
    "ResearchCoordinator",
    "ResultStore",
    "VerificationAgent",
    "VerificationReport",
    "builtin_registry",
    "generate_instances",
    "run_discovery",
    "split_instances",
]
