import Lake
open Lake DSL

package «SatFormal»

@[default_target]
lean_lib «SatFormal»

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.11.0"
