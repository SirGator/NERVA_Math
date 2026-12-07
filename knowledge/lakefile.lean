import Lake
open Lake DSL
package nervaKnowledge where
  version := v!"0.10.0"
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"
@[default_target] lean_lib Knowledge where
  srcDir := "lean"

lean_lib KnowledgeDrafts where
  srcDir := "lean"
