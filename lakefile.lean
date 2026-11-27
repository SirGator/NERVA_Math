import Lake
open Lake DSL

package «NERVA_lean» where
  require mathlib from git
    "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «NERVA» where
  globs := #[Glob.andSubmodules `NERVA]

/-- Der Forschungsbereich (`research/`) ist ein **eigenständiges** Lean-Modul mit
eigenem Quellverzeichnis. Er teilt keine Dateien mit der Bibliotheksverifikation
und kann unabhängig weiterentwickelt werden. -/
lean_lib «Research» where
  srcDir := "research/lean"
  globs := #[Glob.andSubmodules `Research]
