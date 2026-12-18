import Lake
open Lake DSL

package «NERVA_lean» where
  require mathlib from git
    "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «NERVA» where
  srcDir := "src"
  globs := #[Glob.andSubmodules `NERVA]

/-- Der Forschungsbereich (`research/`) ist ein **eigenständiges** Lean-Modul mit
eigenem Quellverzeichnis. Er teilt keine Dateien mit der Bibliotheksverifikation
und kann unabhängig weiterentwickelt werden. -/
lean_lib «Research» where
  srcDir := "research/lean"
  globs := #[Glob.andSubmodules `Research]

/-- Token Math: diskrete Zustandsübergänge, Routing-Gates, Terminierung und
Skalierungsgrößen der iterativen Token-Verarbeitung. Baut auf `NERVA` auf und
definiert bewusst keine zweite Neuronenphysik. -/
lean_lib «Token» where
  srcDir := "."
  globs := #[Glob.andSubmodules `Token]

/-- Die Wissenssammlung nutzt denselben Mathlib-Build wie die NERVA-Verifikation. -/
lean_lib «Knowledge» where
  srcDir := "knowledge/lean"

/-- Alle gelieferten Entwürfe für die weitere formale Aufarbeitung. -/
lean_lib «KnowledgeDrafts» where
  srcDir := "knowledge/lean"

/-- Mathematische Referenzmodelle ohne Abhängigkeit von NERVA-Regeln. -/
lean_lib «Reference» where
  srcDir := "reference/lean"
  globs := #[Glob.andSubmodules `Reference]

/-- Überträgt Sätze aus der Wissenssammlung auf konkrete NERVA-Regeln. -/
lean_lib «NERVAKnowledge» where
  srcDir := "src"

/-- Kompilierbare Beweistests, ausführbar mit `lake test`. -/
@[test_driver]
lean_lib «NERVAKnowledgeTests» where
  srcDir := "tests/lean"
