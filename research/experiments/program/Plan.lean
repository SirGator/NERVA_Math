import Research.LocalDynamics.ParallelProgram

open Research.LocalDynamics.ParallelProgram

/-- The runner groups requests by the last two fields within each model,
topology and seed. All 24 requested configurations remain auditable. -/
def main : IO Unit := do
  for r in grid do
    let c := canonical r
    IO.println s!"{r.model.code} {r.consolidation} {r.pruning} {c.consolidation} {c.pruning}"
