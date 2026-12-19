/-
# NERVA Token — Terminierung der internen Schleife

Der Architekturplan (§7.1) verlangt, dass die Berechnung **garantiert** endet, und
zwar in jedem Modus (Fixed, Convergence, Learned, Budget) mit einem harten
Schrittlimit. Diese Datei formalisiert genau diese eine Zusage; die
Abbruchentscheidung selbst bleibt eine Funktion des Zustands und wird nicht
dupliziert.

Zentrale Sätze:

* `execute_steps_le` — kein Lauf führt mehr Schritte aus als das Limit erlaubt.
* `execute_fixed_steps` — im Fixed-Modus wird das Limit exakt ausgeschöpft.
* `execute_fixed_state` — der Endzustand im Fixed-Modus ist `step^[limit]`, also
  dieselbe Iteration, die `Neurons/StateTransitions` über `Function.iterate`
  beschreibt.
* `execute_stop` — ein Abbruchsignal vor dem ersten Schritt ergibt `0` Schritte.

Die Terminierung ist konstruktiv: `execute` ist strukturell rekursiv über das
Limit, `execute_steps_le` ist die quantitative Fassung davon.
-/
import Mathlib

namespace NERVA.Token

/-- Ergebnis eines Laufs: Endzustand und Zahl der ausgeführten Schritte. -/
structure Run (S : Type) where
  /-- Zustand nach dem letzten ausgeführten Schritt. -/
  state : S
  /-- Zahl der tatsächlich ausgeführten Schritte. -/
  steps : ℕ

/-- Iterative Ausführung mit **hartem** Schrittlimit `limit`. `keepGoing` entscheidet
nach jedem Zustand über die Fortsetzung; das Limit ist in allen Modi aktiv. -/
def execute {S : Type} : ℕ → (S → S) → (S → Bool) → S → Run S
  | 0, _, _, s => ⟨s, 0⟩
  | limit + 1, step, keepGoing, s =>
      if keepGoing s then
        let r := execute limit step keepGoing (step s)
        ⟨r.state, r.steps + 1⟩
      else ⟨s, 0⟩

/-- **Hartes Schrittlimit.** Kein Lauf führt mehr Schritte aus, als das Limit erlaubt —
unabhängig davon, was `keepGoing` entscheidet. -/
theorem execute_steps_le {S : Type} (limit : ℕ) (step : S → S) (keepGoing : S → Bool) (s : S) :
    (execute limit step keepGoing s).steps ≤ limit := by
  induction limit generalizing s with
  | zero => simp [execute]
  | succ limit ih =>
    unfold execute
    split
    · dsimp
      exact Nat.succ_le_succ (ih (step s))
    · exact Nat.zero_le _

/-- Ein Abbruchsignal vor dem ersten Schritt führt zu `0` ausgeführten Schritten. -/
theorem execute_stop {S : Type} (limit : ℕ) (step : S → S) (keepGoing : S → Bool) (s : S)
    (h : keepGoing s = false) : (execute (limit + 1) step keepGoing s).steps = 0 := by
  simp [execute, h]

/-- Im Fixed-Modus wird das Limit exakt ausgeschöpft. -/
theorem execute_fixed_steps {S : Type} (limit : ℕ) (step : S → S) (s : S) :
    (execute limit step (fun _ => true) s).steps = limit := by
  induction limit generalizing s with
  | zero => rfl
  | succ limit ih =>
    have h := ih (step s)
    unfold execute
    simp
    rw [h]

/-- Im Fixed-Modus ist der Endzustand die `limit`-fache Anwendung von `step`. -/
theorem execute_fixed_state {S : Type} (limit : ℕ) (step : S → S) (s : S) :
    (execute limit step (fun _ => true) s).state = step^[limit] s := by
  induction limit generalizing s with
  | zero => rfl
  | succ limit ih =>
    have h := ih (step s)
    unfold execute
    simp
    rw [h]

/-- Sind die Schrittfunktionen gleich, sind es auch die Läufe. -/
theorem execute_congr {S : Type} (limit : ℕ) {step step' : S → S} (h : step = step')
    (keepGoing : S → Bool) (s : S) :
    execute limit step keepGoing s = execute limit step' keepGoing s := by
  subst h
  rfl

end NERVA.Token
