import Research.Framework

/-! # Neugier ohne externe Bewertung (G14)

Drei lokale Beiträge werden in zwei Zeitfenstern beobachtet. Die
Klassifikation der Quellen gehört nur zum Test. -/

namespace Research

namespace Exploration

inductive Source | familiar | learnable | noise
  deriving DecidableEq

/-- Nur die beiden lokalen Abweichungen sind sichtbar. -/
abbrev Window := ℕ × ℕ
abbrev Input := Source × Window

def novelty (w : Window) : ℕ := w.2
def progress (w : Window) : ℕ := w.1 - w.2

/-- Das System merkt sich pro Quelle nur deren letztes Fenster. -/
noncomputable abbrev localRule (score : Window → ℕ) : System Input where
  State := Source → Window
  initial := fun _ => (0,0)
  advance := fun st e => Function.update st e.1 e.2
  reading := fun e => e.2.2
  memory := fun _ _ => 0
  respond := fun st q => score (st q.1)
  readout := fun _ => 0

def trial (known learn noise : Window) : List Input :=
  [(.familiar, known), (.learnable, learn), (.noise, noise)]

def drive (s : System Input) (xs : List Input) (i : Source) :=
  s.respond (s.run xs) (i, (0,0))

end Exploration

open Exploration

/-- Positiver Vorrang bei sinkender Abweichung und Rückgang auf null
nach Beherrschung. Flache hohe Abweichungen dürfen nicht dominieren. -/
def G14 (s : System Input) : Prop :=
  ∀ prior : List Input, ∀ a b n : ℕ, b < a → a < n →
    let during := prior ++ trial (0,0) (a,b) (n,n)
    let after := during ++ trial (0,0) (0,0) (n,n)
    drive s during .familiar = 0 ∧ drive s during .noise = 0 ∧
    0 < drive s during .learnable ∧ ∀ i, drive s after i = 0

namespace Exploration

theorem progress_selects : G14 (localRule progress) := by
  intro prior a b n smaller _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [drive, trial, System.runFrom, localRule, progress]
  · simp [drive, trial, System.runFrom, localRule, progress]
  · simpa [drive, trial, System.runFrom, localRule, progress] using smaller
  · intro i
    cases i <;> simp [drive, trial, System.runFrom, localRule, progress]

/-- Zu jedem Zeitpunkt der unbeschränkten Folge liefert rohe Neuheit den
strikt größten Antrieb für die Quelle ohne Lernfortschritt. -/
theorem novelty_trap (t : ℕ) :
    let xs := (List.replicate (t+1) (trial (0,0) (2,1) (3,3))).flatten
    ∀ i, i ≠ .noise → drive (localRule novelty) xs i < drive (localRule novelty) xs .noise := by
  intro xs i ne
  unfold xs
  rw [List.replicate_succ', List.flatten_append]
  cases i <;> simp_all [drive, trial, System.runFrom, localRule, novelty]

/-- Ein Rauschkanal springt in jedem Takt auf einen der beiden anderen
Werte. Bereits die Änderungsstärke reicht für den Fehler. Die Aussage
gilt für jeden Verlauf, also auch bei zufälliger Wahl des Nachfolgers.
Ein lernbarer Zweiertakt wechselt jeweils nur eine Einheit. -/
theorem noise_dominates (noise : ℕ → Fin 3) (jump : ∀ t, noise t ≠ noise (t+1))
    (t : ℕ) :
    let randomChange := if noise t = noise (t+1) then 0 else 2
    let cycleChange := if t % 2 = (t+1) % 2 then 0 else 1
    novelty (2,randomChange) > novelty (1,cycleChange) ∧
      progress (2,randomChange) = 0 := by
  simp [novelty, progress, jump]
  split <;> decide

end Exploration
end Research
