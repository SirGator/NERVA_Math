import Research.Goals
import Research.Model.PlasticMemory

/-! # Erwerb, Erhalt und Revision (G9)

Die beiden Reiztypen bezeichnen entgegengesetzte lokale Evidenz. Welcher
Sachverhalt wahr ist, wird nur außerhalb des Systems bewertet. -/

namespace Research

variable {Obs : Type}

def Evidence (write : Bool → Obs) (hold o : Obs) : Prop :=
  o = hold ∨ ∃ b, o = write b

/-- Der alte Kanal bleibt bei jedem Präfix des weiteren Protokolls über
der Erwerbsschwelle. Der neue Kanal lässt sich nach jeder solchen Geschichte
in beide Richtungen stellen und über beliebige Haltezeiten auslesen. -/
def G9 (s : System Obs) (old fresh : Channel) (write : Bool → Obs) (hold : Obs)
    (n : ℕ) (gap : ℝ) : Prop :=
  0 < gap ∧ old ≠ fresh ∧ 0 < n ∧
  ∃ first : List Obs, s.memory (s.run first) fresh = s.memory s.initial fresh ∧
    ∀ past : List Obs, (∀ o ∈ past, Evidence write hold o) →
      s.memory s.initial old + gap ≤ s.memory (s.run (first ++ past)) old ∧
      ∀ b : Bool, ∀ delay : ℕ,
        let st := s.run (first ++ past ++ List.replicate n (write b) ++
          List.replicate delay hold)
        if b then s.memory s.initial fresh + gap ≤ s.memory st fresh
        else s.memory st fresh ≤ s.memory s.initial fresh

namespace Cognitive

open PlasticMemory

/-- Ein Kontakt mit lokaler Richtungsgeschichte aus dem bestehenden Modell. -/
def adapt (p : ℚ) (st : ℤ × ℚ) : ℤ × ℚ :=
  (advance st.1 (direction st.2 p), publish st.1 st.2 p)

/-- Bei drei identischen lokalen Vorschlägen greift der volle Wert auch
aus maximalem Schutz. Bei unverändertem Gewicht ist das Ziel schon erreicht. -/
theorem three_confirmations (h : ℤ) (w p : ℚ) (lo : -3 ≤ h) (hi : h ≤ 3) :
    (adapt p (adapt p (adapt p (h, w)))).2 = p := by
  have full (u : ℤ) (x : ℚ) (g : gain u (direction x p) = 1) :
      publish u x p = p := by rw [publish, g]; ring
  have fixed (u : ℤ) : publish u p p = p := by simp [publish]
  have quarter (u : ℤ) (x : ℚ) (g : gain u (direction x p) ≠ 1) :
      direction (publish u x p) p = direction x p := by
    have q : gain u (direction x p) = 1/4 := by unfold gain at *; split <;> simp_all
    rw [publish, q]
    unfold direction
    split_ifs <;> first | rfl | linarith
  let d := direction w p
  let y := publish h w p
  let u := advance h d
  let z := publish u y p
  change publish (advance u (direction y p)) z p = p
  by_cases a : gain h d = 1
  · have hy : y = p := full h w a
    have hz : z = p := by unfold z; rw [hy, fixed]
    rw [hz, fixed]
  have hy : direction y p = d := quarter h w a
  by_cases b : gain u (direction y p) = 1
  · rw [show z = p from full u y b, fixed]
  have hz : direction z p = d := (quarter u y b).trans hy
  apply full
  rw [hy, hz]
  have hd : d = 1 ∨ d = -1 := by
    by_cases zero : d = 0
    · simp [zero, gain] at a
    unfold d direction at *
    split_ifs <;> simp_all
  exact full_after_two h d hd lo hi 0

/-- Konkrete Schutzdauer bei Wechsel von +1 auf −1. -/
theorem protected_reversal :
    let a := adapt (-1) (3, 1)
    let b := adapt (-1) a
    a.2 = 1/2 ∧ b.2 = 1/8 ∧ (adapt (-1) b).2 = -1 := by
  norm_num [adapt, publish, gain, direction, advance]

end Cognitive
end Research
