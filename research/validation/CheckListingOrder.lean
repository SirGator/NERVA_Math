import Mathlib

/-!
H243. Maßgeblich ist der erste sichtbare Ordner der Liste. Die Zuordnung
vom Bildschirm zu den Zeichen prüft das Labor getrennt. Hier zählt eine
fehlende oder ungültige Antwort als kein Treffer.
-/
namespace Research.ListingOrder

section Allgemein
variable {I α : Type*} [Fintype I] [DecidableEq α]

def trifft (z : Option α) (ziel : α) : ℕ := if z = some ziel then 1 else 0

theorem trifft_le_eins (z : Option α) (ziel : α) : trifft z ziel ≤ 1 := by
  unfold trifft
  split <;> decide

/-- Die Antwort darf vom Ordner abhängen. Bleibt sie je Ordner bei
beiden Fragen gleich, ist höchstens ein Treffer pro Paar möglich.
Die Endzeichen verschiedener Ordner dürfen übereinstimmen. -/
theorem gleiche_antwort (anfang ende : I → α) (verschieden : ∀ i, anfang i ≠ ende i)
    (z : I → Option α) :
    ∑ i, (trifft (z i) (anfang i) + trifft (z i) (ende i)) ≤ Fintype.card I := by
  calc
    _ ≤ ∑ _i : I, 1 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : z i = some (anfang i)
      · simp [trifft, h, verschieden i]
      · have null : trifft (z i) (anfang i) = 0 := by simp [trifft, h]
        simpa only [null, zero_add] using trifft_le_eins (z i) (ende i)
    _ = _ := by simp

/-- Sobald zwei Endzeichen verschieden sind, verfehlt jede für alle
Ordner konstante Antwort mindestens einen Fall. -/
theorem konstante_antwort (ende : I → α) (verschieden : ∃ i j, ende i ≠ ende j)
    (z : Option α) : ∑ i, trifft z (ende i) < Fintype.card I := by
  obtain ⟨i, j, h⟩ := verschieden
  have fehlt : ∃ k, z ≠ some (ende k) := by
    by_cases hz : z = some (ende i)
    · exact ⟨j, by simp [hz, h]⟩
    · exact ⟨i, hz⟩
  obtain ⟨k, hk⟩ := fehlt
  calc
    _ < ∑ _i : I, 1 := by
      apply Finset.sum_lt_sum
      · exact fun x _ => trifft_le_eins z (ende x)
      · exact ⟨k, Finset.mem_univ _, by simp [trifft, hk]⟩
    _ = _ := by simp
end Allgemein

/-- In der vierten Aufzeichnung steht Desktop vor Dfern.
Die geforderten Antworten sind Kleinbuchstaben. -/
def anfang : Fin 4 → Char := !['a', 'b', 'c', 'd']
def ende : Fin 4 → Char := !['n', 'n', 'n', 'p']

theorem verschieden (i : Fin 4) : anfang i ≠ ende i := by
  fin_cases i <;> decide

theorem hoechstens_vier (z : Fin 4 → Option Char) :
    ∑ i, (trifft (z i) (anfang i) + trifft (z i) (ende i)) ≤ 4 := by
  simpa using gleiche_antwort anfang ende verschieden z

theorem vier_erreichbar :
    ∑ i, (trifft (some (anfang i)) (anfang i) + trifft (some (anfang i)) (ende i)) = 4 := by
  simp [trifft, verschieden]

theorem hoechstens_drei (z : Option Char) : ∑ i, trifft z (ende i) ≤ 3 := by
  have h := konstante_antwort ende ⟨0, 3, by decide⟩ z
  rw [Fintype.card_fin] at h
  omega

theorem drei_mit_n : ∑ i, trifft (some 'n') (ende i) = 3 := by
  rw [Fin.sum_univ_four]
  decide

end Research.ListingOrder
