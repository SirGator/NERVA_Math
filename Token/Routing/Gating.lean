/-
# NERVA Token — Weiches Routing (Gating)

Der Architekturplan (§6) startet mit **Soft-Routing**: jede Verbindung bekommt ein
kontinuierliches Gate in `[0,1]`, das ihren Beitrag skaliert. Der Signaltyp bleibt
dabei unverändert — das Vorzeichen kommt weiterhin aus `NERVA.Polarity`, die
Magnitude aus `NERVA.Weight`. Diese Datei definiert deshalb nur das Gate und den
gated-Beitrag; Graph, Gewicht und Polarität werden wiederverwendet.

Zentrale Sätze:

* `abs_gated_le` — ein Gate kann den Betrag eines Kantenbeitrags nie vergrößern.
* `abs_gatedAggregate_le` — das Aggregat eines Neurons bleibt durch die Summe der
  ungegateten Beträge beschränkt.
* `gatedAggregate_static` — Soft-Routing mit Gate `1` ist exakt statisches Routing.
* `gated_zero_gate` — Gate `0` entfernt den Beitrag (Vorstufe von Sparse-Routing).

Wichtig: Die Schranke gilt **termweise**. Der Betrag einer Summe kann durch Gating
wachsen (Vorzeichen heben sich dann weniger auf) — deshalb wird hier keine
Monotonie der Summe behauptet.
-/
import Mathlib
import NERVA.Core.Basic

namespace NERVA.Token

noncomputable section

/-- Ein weiches Routing-Gate liegt in `[0,1]`. -/
def IsGate (g : ℝ) : Prop := 0 ≤ g ∧ g ≤ 1

/-- Beitrag einer Kante: Gate × Gewichtsmagnitude × Ausgabe. -/
def gated (g : ℝ) (w : Weight) (y : ℝ) : ℝ := g * w.value * y

/-- Aggregat aller Kanten eines Zielneurons (Plan §5: `x_{i,c}`). -/
def gatedAggregate {ι : Type} (s : Finset ι) (g : ι → ℝ) (w : ι → Weight) (y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, gated (g i) (w i) (y i)

/-- Statisches Aggregat: alle Gates stehen auf `1`. -/
def staticAggregate {ι : Type} (s : Finset ι) (w : ι → Weight) (y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, (w i).value * y i

/-- Gate `0` entfernt den Kantenbeitrag vollständig. -/
@[simp] theorem gated_zero_gate (w : Weight) (y : ℝ) : gated 0 w y = 0 := by
  simp [gated]

/-- Gate `1` ist der statische Beitrag. -/
@[simp] theorem gated_one_gate (w : Weight) (y : ℝ) : gated 1 w y = w.value * y := by
  simp [gated]

/-- Ein Gate verkleinert den Betrag eines Kantenbeitrags nie. -/
theorem abs_gated_le {g : ℝ} (hg : IsGate g) (w : Weight) (y : ℝ) :
    |gated g w y| ≤ w.value * |y| := by
  have hw : 0 ≤ w.value := w.nonneg
  calc |gated g w y|
      = |g * w.value| * |y| := by rw [gated, abs_mul]
    _ = (g * w.value) * |y| := by rw [abs_of_nonneg (mul_nonneg hg.1 hw)]
    _ ≤ w.value * |y| := by
        have hle : g * w.value ≤ w.value := by
          calc g * w.value ≤ 1 * w.value := mul_le_mul_of_nonneg_right hg.2 hw
            _ = w.value := one_mul _
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg y)

/-- **Schranke des Aggregats.** Bei lauter gültigen Gates bleibt das Aggregat eines
Neurons durch die Summe der ungegateten Beträge beschränkt. -/
theorem abs_gatedAggregate_le {ι : Type} (s : Finset ι) (g : ι → ℝ) (w : ι → Weight)
    (y : ι → ℝ) (hg : ∀ i ∈ s, IsGate (g i)) :
    |gatedAggregate s g w y| ≤ ∑ i ∈ s, (w i).value * |y i| := by
  calc |gatedAggregate s g w y|
      = |∑ i ∈ s, gated (g i) (w i) (y i)| := rfl
    _ ≤ ∑ i ∈ s, |gated (g i) (w i) (y i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, (w i).value * |y i| := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact abs_gated_le (hg i hi) (w i) (y i)

/-- Soft-Routing mit durchgängigem Gate `1` ist exakt das statische Aggregat. -/
theorem gatedAggregate_static {ι : Type} (s : Finset ι) (w : ι → Weight) (y : ι → ℝ) :
    gatedAggregate s (fun _ => 1) w y = staticAggregate s w y := by
  simp [gatedAggregate, staticAggregate, gated]

end
end NERVA.Token
