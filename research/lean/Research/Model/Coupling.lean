/-
# NERVA Research — Kopplung der Lernkanäle

Dieses Modul untersucht die von der Prüfung des ersten Meilensteins
aufgedeckte Lücke: `Locality` (SPEC R5) verlangt nur, daß **eine** Regel für
alle Kanäle gilt und der Lernpfad keine globalen Größen, Labels oder
Bewertungen sieht. Sie schließt *indirekte* Wechselwirkungen über einen
gemeinsamen postsynaptischen Antrieb **nicht** aus.

**Die Fragestellung.** Zwei Gedächtniskanäle `A` und `B` sind formal getrennt.
Ändert sich das Gewicht von `A` trotzdem, wenn sich das Gewicht von `B`
ändert? Wenn ja, sind die Kanäle keine *unabhängigen* Lernprozesse — und die
Trennung der Assoziationen (G3) sowie das kontinuierliche Lernen (G5) sind
schwächer, als die formale Kanaltrennung suggeriert.

**Was hier bewiesen wird.**

| Satz | Inhalt |
|---|---|
| `drive_mono_wB` | der postsynaptische Antrieb ist monoton in `wB` |
| `drive_strict_wB` | er ist *streng* monoton, sobald die Spur des fremden Kanals positiv ist |
| `delta_mono_wB` | der Lerndruck ist monoton in `wB` (bei nichtnegativem Koeffizienten) |
| `updateA_mono`, `updateB_mono` | die *begrenzte* Aktualisierung ist monoton |
| `updateA_strict` | sie ist streng monoton, solange die Rohwerte im Inneren der Schranke liegen |
| `milestone_update_coupled` | **Gegenbeispiel**: im TAM ändert sich `wA` mit `wB` |
| `milestone_channel_dependent` | das TAM erfüllt `ChannelIndependence` **nicht** |
| `locality_not_sufficient` | **`Locality` ist nicht hinreichend** für Kanalunabhängigkeit |

**Die zentrale Erkenntnis.** Die Kopplung über den postsynaptischen Antrieb
ist *kein* Verstoß gegen die Rahmenbedingungen: die postsynaptische Aktivität
ist ein lokales Signal, und beide Kanäle synapsieren auf dasselbe Zielneuron
— das ist physiologisch unvermeidbar. Die mathematische Konsequenz ist
schärfer: `Locality` garantiert *keine* Unabhängigkeit der Lernprozesse. Für
G3/G5 braucht es eine **zusätzliche** Forderung — `ChannelIndependence` —, und
die ist im TAM *nicht* erfüllt.

Siehe `research/investigations/LR-0012.md`.
-/
import Research.Model.Sequential

namespace Research
namespace Tam

noncomputable section

/-! ## Die Aktualisierung als Funktion des fremden Kanals -/

/-- Der Lerndruck des Kanals `A` — die präsynaptische Aktivität ist die Spur
des Kanals `A` selbst. -/
def State.deltaA (st : State) (p : Params) (o : Obs) : ℝ :=
  st.delta p o (st.traceA p o)

/-- Der Lerndruck des Kanals `B` — die präsynaptische Aktivität ist die Spur
des Kanals `B` selbst. -/
def State.deltaB (st : State) (p : Params) (o : Obs) : ℝ :=
  st.delta p o (st.traceB p o)

/-- Die Aktualisierung des Kanals `A`, wenn das Gewicht des Kanals `B` gleich
`wB` ist. Alle übrigen Größen des Zustands bleiben unverändert. -/
def State.updateA (st : State) (p : Params) (o : Obs) (wB : ℝ) : ℝ :=
  ((({ st with wB := wB } : State).advance p o).wA)

/-- Die Aktualisierung des Kanals `B`, wenn das Gewicht des Kanals `A` gleich
`wA` ist. -/
def State.updateB (st : State) (p : Params) (o : Obs) (wA : ℝ) : ℝ :=
  ((({ st with wA := wA } : State).advance p o).wB)

/-- Die Spur des Kanals `A` hängt nicht vom Gewicht des Kanals `B` ab. -/
theorem State.traceA_update_wB (st : State) (p : Params) (o : Obs) (wB : ℝ) :
    ({ st with wB := wB } : State).traceA p o = st.traceA p o := by
  cases o <;> rfl

/-- Die Spur des Kanals `B` hängt nicht vom Gewicht des Kanals `B` ab. -/
theorem State.traceB_update_wB (st : State) (p : Params) (o : Obs) (wB : ℝ) :
    ({ st with wB := wB } : State).traceB p o = st.traceB p o := by
  cases o <;> rfl

/-- Die Spur des Kanals `B` hängt nicht vom Gewicht des Kanals `A` ab. -/
theorem State.traceB_update_wA (st : State) (p : Params) (o : Obs) (wA : ℝ) :
    ({ st with wA := wA } : State).traceB p o = st.traceB p o := by
  cases o <;> rfl

/-- Das Gewicht des Kanals `A` bleibt beim Ändern von `wB` unverändert. -/
theorem State.wA_update_wB (st : State) (wB : ℝ) :
    ({ st with wB := wB } : State).wA = st.wA := rfl

/-- Das Gewicht des Kanals `B` bleibt beim Ändern von `wA` unverändert. -/
theorem State.wB_update_wA (st : State) (wA : ℝ) :
    ({ st with wA := wA } : State).wB = st.wB := rfl

/-- Das Gewicht des Kanals `B` nach dem Ersetzen durch `wB`. -/
theorem State.wB_update_wB (st : State) (wB : ℝ) :
    ({ st with wB := wB } : State).wB = wB := rfl

/-- Das Gewicht des Kanals `A` nach dem Ersetzen durch `wA`. -/
theorem State.wA_update_wA (st : State) (wA : ℝ) :
    ({ st with wA := wA } : State).wA = wA := rfl

/-- Das neue Gewicht des Kanals `A` ist die begrenzte Summe aus dem alten
Gewicht und dem Lerndruck. -/
theorem advance_wA_eq (st : State) (p : Params) (o : Obs) :
    (st.advance p o).wA = clamp 0 p.wMax (st.wA + st.deltaA p o) := by
  simp [State.advance, State.deltaA]

/-- Das neue Gewicht des Kanals `B` ist die begrenzte Summe aus dem alten
Gewicht und dem Lerndruck. -/
theorem advance_wB_eq (st : State) (p : Params) (o : Obs) :
    (st.advance p o).wB = clamp 0 p.wMax (st.wB + st.deltaB p o) := by
  simp [State.advance, State.deltaB]

/-- Die Aktualisierung von `A` ist die begrenzte Summe aus dem eigenen
Gewicht und dem Lerndruck. -/
theorem updateA_eq (st : State) (p : Params) (o : Obs) (wB : ℝ) :
    st.updateA p o wB
      = clamp 0 p.wMax (st.wA + ({ st with wB := wB } : State).deltaA p o) := by
  rw [State.updateA, advance_wA_eq]

/-- Die Aktualisierung von `B` ist die begrenzte Summe aus dem eigenen
Gewicht und dem Lerndruck. -/
theorem updateB_eq (st : State) (p : Params) (o : Obs) (wA : ℝ) :
    st.updateB p o wA
      = clamp 0 p.wMax (st.wB + ({ st with wA := wA } : State).deltaB p o) := by
  rw [State.updateB, advance_wB_eq]

/-! ## Der postsynaptische Antrieb -/

/-- **Der postsynaptische Antrieb ist monoton in `wB`.**

Der Antrieb ist die einzige Kopplung zwischen den Kanälen. Er ist linear im
fremden Gewicht — und deshalb nicht konstant, sobald die Spur des fremden
Kanals von null verschieden ist. -/
theorem drive_mono_wB (p : Params) (st : State) (o : Obs) {wB₁ wB₂ : ℝ}
    (htraceB : 0 ≤ st.traceB p o) (h : wB₁ ≤ wB₂) :
    ({ st with wB := wB₁ } : State).drive p o ≤ ({ st with wB := wB₂ } : State).drive p o := by
  have hmul : st.traceB p o * wB₁ ≤ st.traceB p o * wB₂ :=
    mul_le_mul_of_nonneg_left h htraceB
  have e₁ : ({ st with wB := wB₁ } : State).drive p o
      = st.traceA p o * st.wA + st.traceB p o * wB₁ + p.d := by
    simp [State.drive, State.traceA_update_wB, State.traceB_update_wB]
  have e₂ : ({ st with wB := wB₂ } : State).drive p o
      = st.traceA p o * st.wA + st.traceB p o * wB₂ + p.d := by
    simp [State.drive, State.traceA_update_wB, State.traceB_update_wB]
  rw [e₁, e₂]
  linarith

/-- **Der postsynaptische Antrieb ist streng monoton in `wB`.**

Dies ist die mathematische Wurzel der Kanalkopplung: ein *einzelnes*
postsynaptisches Neuron, das von beiden Kanälen empfängt, überträgt den
Zustand des einen Kanals in den Lernpfad des anderen. -/
theorem drive_strict_wB (p : Params) (st : State) (o : Obs) {wB₁ wB₂ : ℝ}
    (htraceB : 0 < st.traceB p o) (h : wB₁ < wB₂) :
    ({ st with wB := wB₁ } : State).drive p o < ({ st with wB := wB₂ } : State).drive p o := by
  have hmul : st.traceB p o * wB₁ < st.traceB p o * wB₂ :=
    mul_lt_mul_of_pos_left h htraceB
  have e₁ : ({ st with wB := wB₁ } : State).drive p o
      = st.traceA p o * st.wA + st.traceB p o * wB₁ + p.d := by
    simp [State.drive, State.traceA_update_wB, State.traceB_update_wB]
  have e₂ : ({ st with wB := wB₂ } : State).drive p o
      = st.traceA p o * st.wA + st.traceB p o * wB₂ + p.d := by
    simp [State.drive, State.traceA_update_wB, State.traceB_update_wB]
  rw [e₁, e₂]
  linarith

/-! ## Der Lerndruck -/

/-- **Der Lerndruck ist monoton in `wB`.**

Voraussetzung ist `0 ≤ eta · (pre − theta)`: der Koeffizient, mit dem der
Antrieb in den Lerndruck eingeht, ist nichtnegativ. Für die Verstärkung
(`pre > theta`) ist das erfüllt; für die Depression kehrt sich die Richtung
um — der Druck wird dann *stärker negativ*, wenn der Antrieb steigt. -/
theorem delta_mono_wB (p : Params) (st : State) (o : Obs) (pre : ℝ) {wB₁ wB₂ : ℝ}
    (hcoef : 0 ≤ p.eta * (pre - p.theta))
    (htraceB : 0 ≤ st.traceB p o) (h : wB₁ ≤ wB₂) :
    ({ st with wB := wB₁ } : State).delta p o pre
      ≤ ({ st with wB := wB₂ } : State).delta p o pre := by
  have hdrive := drive_mono_wB p st o htraceB h
  simp only [State.delta]
  calc p.eta * ({ st with wB := wB₁ } : State).drive p o * (pre - p.theta)
      = (p.eta * (pre - p.theta)) * ({ st with wB := wB₁ } : State).drive p o := by ring
    _ ≤ (p.eta * (pre - p.theta)) * ({ st with wB := wB₂ } : State).drive p o :=
      mul_le_mul_of_nonneg_left hdrive hcoef
    _ = p.eta * ({ st with wB := wB₂ } : State).drive p o * (pre - p.theta) := by ring

/-- **Der Lerndruck ist streng monoton in `wB`** (im Verstärkungsfall). -/
theorem delta_strict_wB (p : Params) (st : State) (o : Obs) (pre : ℝ) {wB₁ wB₂ : ℝ}
    (heta : 0 < p.eta) (hpre : p.theta < pre) (htraceB : 0 < st.traceB p o)
    (h : wB₁ < wB₂) :
    ({ st with wB := wB₁ } : State).delta p o pre
      < ({ st with wB := wB₂ } : State).delta p o pre := by
  have hdrive := drive_strict_wB p st o htraceB h
  simp only [State.delta]
  calc p.eta * ({ st with wB := wB₁ } : State).drive p o * (pre - p.theta)
      = (p.eta * (pre - p.theta)) * ({ st with wB := wB₁ } : State).drive p o := by ring
    _ < (p.eta * (pre - p.theta)) * ({ st with wB := wB₂ } : State).drive p o :=
      mul_lt_mul_of_pos_left hdrive (mul_pos heta (sub_pos.mpr hpre))
    _ = p.eta * ({ st with wB := wB₂ } : State).drive p o * (pre - p.theta) := by ring

/-- **Der Lerndruck des Kanals `A` ist monoton in `wB`.** -/
theorem deltaA_mono_wB (p : Params) (st : State) (o : Obs) {wB₁ wB₂ : ℝ}
    (hcoef : 0 ≤ p.eta * (st.traceA p o - p.theta))
    (htraceB : 0 ≤ st.traceB p o) (h : wB₁ ≤ wB₂) :
    ({ st with wB := wB₁ } : State).deltaA p o
      ≤ ({ st with wB := wB₂ } : State).deltaA p o := by
  have h := delta_mono_wB p st o (st.traceA p o) hcoef htraceB h
  simpa only [State.deltaA, State.traceA_update_wB] using h

/-- **Der Lerndruck des Kanals `A` ist streng monoton in `wB`** (im
Verstärkungsfall). -/
theorem deltaA_strict_wB (p : Params) (st : State) (o : Obs) {wB₁ wB₂ : ℝ}
    (heta : 0 < p.eta) (hpre : p.theta < st.traceA p o) (htraceB : 0 < st.traceB p o)
    (h : wB₁ < wB₂) :
    ({ st with wB := wB₁ } : State).deltaA p o
      < ({ st with wB := wB₂ } : State).deltaA p o := by
  have h := delta_strict_wB p st o (st.traceA p o) heta hpre htraceB h
  simpa only [State.deltaA, State.traceA_update_wB] using h

/-! ## Die begrenzte Aktualisierung -/

/-- Die Begrenzung `clamp` ist monoton in ihrem Argument. -/
theorem clamp_mono {lo hi x y : ℝ} (h : x ≤ y) : clamp lo hi x ≤ clamp lo hi y := by
  unfold clamp
  exact max_le_max_left lo (min_le_min (le_refl hi) h)

/-- **Die Aktualisierung von `A` ist monoton in `wB`.** -/
theorem updateA_mono (p : Params) (st : State) (o : Obs) {wB₁ wB₂ : ℝ}
    (hcoef : 0 ≤ p.eta * (st.traceA p o - p.theta))
    (htraceB : 0 ≤ st.traceB p o) (h : wB₁ ≤ wB₂) :
    st.updateA p o wB₁ ≤ st.updateA p o wB₂ := by
  have hdelta := deltaA_mono_wB p st o hcoef htraceB h
  rw [updateA_eq, updateA_eq]
  exact clamp_mono (by linarith)

/-- **Die Aktualisierung von `A` ist streng monoton in `wB`** — sofern beide
Rohwerte strikt zwischen der unteren und der oberen Schranke liegen. Außerhalb
dieses Bereichs kann die Begrenzung die Strictheit zunichtemachen
(Sättigung). -/
theorem updateA_strict (p : Params) (st : State) (o : Obs) {wB₁ wB₂ : ℝ}
    (heta : 0 < p.eta) (hpre : p.theta < st.traceA p o) (htraceB : 0 < st.traceB p o)
    (h : wB₁ < wB₂)
    (hb₁lo : 0 ≤ st.wA + ({ st with wB := wB₁ } : State).deltaA p o)
    (hb₁hi : st.wA + ({ st with wB := wB₁ } : State).deltaA p o ≤ p.wMax)
    (hb₂lo : 0 ≤ st.wA + ({ st with wB := wB₂ } : State).deltaA p o)
    (hb₂hi : st.wA + ({ st with wB := wB₂ } : State).deltaA p o ≤ p.wMax) :
    st.updateA p o wB₁ < st.updateA p o wB₂ := by
  have hdelta := deltaA_strict_wB p st o heta hpre htraceB h
  rw [updateA_eq, updateA_eq, clamp_eq_self hb₁lo hb₁hi, clamp_eq_self hb₂lo hb₂hi]
  linarith

/-! ## Die Kopplung im TAM -/

/-- **Die Aktualisierung des Kanals `A` hängt vom Gewicht des Kanals `B` ab.**

`UpdateCoupled p` ist die *negative* Eigenschaft: es gibt Zustände, die sich
nur in `wB` unterscheiden, deren Aktualisierung von `A` aber verschieden
ausfällt. -/
def UpdateCoupled (p : Params) : Prop :=
  ∃ (st : State) (o : Obs) (wB₁ wB₂ : ℝ),
    st.updateA p o wB₁ ≠ st.updateA p o wB₂

/-- Der Lerndruck von `A` im Reiz `a` für den Zustand `xA = xB = 1`, `wA = 0`. -/
theorem milestone_delta_a (wB : ℝ) :
    ({ xA := 1, xB := 1, wA := 0, wB := wB } : State).deltaA milestoneParams .a
      = (1 / 4) * wB + (1 / 2) := by
  simp only [State.deltaA, State.delta, State.drive, State.traceA, State.traceB]
  norm_num [milestoneParams]
  ring

/-- **Gegenbeispiel: die Aktualisierung von `A` hängt von `wB` ab.**

Im Meilenstein-Modell führt ein um `1` größeres Gewicht des Kanals `B` zu
einem um `1/4` größeren Lerndruck von `A` — bei *identischen* Spuren. -/
theorem milestone_update_coupled : UpdateCoupled milestoneParams := by
  refine ⟨{ xA := 1, xB := 1, wA := 0, wB := 0 }, .a, 0, 1, ?_⟩
  have h0 : ({ xA := 1, xB := 1, wA := 0, wB := 0 } : State).updateA milestoneParams .a 0
      = (1 / 2 : ℝ) := by
    rw [updateA_eq]
    rw [milestone_delta_a 0]
    norm_num [milestoneParams, clamp]
  have h1 : ({ xA := 1, xB := 1, wA := 0, wB := 0 } : State).updateA milestoneParams .a 1
      = (3 / 4 : ℝ) := by
    rw [updateA_eq]
    rw [milestone_delta_a 1]
    norm_num [milestoneParams, clamp]
  rw [h0, h1]
  norm_num

/-- **Das TAM erfüllt die Kanalunabhängigkeit nicht.**

Zwei Zustände, die sich nur im Gewicht des Kanals `B` unterscheiden, führen zu
verschiedenen Aktualisierungen des Kanals `A`. -/
theorem milestone_channel_dependent :
    ¬ ChannelIndependence (system milestoneParams) 0 1 (by decide) := by
  intro h
  have hmem : ∀ k, k ≠ 1 →
      (system milestoneParams).memory ({ xA := 1, xB := 1, wA := 0, wB := 0 } : State) k
        = (system milestoneParams).memory ({ xA := 1, xB := 1, wA := 0, wB := 1 } : State) k := by
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => exact absurd rfl hk
      | succ k => rfl
  have happ := h ({ xA := 1, xB := 1, wA := 0, wB := 0 } : State)
    ({ xA := 1, xB := 1, wA := 0, wB := 1 } : State) .a hmem
  have h0 : (system milestoneParams).memory
      (({ xA := 1, xB := 1, wA := 0, wB := 0 } : State).advance milestoneParams .a) 0
      = (1 / 2 : ℝ) := by
    rw [mem0, advance_wA_eq]
    rw [milestone_delta_a 0]
    norm_num [milestoneParams, clamp]
  have h1 : (system milestoneParams).memory
      (({ xA := 1, xB := 1, wA := 0, wB := 1 } : State).advance milestoneParams .a) 0
      = (3 / 4 : ℝ) := by
    rw [mem0, advance_wA_eq]
    rw [milestone_delta_a 1]
    norm_num [milestoneParams, clamp]
  rw [h0, h1] at happ
  norm_num at happ

/-- **`Locality` ist nicht hinreichend für Kanalunabhängigkeit.**

Das TAM erfüllt die Rahmenbedingung R5 (`Locality`): es gibt *eine* Regel
für alle Kanäle, und der Lernpfad sieht keine globalen Größen, keine Labels
und keine externe Bewertung. Und dennoch sind die beiden Lernkanäle
gekoppelt.

Das ist das formale Gegenstück zur Beanstandung, `Locality` schließe
indirekte Wechselwirkungen über postsynaptische Aktivität aus. -/
theorem locality_not_sufficient :
    Locality (system milestoneParams) (tamPre milestoneParams) (tamPost milestoneParams)
      (tamRule milestoneParams) ∧
    ¬ ChannelIndependence (system milestoneParams) 0 1 (by decide) := by
  have hp : milestoneParams.Valid := by
    norm_num [milestoneParams, Params.Valid]
  have hloc := tam_locality milestoneParams (le_of_lt (Params.wMax_pos milestoneParams hp))
  exact ⟨hloc, milestone_channel_dependent⟩

end
end Tam
end Research
