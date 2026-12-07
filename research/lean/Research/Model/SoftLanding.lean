/-
# Weiche Landung — Übertragung des Meilensteins auf die NERVA-Regel

Dieses Modul untersucht die zentrale Übertragungsfrage aus `SPEC.md` §12:

> Eine in Lean bewiesene Eigenschaft gilt zunächst ausschließlich für das
> formalisierte Modell. Vor einer Übertragung auf die Rust-Implementierung muss
> geprüft werden, ob die mathematischen Definitionen der tatsächlichen
> Implementierung entsprechen.

Das Meilensteinmodell `Research.Tam` verwendet eine **harte Klemmung** des
Gewichts (`clamp 0 wMax`). Die produktive NERVA-Bibliothek verwendet dagegen die
**weiche Landung** `NERVA.softUpdate` (`src/learning/bounds.rs`,
`WeightBounds::soft_update`). Der in `Research.Model.TwoAssociation` bewiesene
Meilenstein ist damit nicht automatisch auf NERVA übertragbar.

Dieses Modul schließt die Lücke: es ersetzt die harte Klemmung durch die weiche
Landung **im formalisierten Modell** und beweist, dass der erste Meilenstein
(`SPEC.md` §8) auch dann gilt.

Die übertragbaren Aussagen sind:

* `soft_milestone` — Akquisition, Erhaltung, Selektivität, Stabilität und
  Lokalität bleiben unter der weichen Landung erhalten.
* `softUpdate_progress` — ein positiver Lerndruck erzeugt weiterhin eine *echte*
  Zunahme (keine Quantisierung).
* `softUpdate_at_min_neg` — ohne Lerndruck bleibt das Gewicht unverändert;
  das ist die Grundlage der Nicht-Beeinträchtigung fremder Kanäle.
* `soft_stability` — die Gewichte bleiben im Intervall `[0, wMax]`; das trägt G0.
-/
import Mathlib
import NERVA.Core.Basic
import NERVA.Learning.WeightUpdate
import Research.Goals
import Research.Model.TwoAssociation

namespace Research
namespace Tam

noncomputable section

/-! ## Hilfssätze zur weichen Landung -/

/-- Die weiche Teilstufe ist **positiv**, wenn der Lerndruck positiv ist.

Damit unterscheidet sich die weiche Landung von der harten Klemmung: auch
ein kleiner positiver Druck führt zu einem *echten* Zuwachs. -/
theorem softStepUp_pos {room delta : ℝ} (hr : 0 < room) (hd : 0 < delta) :
    0 < NERVA.softStepUp room delta := by
  unfold NERVA.softStepUp
  have hx : 0 < delta / room := div_pos hd hr
  have hexp : Real.exp (-(delta / room)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have : 0 < 1 - Real.exp (-(delta / room)) := by linarith
  exact mul_pos hr this

/-- **Die weiche Landung nach oben**, solange die obere Schranke nicht erreicht
ist. -/
theorem softUpdate_up (b : NERVA.WeightBounds) (w delta : ℝ) (hd : 0 ≤ delta)
    (hw : w < b.max) :
    NERVA.softUpdate b w delta = w + NERVA.softStepUp (b.max - w) delta := by
  have hroom : 0 < b.max - w := by linarith
  by_cases h : 0 ≤ delta
  · simp [NERVA.softUpdate, h, not_le_of_gt hroom]
  · exact False.elim (h hd)

/-- **Die weiche Landung nach unten**, solange die untere Schranke nicht erreicht
ist. -/
theorem softUpdate_down (b : NERVA.WeightBounds) (w delta : ℝ) (hd : delta < 0)
    (hw : b.min < w) :
    NERVA.softUpdate b w delta = w - NERVA.softStepUp (w - b.min) (-delta) := by
  have hroom : 0 < w - b.min := by linarith
  by_cases h : 0 ≤ delta
  · exact False.elim (not_le_of_gt hd h)
  · simp [NERVA.softUpdate, h, not_le_of_gt hroom]

/-- **Fortschritt bei positivem Lerndruck.** Ist das Gewicht unterhalb der
oberen Schranke und der Lerndruck positiv, so wächst das Gewicht streng. -/
theorem softUpdate_progress (b : NERVA.WeightBounds) {w delta : ℝ}
    (hw : b.min ≤ w ∧ w ≤ b.max) (hmax : w < b.max) (hd : 0 < delta) :
    w < NERVA.softUpdate b w delta := by
  have hzero : NERVA.softUpdate b w 0 = w := NERVA.softUpdate_zero b w hw
  have hstrict := NERVA.softUpdate_strict_up b hmax (le_refl 0) hd
  rw [hzero] at hstrict
  exact hstrict

/-- **Monotonie im Lerndruck** (für nichtnegative Lerndrücke).

Damit gilt: ein größerer Lerndruck führt zu einem größeren Gewicht. Das ist
die Grundlage der Erhaltung unter der weichen Landung. -/
theorem softUpdate_mono (b : NERVA.WeightBounds) {w delta₁ delta₂ : ℝ}
    (hw : b.min ≤ w ∧ w ≤ b.max) (hd₁ : 0 ≤ delta₁) (hd₂ : delta₁ ≤ delta₂) :
    NERVA.softUpdate b w delta₁ ≤ NERVA.softUpdate b w delta₂ := by
  have hd₂' : 0 ≤ delta₂ := le_trans hd₁ hd₂
  by_cases hwmax : w = b.max
  · subst hwmax
    have h1 : NERVA.softUpdate b b.max delta₁ = b.max := by
      simp [NERVA.softUpdate, hd₁]
    have h2 : NERVA.softUpdate b b.max delta₂ = b.max := by
      simp [NERVA.softUpdate, hd₂']
    rw [h1, h2]
  · by_cases hlt : delta₁ < delta₂
    · have hwlt : w < b.max := by
        rcases lt_or_eq_of_le hw.2 with h | h
        · exact h
        · exact False.elim (hwmax h)
      exact le_of_lt (NERVA.softUpdate_strict_up b hwlt hd₁ hlt)
    · have heq : delta₁ = delta₂ := le_antisymm hd₂ (le_of_not_gt hlt)
      subst heq
      exact le_rfl

/-- **Die obere Schranke wird nicht erreicht.** Die weiche Landung nähert sich
der Grenze nur asymptotisch.

Dies ist der zentrale Unterschied zur harten Klemmung, die die Grenze *exakt*
trifft. -/
theorem softUpdate_lt_max (b : NERVA.WeightBounds) {w delta : ℝ}
    (_hw : b.min ≤ w ∧ w ≤ b.max) (hmax : w < b.max) (hd : 0 ≤ delta) :
    NERVA.softUpdate b w delta < b.max := by
  have hroom : 0 < b.max - w := by linarith
  rw [softUpdate_up b w delta hd hmax]
  have hstep := NERVA.softStepUp_lt_room hroom hd
  linarith

/-! ## Das Modell mit weicher Landung -/

/-- Die Gewichtsschranke `[0, p.wMax]` in der Form der NERVA-Bibliothek. -/
def softBounds (p : Params) (hp : p.Valid) : NERVA.WeightBounds :=
  ⟨0, p.wMax, by norm_num, by linarith [Params.wMax_pos p hp]⟩

/-- Der elementare Schritt mit **weicher Landung**.

Der einzige Unterschied zu `State.advance` ist die Landung des Gewichts:
statt `clamp 0 wMax (w + δ)` wird `softUpdate ⟨0, wMax⟩ w δ` verwendet. -/
def State.advanceSoft (st : State) (p : Params) (hp : p.Valid) (o : Obs) : State :=
  { xA := st.traceA p o
    xB := st.traceB p o
    wA := NERVA.softUpdate (softBounds p hp) st.wA (st.delta p o (st.traceA p o))
    wB := NERVA.softUpdate (softBounds p hp) st.wB (st.delta p o (st.traceB p o)) }

/-- Das Zwei-Assoziations-Modell mit weicher Landung.

Wie `Tam.system` ist `systemSoft` bewusst ein `abbrev`, damit
`(systemSoft p hp).State` bei Instanztransparenz reduziert. -/
abbrev systemSoft (p : Params) (hp : p.Valid) : System Obs :=
  { State := State
    initial := { xA := 0, xB := 0, wA := 0, wB := 0 }
    advance := fun st o => st.advanceSoft p hp o
    reading := fun o => match o with
      | .idle => 0
      | .a => 1
      | .b => 2
      | .both => 3
    respond := fun st o => match o with
      | .idle => 0
      | .a => st.wA
      | .b => st.wB
      | .both => st.wA + st.wB
    memory := fun st k => match k with
      | 0 => st.wA
      | 1 => st.wB
      | (_ + 2) => 0
    readout := fun st => st.wA + st.wB }

/-- Die präsynaptische Aktivität — identisch zur harten Variante. -/
def softPre (p : Params) : State → Obs → Channel → ℝ := tamPre p

/-- Die postsynaptische Aktivität — identisch zur harten Variante. -/
def softPost (p : Params) : State → Obs → ℝ := tamPost p

/-- Die lokale Lernregel mit weicher Landung.

Sie liest wie die harte Variante genau drei Größen: präsynaptische Aktivität,
postsynaptische Aktivität und eigenes Gewicht. -/
def softRule (p : Params) (hp : p.Valid) : ℝ → ℝ → ℝ → ℝ :=
  fun pre post w =>
    NERVA.softUpdate (softBounds p hp) w (p.eta * post * (pre - p.theta)) - w

/-! ## Die Schranken -/

/-- **Die weiche Landung erhält die Gewichtsschranken.**

Damit ist die Grundlage von G0 (Stabilität) auch für die weiche Variante
gesichert: das Gedächtnis kann die Schranke nicht verlassen. -/
theorem softUpdate_bounds {p : Params} (hp : p.Valid) (delta : ℝ) {w : ℝ}
    (hw : 0 ≤ w ∧ w ≤ p.wMax) :
    0 ≤ NERVA.softUpdate (softBounds p hp) w delta ∧
      NERVA.softUpdate (softBounds p hp) w delta ≤ p.wMax := by
  have h := NERVA.softUpdate_mem (softBounds p hp) w delta ⟨hw.1, hw.2⟩
  constructor
  · simpa [softBounds] using h.1
  · simpa [softBounds] using h.2

/-- Die Gewichte bleiben im zulässigen Bereich. -/
theorem advanceSoft_bounds {p : Params} (hp : p.Valid) {st : State} (h : st.Inv p)
    (o : Obs) : (st.advanceSoft p hp o).Inv p := by
  have htrA := traceA_mem hp h.1 (o := o)
  have htrB := traceB_mem hp h.1 (o := o)
  refine ⟨⟨htrA.1, htrA.2, htrB.1, htrB.2⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact NERVA.softUpdate_nonneg (softBounds p hp) st.wA (st.delta p o (st.traceA p o))
      ⟨h.2.1, h.2.2.1⟩
  · have hb := softUpdate_bounds hp (st.delta p o (st.traceA p o)) ⟨h.2.1, h.2.2.1⟩
    exact hb.2
  · exact NERVA.softUpdate_nonneg (softBounds p hp) st.wB (st.delta p o (st.traceB p o))
      ⟨h.2.2.2.1, h.2.2.2.2⟩
  · have hb := softUpdate_bounds hp (st.delta p o (st.traceB p o)) ⟨h.2.2.2.1, h.2.2.2.2⟩
    exact hb.2

/-- Die Reizfolge des weichen Modells. -/
def State.runListSoft (st : State) (p : Params) (hp : p.Valid) (e : List Obs) : State :=
  List.foldl (fun st o => st.advanceSoft p hp o) st e

/-- Die leere Reizfolge ändert nichts. -/
theorem runListSoft_nil (st : State) (p : Params) (hp : p.Valid) :
    st.runListSoft p hp [] = st := by
  simp [State.runListSoft]

/-- Die Reizfolge beginnt mit einem Schritt. -/
theorem runListSoft_cons (st : State) (p : Params) (hp : p.Valid) (o : Obs) (e : List Obs) :
    st.runListSoft p hp (o :: e) = (st.advanceSoft p hp o).runListSoft p hp e := by
  simp [State.runListSoft, List.foldl_cons]

/-- `System.run` des weichen Modells ist die Reizfolge des weichen Modells. -/
theorem system_run_eq_soft (p : Params) (hp : p.Valid) (e : List Obs) :
    (systemSoft p hp).run e = (systemSoft p hp).initial.runListSoft p hp e := by
  rfl

/-- Die Invariante bleibt unter beliebig vielen Schritten erhalten. -/
theorem inv_runList_soft {p : Params} (hp : p.Valid) :
    ∀ (st : State) (e : List Obs), st.Inv p →
      (st.runListSoft p hp e).Inv p := by
  intro st e
  induction e generalizing st with
  | nil => intro h; exact h
  | cons o e ih =>
      intro h
      exact ih (st.advanceSoft p hp o) (advanceSoft_bounds hp h o)

/-- Jeder erreichbare Zustand des weichen Modells erfüllt die Invariante. -/
theorem inv_reachable_soft {p : Params} (hp : p.Valid) {st : State}
    (hr : (systemSoft p hp).Reachable st) : st.Inv p := by
  obtain ⟨e, h⟩ := hr
  have hrun : (systemSoft p hp).run e = st := by simpa [System.run] using h
  rw [← hrun, system_run_eq_soft]
  exact inv_runList_soft hp _ _ (initial_inv hp)

/-- **Die Schranken des Gedächtnisses** (weiche Variante). -/
theorem mem_le_soft {p : Params} (hp : p.Valid) {st : State} (h : st.Inv p) (k : Channel) :
    |(systemSoft p hp).memory st k| ≤ p.wMax := by
  have h0 : 0 ≤ st.wA := h.2.1
  have h1 : st.wA ≤ p.wMax := h.2.2.1
  have h2 : 0 ≤ st.wB := h.2.2.2.1
  have h3 : st.wB ≤ p.wMax := h.2.2.2.2
  have h4 : 0 ≤ p.wMax := le_trans h0 h1
  rcases k with _ | k
  · have hm : (systemSoft p hp).memory st 0 = st.wA := rfl
    rw [hm, abs_of_nonneg h0]
    exact h1
  rcases k with _ | k
  · have hm : (systemSoft p hp).memory st 1 = st.wB := rfl
    rw [hm, abs_of_nonneg h2]
    exact h3
  · have hm : (systemSoft p hp).memory st (k + 2) = 0 := rfl
    rw [hm, abs_of_nonneg (le_refl 0)]
    exact h4

/-- **Die Schranken der Antwort** (weiche Variante). -/
theorem respond_le_soft {p : Params} (hp : p.Valid) {st : State} (h : st.Inv p) (o : Obs) :
    |(systemSoft p hp).respond st o| ≤ 2 * p.wMax := by
  have h0 : 0 ≤ st.wA := h.2.1
  have h1 : st.wA ≤ p.wMax := h.2.2.1
  have h2 : 0 ≤ st.wB := h.2.2.2.1
  have h3 : st.wB ≤ p.wMax := h.2.2.2.2
  have h4 : 0 ≤ p.wMax := le_trans h0 h1
  cases o with
  | idle =>
      have hr : (systemSoft p hp).respond st .idle = 0 := rfl
      rw [hr, abs_of_nonneg (le_refl 0)]
      linarith
  | a =>
      have hr : (systemSoft p hp).respond st .a = st.wA := rfl
      rw [hr, abs_of_nonneg h0]
      linarith
  | b =>
      have hr : (systemSoft p hp).respond st .b = st.wB := rfl
      rw [hr, abs_of_nonneg h2]
      linarith
  | both =>
      have hr : (systemSoft p hp).respond st .both = st.wA + st.wB := rfl
      rw [hr, abs_of_nonneg (by linarith)]
      linarith

/-- **Stabilität (G0) auch mit weicher Landung.** -/
theorem soft_stability {p : Params} (hp : p.Valid) :
    Stability (systemSoft p hp) (2 * p.wMax) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [Params.wMax_pos p hp]
  · intro st hr
    have h := inv_reachable_soft hp hr
    have h0 : 0 ≤ st.wA := h.2.1
    have h1 : st.wA ≤ p.wMax := h.2.2.1
    have h2 : 0 ≤ st.wB := h.2.2.2.1
    have h3 : st.wB ≤ p.wMax := h.2.2.2.2
    have hrw : (systemSoft p hp).readout st = st.wA + st.wB := rfl
    rw [hrw, abs_of_nonneg (by linarith)]
    linarith
  · intro st hr k
    have h := inv_reachable_soft hp hr
    exact (mem_le_soft hp h k).trans (by linarith [Params.wMax_pos p hp])
  · intro st hr o
    have h := inv_reachable_soft hp hr
    exact respond_le_soft hp h o

/-! ## Die erworbene Stärke -/

/-- Die Stärke, die die weiche Landung beim ersten Schritt garantiert. -/
def Params.softGap (p : Params) : ℝ :=
  NERVA.softStepUp p.wMax (p.eta * p.d * (p.peak - p.theta))

/-- Die erworbene Stärke ist positiv. -/
theorem Params.softGap_pos {p : Params} (hp : p.Valid) : 0 < p.softGap := by
  have hdelta : 0 < p.eta * p.d * (p.peak - p.theta) := by
    have h1 : 0 < p.eta * p.d := mul_pos (Params.eta_pos p hp) (Params.d_pos p hp)
    have h2 : 0 < p.peak - p.theta := by linarith [Params.theta_lt_peak p hp]
    exact mul_pos h1 h2
  exact softStepUp_pos (Params.wMax_pos p hp) hdelta

/-- Die erworbene Stärke bleibt unter der Schranke. -/
theorem Params.softGap_le {p : Params} (hp : p.Valid) : p.softGap ≤ p.wMax := by
  have hdelta : 0 ≤ p.eta * p.d * (p.peak - p.theta) := by
    have h1 : 0 ≤ p.eta * p.d :=
      mul_nonneg (le_of_lt (Params.eta_pos p hp)) (le_of_lt (Params.d_pos p hp))
    have h2 : 0 ≤ p.peak - p.theta := by linarith [Params.theta_lt_peak p hp]
    exact mul_nonneg h1 h2
  exact le_of_lt (NERVA.softStepUp_lt_room (Params.wMax_pos p hp) hdelta)

/-- **An der unteren Schranke ist die weiche Landung die Teilstufe.** -/
theorem softUpdate_at_zero {p : Params} (hp : p.Valid) {delta : ℝ} (hd : 0 < delta) :
    NERVA.softUpdate (softBounds p hp) 0 delta = NERVA.softStepUp p.wMax delta := by
  have hmax : (0 : ℝ) < (softBounds p hp).max := by
    simp only [softBounds]
    exact Params.wMax_pos p hp
  have h := softUpdate_up (softBounds p hp) 0 delta (le_of_lt hd) hmax
  simpa [softBounds] using h

/-- **An der unteren Schranke mit nichtpositivem Druck bleibt das Gewicht null.** -/
theorem softUpdate_at_zero_nonpos {p : Params} (hp : p.Valid) {delta : ℝ} (hd : delta ≤ 0) :
    NERVA.softUpdate (softBounds p hp) 0 delta = 0 := by
  have hmin : (softBounds p hp).min = 0 := rfl
  by_cases hlt : delta < 0
  · simp [NERVA.softUpdate, not_le_of_gt hlt, hmin]
  · have hd0 : delta = 0 := le_antisymm hd (le_of_not_gt hlt)
    subst hd0
    have hmax : (0 : ℝ) < (softBounds p hp).max := by
      simp only [softBounds]
      exact Params.wMax_pos p hp
    have h := softUpdate_up (softBounds p hp) 0 0 (le_refl 0) hmax
    have hz : NERVA.softStepUp p.wMax 0 = 0 := by
      unfold NERVA.softStepUp
      rw [zero_div, neg_zero, Real.exp_zero]
      ring
    simpa [softBounds, hz] using h

/-! ## Die beiden Reizfolgen -/

/-- **Nach dem Reiz `a`** ist Kanal A auf der erworbenen Stärke, Kanal B
unverändert. -/
theorem run_a_soft {p : Params} (hp : p.Valid) :
    (systemSoft p hp).run [.a] = { xA := p.peak, xB := 0, wA := p.softGap, wB := 0 } := by
  have hdelta : 0 < p.eta * p.d * (p.peak - p.theta) := by
    have h1 : 0 < p.eta * p.d := mul_pos (Params.eta_pos p hp) (Params.d_pos p hp)
    have h2 : 0 < p.peak - p.theta := by linarith [Params.theta_lt_peak p hp]
    exact mul_pos h1 h2
  rw [System.run_singleton]
  simp only [State.advanceSoft, State.traceA, State.traceB, State.drive, State.delta,
    mul_zero, add_zero, zero_add]
  have hdeltaB : p.eta * p.d * (0 - p.theta) ≤ 0 := by
    have hdrive : 0 < p.d := Params.d_pos p hp
    have heta : 0 < p.eta := Params.eta_pos p hp
    have hth : 0 - p.theta ≤ 0 := by linarith [Params.theta_nonneg p hp]
    have h3 : 0 ≤ p.eta * p.d := mul_nonneg heta.le hdrive.le
    exact mul_nonpos_of_nonneg_of_nonpos h3 hth
  rw [softUpdate_at_zero hp hdelta, softUpdate_at_zero_nonpos hp hdeltaB]
  rfl

/-- **Nach dem Reiz `b`** ist Kanal B auf der erworbenen Stärke, Kanal A
unverändert. -/
theorem run_b_soft {p : Params} (hp : p.Valid) :
    (systemSoft p hp).run [.b] = { xA := 0, xB := p.peak, wA := 0, wB := p.softGap } := by
  have hdelta : 0 < p.eta * p.d * (p.peak - p.theta) := by
    have h1 : 0 < p.eta * p.d := mul_pos (Params.eta_pos p hp) (Params.d_pos p hp)
    have h2 : 0 < p.peak - p.theta := by linarith [Params.theta_lt_peak p hp]
    exact mul_pos h1 h2
  rw [System.run_singleton]
  simp only [State.advanceSoft, State.traceA, State.traceB, State.drive, State.delta,
    mul_zero, add_zero, zero_add]
  have hdeltaA : p.eta * p.d * (0 - p.theta) ≤ 0 := by
    have hdrive : 0 < p.d := Params.d_pos p hp
    have heta : 0 < p.eta := Params.eta_pos p hp
    have hth : 0 - p.theta ≤ 0 := by linarith [Params.theta_nonneg p hp]
    have h3 : 0 ≤ p.eta * p.d := mul_nonneg heta.le hdrive.le
    exact mul_nonpos_of_nonneg_of_nonpos h3 hth
  rw [softUpdate_at_zero hp hdelta, softUpdate_at_zero_nonpos hp hdeltaA]
  rfl

/-! ## Erhaltung unter der weichen Landung -/

/-- **Erhaltung:** Unter der Bedingung `rho · peak ≥ theta` wird die erste
Assoziation durch die zweite Erfahrung *nicht* geschwächt. -/
theorem run_ab_wA_ge_soft {p : Params} (hp : p.Valid)
    (htrace : p.rho * p.peak ≥ p.theta) :
    (systemSoft p hp).memory ((systemSoft p hp).run ([.a] ++ [.b])) 0 ≥ p.softGap := by
  have hdrive : 0 < p.rho * p.peak * p.softGap + p.d := by
    have h1 : 0 ≤ p.rho * p.peak * p.softGap :=
      mul_nonneg
        (mul_nonneg (le_of_lt (Params.rho_pos p hp)) (le_of_lt (Params.peak_pos p hp)))
        (le_of_lt (Params.softGap_pos hp))
    linarith [Params.d_pos p hp]
  have hdelta : 0 ≤ p.eta * (p.rho * p.peak * p.softGap + p.d) *
      (p.rho * p.peak - p.theta) := by
    have h1 : 0 ≤ p.eta := le_of_lt (Params.eta_pos p hp)
    have h3 : 0 ≤ p.rho * p.peak - p.theta := by linarith
    exact mul_nonneg (mul_nonneg h1 (le_of_lt hdrive)) h3
  rw [System.run_append, System.runFrom_cons, System.runFrom_nil, run_a_soft]
  simp only [State.advanceSoft, State.traceA, State.traceB, State.drive, State.delta,
    mul_zero, add_zero]
  have hwmem : (softBounds p hp).min ≤ p.softGap ∧ p.softGap ≤ (softBounds p hp).max := by
    refine ⟨?_, ?_⟩
    · simp only [softBounds]; exact le_of_lt (Params.softGap_pos hp)
    · simp only [softBounds]; exact Params.softGap_le hp
  have hmono := softUpdate_mono (softBounds p hp) hwmem (le_refl 0) hdelta
  have hzero := NERVA.softUpdate_zero (softBounds p hp) p.softGap hwmem
  rw [hzero] at hmono
  exact hmono

/-! ## Lokalität -/

/-- **Die weiche Lernregel ist lokal.** -/
theorem soft_locality {p : Params} (hp : p.Valid) :
    Locality (systemSoft p hp) (softPre p) (softPost p) (softRule p hp) := by
  intro st o k
  cases k with
  | zero =>
      simp only [softPre, softPost, softRule]
      rfl
  | succ k =>
      cases k with
      | zero =>
          simp only [softPre, softPost, softRule]
          rfl
      | succ k =>
          have hwmem : (softBounds p hp).min ≤ 0 ∧ 0 ≤ (softBounds p hp).max := by
            refine ⟨by simp [softBounds], ?_⟩
            simp only [softBounds]
            linarith [Params.wMax_pos p hp]
          have hzero := NERVA.softUpdate_zero (softBounds p hp) 0 hwmem
          simp only [softPre, tamPre, softPost, softRule, sub_self, sub_zero, mul_zero]
          rw [hzero]

/-! ## Der Meilenstein mit weicher Landung -/

/-- **Übertragungssatz: Der erste Meilenstein gilt auch unter der weichen Landung.**

Damit ist der in `Research.Model.TwoAssociation` bewiesene Meilenstein auf die
*produktive* NERVA-Regel (`WeightBounds::soft_update`) übertragen — unter
denselben Annahmen, insbesondere `rho · peak ≥ theta`.

Die Gültigkeit bleibt auf das formalisierte Modell beschränkt: die numerische
Übertragbarkeit auf `f32` und die Wechselwirkung mit den übrigen
NERVA-Mechanismen sind damit **nicht** bewiesen (siehe `SPEC.md` §12). -/
theorem soft_milestone {p : Params} (hp : p.Valid)
    (htrace : p.rho * p.peak ≥ p.theta) :
    ∃ (gap : ℝ),
      0 < gap ∧
      Acquisition (systemSoft p hp) [.a] .a 0 gap ∧
      Acquisition (systemSoft p hp) [.b] .b 1 gap ∧
      Retention (systemSoft p hp) [.a] [.b] 0 0 ∧
      Selectivity (systemSoft p hp) [.a] [.b] .a .b 0 1 gap ∧
      Stability (systemSoft p hp) (2 * p.wMax) ∧
      Locality (systemSoft p hp) (softPre p) (softPost p) (softRule p hp) := by
  have hmemA : (systemSoft p hp).memory ((systemSoft p hp).run [.a]) 0 = p.softGap := by
    rw [run_a_soft]
  have hmemAinit : (systemSoft p hp).memory (systemSoft p hp).initial 0 = 0 := by rfl
  have hmemA1 : (systemSoft p hp).memory ((systemSoft p hp).run [.a]) 1 = 0 := by
    rw [run_a_soft]
  have hrespA : (systemSoft p hp).respond ((systemSoft p hp).run [.a]) .a = p.softGap := by
    rw [run_a_soft]
  have hrespAinit : (systemSoft p hp).respond (systemSoft p hp).initial .a = 0 := by rfl
  have hrespAb : (systemSoft p hp).respond ((systemSoft p hp).run [.a]) .b = 0 := by
    rw [run_a_soft]
  have hmemB : (systemSoft p hp).memory ((systemSoft p hp).run [.b]) 1 = p.softGap := by
    rw [run_b_soft]
  have hmemBinit : (systemSoft p hp).memory (systemSoft p hp).initial 1 = 0 := by rfl
  have hmemB0 : (systemSoft p hp).memory ((systemSoft p hp).run [.b]) 0 = 0 := by
    rw [run_b_soft]
  have hrespB : (systemSoft p hp).respond ((systemSoft p hp).run [.b]) .b = p.softGap := by
    rw [run_b_soft]
  have hrespBinit : (systemSoft p hp).respond (systemSoft p hp).initial .b = 0 := by rfl
  have hsep : (systemSoft p hp).Separates .a .b p.softGap := by
    refine ⟨(systemSoft p hp).run [.a], System.reachable_run (systemSoft p hp) [.a], ?_⟩
    rw [hrespA, hrespAb, sub_zero, abs_of_nonneg (le_of_lt (Params.softGap_pos hp))]
  refine ⟨p.softGap, Params.softGap_pos hp, ?_, ?_, ?_, ?_, soft_stability hp,
    soft_locality hp⟩
  · refine ⟨Params.softGap_pos hp, ?_, ?_⟩
    · rw [hmemA, hmemAinit, sub_zero, abs_of_nonneg (le_of_lt (Params.softGap_pos hp))]
    · rw [hrespA, hrespAinit, sub_zero, abs_of_nonneg (le_of_lt (Params.softGap_pos hp))]
  · refine ⟨Params.softGap_pos hp, ?_, ?_⟩
    · rw [hmemB, hmemBinit, sub_zero, abs_of_nonneg (le_of_lt (Params.softGap_pos hp))]
    · rw [hrespB, hrespBinit, sub_zero, abs_of_nonneg (le_of_lt (Params.softGap_pos hp))]
  · refine ⟨le_refl 0, ?_⟩
    rw [hmemA]
    have hge := run_ab_wA_ge_soft hp htrace
    linarith
  · refine ⟨Params.softGap_pos hp, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmemA, hmemAinit, sub_zero, abs_of_nonneg (le_of_lt (Params.softGap_pos hp))]
    · rw [hmemB, hmemBinit, sub_zero, abs_of_nonneg (le_of_lt (Params.softGap_pos hp))]
    · rw [hmemA1, hmemAinit]
    · rw [hmemB0, hmemBinit]
    · exact hsep

end
end Tam
end Research
