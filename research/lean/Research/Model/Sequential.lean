/- 
# NERVA Research — Sequenzieller Erwerb und gemeinsamer Abruf

Dieses Modul schließt die Lücke, die die Prüfung des ersten Meilensteins
aufgedeckt hat: der bisherige Satz `Research.Tam.milestone_two_association`
beweist den Erwerb von A und den Erwerb von B aus **jeweils eigenen**
Reizfolgen (`run [.a]` und `run [.b]`). Er beweist *nicht*, daß beide
Assoziationen aus **einer** Lernhistorie stammen und danach **gemeinsam**
abrufbar sind.

Hier wird genau das bewiesen:

* `run_ab_wB_ge` — die zweite Assoziation wird **innerhalb** der gemeinsamen
  Historie `run ([.a] ++ [.b])` erworben. Diese Aussage gilt **ohne** die
  Annahme über die überlebende Spur.
* `milestone_joint` — beide Assoziationen stammen aus einer Lernhistorie,
  der erste Inhalt überlebt, und beide Inhalte sind am Ende **gleichzeitig**
  abrufbar.
* `milestone_joint_superposition` — der Abruf der *Kombination* liefert die
  Summe der beiden Einzelinhalte.
* `milestone_joint_retrieval_separable` — der Abruf eines Inhalts ist durch
  den anderen Inhalt nicht verfälscht.
* `milestone_joint_concrete` — derselbe Nachweis für ein konkretes
  Parameterset, mit einer **skalenrelativen** Schwelle: der erworbene
  Abstand beträgt die Hälfte der Spuramplitude, nicht eine beliebige
  verschwindend kleine Größe.

Siehe `research/investigations/LR-0010.md`.
-/
import Research.Model.TwoAssociation

namespace Research
namespace Tam

noncomputable section

/-! ## Zugriffe auf den Anfangszustand -/

@[simp] theorem mem_initial0 (p : Params) : (system p).memory (system p).initial 0 = 0 := by
  rfl

@[simp] theorem mem_initial1 (p : Params) : (system p).memory (system p).initial 1 = 0 := by
  rfl

@[simp] theorem resp_initial_a (p : Params) : (system p).respond (system p).initial .a = 0 := by
  rfl

@[simp] theorem resp_initial_b (p : Params) : (system p).respond (system p).initial .b = 0 := by
  rfl

/-- Der Abruf von `a` ist *exakt* der Inhalt des Kanals `0`. -/
theorem respA_eq_mem0 (p : Params) (st : State) :
    (system p).respond st .a = (system p).memory st 0 := by
  rw [respA, mem0]

/-- Der Abruf von `b` ist *exakt* der Inhalt des Kanals `1`. -/
theorem respB_eq_mem1 (p : Params) (st : State) :
    (system p).respond st .b = (system p).memory st 1 := by
  rw [respB, mem1]

/-! ## Zugriffe auf die Gewichte der erreichbaren Zustände

Die folgenden Sätze sind bewusst auf `.wA` / `.wB` formuliert (und nicht auf
`memory` / `respond`): so lassen sich die Aussagen über die gemeinsame
Lernhistorie direkt in den Beweisen verwenden, ohne die Projektionen
auseinanderzufalten. -/

/-- Das Gewicht des Kanals A im Anfangszustand. -/
theorem initial_wA (p : Params) : ((system p).initial).wA = 0 := rfl

/-- Das Gewicht des Kanals B im Anfangszustand. -/
theorem initial_wB (p : Params) : ((system p).initial).wB = 0 := rfl

/-- Das Gewicht des Kanals A nach der Reizfolge `[a]`. -/
theorem run_a_wA (p : Params) (hp : p.Valid) :
    ((system p).run [.a]).wA = p.gap := by
  rw [run_a p hp]

/-- Das Gewicht des Kanals B nach der Reizfolge `[a]` — die erste Erfahrung
lässt den zweiten Kanal unberührt. -/
theorem run_a_wB (p : Params) (hp : p.Valid) :
    ((system p).run [.a]).wB = 0 := by
  rw [run_a p hp]

/-! ## Die gemeinsame Lernhistorie -/

/-- **Die gemeinsame Lernhistorie.** Der Zustand nach `[a]` und danach `b`. -/
theorem run_ab (p : Params) (hp : p.Valid) :
    (system p).run ([.a] ++ [.b]) =
      (({ xA := p.peak, xB := 0, wA := p.gap, wB := 0 } : State).advance p .b) := by
  rw [System.run_append, System.runFrom_cons, System.runFrom_nil, run_a p hp]

/-- Die Spur des Kanals A ist beim zweiten Schritt auf `rho · peak`
abgefallen. -/
theorem run_ab_traceA (p : Params) (hp : p.Valid) :
    ((system p).run ([.a] ++ [.b])).xA = p.rho * p.peak := by
  rw [run_ab p hp]
  simp [State.advance, State.traceA]

/-- Die Spur des Kanals B ist beim zweiten Schritt auf `peak` gesetzt. -/
theorem run_ab_traceB (p : Params) (hp : p.Valid) :
    ((system p).run ([.a] ++ [.b])).xB = p.peak := by
  rw [run_ab p hp]
  simp [State.advance, State.traceB]

/-- Der postsynaptische Antrieb beim zweiten Schritt der gemeinsamen
Historie: `rho · peak · gap + d`. -/
theorem run_ab_drive (p : Params) (_hp : p.Valid) :
    ({ xA := p.peak, xB := 0, wA := p.gap, wB := 0 } : State).drive p .b
      = p.rho * p.peak * p.gap + p.d := by
  simp [State.drive, State.traceA, State.traceB]

/-! ## Der Erwerb der zweiten Assoziation *innerhalb* der gemeinsamen Historie -/

/-- **Die zweite Assoziation wird innerhalb der gemeinsamen Historie erworben.**

Das ist die Verschärfung gegenüber `run_b`: nicht `run [.b]` trägt den
Inhalt, sondern `run ([.a] ++ [.b])` — also der Zustand *nach* dem ersten
Erwerb.

Bemerkenswert: diese Aussage gilt **ohne** die Annahme
`rho · peak ≥ theta`. Der zweite Erwerb braucht die überlebende Spur der
*ersten* Erfahrung nicht, weil der Antrieb beim zweiten Schritt durch das
Gewicht des ersten Kanals nur *verstärkt* wird. -/
theorem run_ab_wB_ge {p : Params} (hp : p.Valid) :
    (system p).memory ((system p).run ([.a] ++ [.b])) 1 ≥ p.gap := by
  have hwm : 0 ≤ p.wMax := le_of_lt (Params.wMax_pos p hp)
  have hgap : 0 < p.gap := Params.gap_pos p hp
  have hprod : 0 ≤ p.rho * p.peak * p.gap :=
    mul_nonneg
      (mul_nonneg (le_of_lt (Params.rho_pos p hp)) (le_of_lt (Params.peak_pos p hp)))
      (le_of_lt hgap)
  have hdrive : 0 < p.rho * p.peak * p.gap + p.d := by
    linarith [Params.d_pos p hp]
  have hpt : 0 < p.peak - p.theta := by linarith [Params.theta_lt_peak p hp]
  have hdelta :
      0 < p.eta * (p.rho * p.peak * p.gap + p.d) * (p.peak - p.theta) :=
    mul_pos (mul_pos (Params.eta_pos p hp) hdrive) hpt
  have hge :
      p.eta * p.d * (p.peak - p.theta)
        ≤ p.eta * (p.rho * p.peak * p.gap + p.d) * (p.peak - p.theta) := by
    have hB : 0 ≤ p.eta * (p.rho * p.peak * p.gap) * (p.peak - p.theta) :=
      mul_nonneg (mul_nonneg (le_of_lt (Params.eta_pos p hp)) hprod) (le_of_lt hpt)
    calc p.eta * p.d * (p.peak - p.theta)
        ≤ p.eta * p.d * (p.peak - p.theta)
            + p.eta * (p.rho * p.peak * p.gap) * (p.peak - p.theta) :=
          le_add_of_nonneg_right hB
      _ = p.eta * (p.rho * p.peak * p.gap + p.d) * (p.peak - p.theta) := by ring
  rw [run_ab p hp]
  simp only [State.advance, State.traceA, State.traceB, State.drive, State.delta,
    mul_zero, add_zero, zero_add]
  rw [clamp_eq_min_of_pos hwm hdelta]
  have hmin : p.gap ≤ min p.wMax
      (p.eta * (p.rho * p.peak * p.gap + p.d) * (p.peak - p.theta)) := by
    have h := min_le_min (le_refl p.wMax) hge
    show min p.wMax (p.eta * p.d * (p.peak - p.theta))
      ≤ min p.wMax (p.eta * (p.rho * p.peak * p.gap + p.d) * (p.peak - p.theta))
    exact h
  exact hmin

/-! ## Der verschärfte Meilenstein -/

/-- **Der vollständige sequenzielle Meilenstein.**

Es existieren Parameter, für die ein lokal lernendes System

* zwei Assoziationen **nacheinander in derselben Lernhistorie** erwerbt,
* den ersten Inhalt dabei erhält (mit einer relativen Toleranz `ε`),
* und beide Inhalte **anschließend gemeinsam** abruft.

Der Unterschied zu `milestone_two_association` ist genau die gemeinsame
Historie und der gemeinsame Abruf.

Die Toleranz `ε` ist der relative Anteil, den der erste Inhalt mindestens
behält: `ε = 0` bedeutet „kein Verlust", `ε = 1/2` bedeutet „mindestens die
Hälfte". -/
theorem milestone_joint {p : Params} (hp : p.Valid)
    (htrace : p.rho * p.peak ≥ p.theta) {ε : ℝ} (hε : 0 ≤ ε ∧ ε ≤ 1) :
    JointAcquisition (system p) [.a] [.b] .a .b 0 1 p.gap ε := by
  have hgap : 0 < p.gap := Params.gap_pos p hp
  have hgap0 : 0 ≤ p.gap := le_of_lt hgap
  have hmemAwB : ((system p).run ([.a] ++ [.b])).wA ≥ p.gap := by
    have h := run_ab_wA_ge hp htrace
    rw [mem0] at h
    exact h
  have hmemBwB : ((system p).run ([.a] ++ [.b])).wB ≥ p.gap := by
    have h := run_ab_wB_ge hp
    rw [mem1] at h
    exact h
  have hmemA0 : 0 ≤ ((system p).run ([.a] ++ [.b])).wA :=
    le_trans (le_of_lt hgap) hmemAwB
  have hmemB0 : 0 ≤ ((system p).run ([.a] ++ [.b])).wB :=
    le_trans (le_of_lt hgap) hmemBwB
  have hmul : (1 - ε) * p.gap ≤ p.gap := by
    have h2 : (1 - ε) * p.gap ≤ 1 * p.gap :=
      mul_le_mul_of_nonneg_right (by linarith [hε.2]) (le_of_lt hgap)
    simpa only [one_mul] using h2
  unfold JointAcquisition
  refine ⟨hgap, hε.1, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem0, mem0, run_a_wA p hp, initial_wA p, sub_zero, abs_of_nonneg hgap0]
  · rw [mem1, mem1, run_a_wB p hp, initial_wB p]
  · rw [mem1, mem1, initial_wB p, sub_zero, abs_of_nonneg hmemB0]
    exact hmemBwB
  · rw [mem0, mem0, run_a_wA p hp]
    exact le_trans hmul hmemAwB
  · rw [respA, respA, initial_wA p, sub_zero, abs_of_nonneg hmemA0]
    exact hmemAwB
  · rw [respB, respB, initial_wB p, sub_zero, abs_of_nonneg hmemB0]
    exact hmemBwB
  · refine ⟨(system p).run [.a], System.reachable_run (system p) [.a], ?_⟩
    rw [respA, respB, run_a_wA p hp, run_a_wB p hp, sub_zero, abs_of_nonneg hgap0]

/-- **Die Superposition des gemeinsamen Abrufs.**

Der Abruf der *Kombination* der beiden Reize liefert die Summe der beiden
Einzelinhalte — die beiden Assoziationen stören sich beim Abruf nicht. -/
theorem milestone_joint_superposition {p : Params} (hp : p.Valid)
    (htrace : p.rho * p.peak ≥ p.theta) :
    (system p).respond ((system p).run ([.a] ++ [.b])) .both ≥ 2 * p.gap := by
  have hmemAwB : ((system p).run ([.a] ++ [.b])).wA ≥ p.gap := by
    have h := run_ab_wA_ge hp htrace
    rw [mem0] at h
    exact h
  have hmemBwB : ((system p).run ([.a] ++ [.b])).wB ≥ p.gap := by
    have h := run_ab_wB_ge hp
    rw [mem1] at h
    exact h
  rw [respBoth]
  linarith

/-- **Der Abruf ist kanalrein.**

Der Abruf des Inhalts von `a` ist *genau* der Inhalt des Kanals `0` — und
nicht etwa eine Summe, in der der Inhalt von `b` mitsteckt. -/
theorem milestone_joint_retrieval_separable (p : Params) :
    RetrievalSeparable (system p) ([.a] ++ [.b]) .a .b 0 1 := by
  exact ⟨respA_eq_mem0 p _, respB_eq_mem1 p _⟩

/-- **Der Meilenstein mit einem konkreten Parameterset — und mit einer
skalenrelativen Schwelle.**

Für `milestoneParams` gilt `rho · peak = theta` — die Spur überlebt die
Schwelle genau. Der erworbene Abstand beträgt `1/2`, also die **Hälfte der
Spuramplitude**: das ist keine beliebig kleine Verbesserung, sondern eine
feste Größe relativ zur Stärke des präsynaptischen Signals.

Der erste Inhalt behält dabei mindestens die Hälfte seiner Stärke
(`ε = 1/2`). -/
theorem milestone_joint_concrete :
    ∃ (gap ε : ℝ),
      ScaleRelative milestoneParams.peak gap ε ∧
      JointAcquisition (system milestoneParams) [.a] [.b] .a .b 0 1 gap ε := by
  have hp : milestoneParams.Valid := by
    norm_num [milestoneParams, Params.Valid]
  have htrace : milestoneParams.rho * milestoneParams.peak ≥ milestoneParams.theta := by
    norm_num [milestoneParams]
  refine ⟨milestoneParams.gap, 1 / 2, ?_, ?_⟩
  · norm_num [ScaleRelative, milestoneParams, Params.gap]
  · exact milestone_joint hp htrace (by norm_num)

end
end Tam
end Research
