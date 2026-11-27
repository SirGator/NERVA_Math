/-
# NERVA Research — Abhängigkeiten zwischen den funktionalen Sollzuständen

Welche Sollzustände setzen welche voraus? Dieses Modul macht die Abhängigkeiten
**beweisbar** statt nur beschreibbar.

Behauptete Abhängigkeiten:

| Abhängigkeit | Bedeutung |
|---|---|
| G5 → G2 | kontinuierliches Lernen setzt persistentes Gedächtnis voraus |
| G5 → G1 | kontinuierliches Lernen setzt unterscheidbare Repräsentationen voraus |
| G3 → G1 | Assoziation setzt unterscheidbare Repräsentationen voraus |
| G3 → G2 | Assoziation setzt gespeicherte Information voraus |
| G4 → G1 | Vorhersage setzt unterscheidbare Repräsentationen voraus |
| G6 → G1 | Generalisierung setzt unterscheidbare Repräsentationen voraus |
| G7 → G1 | Rekombination setzt unterscheidbare Repräsentationen voraus |

Zusätzlich wird der Abhängigkeitsgraph als Datenstruktur festgehalten und
**Azyklizität** bewiesen: die Rangzahl `goalRank` steigt entlang jeder Kante
streng an. Ein gerichteter Zyklus würde eine streng wachsende Kette ergeben, die
zu ihrem Ausgangspunkt zurückkehrt — ein Widerspruch.

Siehe `research/GOALS.md` (Abschnitt „Abhängigkeiten") und `research/STATUS.md`.
-/
import Research.Goals

namespace Research

variable {Obs : Type}

/-! ## G5 → G2 -/

/-- **Kontinuierliches Lernen setzt Gedächtnis voraus.** Wer eine zweite
Erfahrung erwerben und die erste behalten kann, hat damit ein persistentes
Gedächtnis. -/
theorem G5_implies_G2 {s : System Obs} {gap : ℝ} (h : G5 s gap) : G2 s gap := by
  obtain ⟨hgap, ⟨w⟩⟩ := h
  refine ⟨hgap, ?_⟩
  refine ⟨w.env₁ ++ w.env₂, w.k₁, w.mem₁₂, ?_⟩
  intro tail
  simpa [List.append_assoc] using w.persists tail

/-! ## G5 → G1 -/

/-- **Kontinuierliches Lernen setzt unterscheidbare Repräsentationen voraus.** -/
theorem G5_implies_G1 {s : System Obs} {gap : ℝ} (h : G5 s gap) : G1 s gap := by
  obtain ⟨hgap, ⟨w⟩⟩ := h
  exact ⟨hgap, ⟨w.a, w.b, w.ne, w.sep⟩⟩

/-! ## G3 → G1 -/

/-- **Assoziation setzt unterscheidbare Repräsentationen voraus.** Zwei
selektiv verknüpfte Inhalte müssen sich schon vor der Verknüpfung
unterscheiden lassen. -/
theorem G3_implies_G1 {s : System Obs} {gap : ℝ} (h : G3 s gap) : G1 s gap := by
  obtain ⟨hgap, ⟨w⟩⟩ := h
  exact ⟨hgap, ⟨w.a, w.b, w.stim_ne, w.sep⟩⟩

/-! ## G3 → G2 -/

/-- **Assoziation setzt gespeicherte Information voraus.** Wer zwei Inhalte
selektiv verknüpft, muss sie zuvor gespeichert haben.

Die Assoziation liefert die *Existenz* eines gespeicherten Inhalts. Die
*Persistenz* über beliebige Fortsetzungen ist eine zusätzliche Forderung, die
G3 in der vorliegenden Formulierung nicht enthält; sie wird hier deshalb
**nicht** behauptet (siehe `LR-0006`). -/
theorem G3_implies_G2_exists {s : System Obs} {gap : ℝ} (h : G3 s gap) :
    ∃ env : List Obs, ∃ k : Channel,
      |s.memory (s.run env) k - s.memory s.initial k| ≥ gap := by
  obtain ⟨_, ⟨w⟩⟩ := h
  exact ⟨w.env₁, w.k₁, w.mem₁⟩

/-! ## G4 → G1 -/

/-- **Vorhersage setzt unterscheidbare Repräsentationen voraus.** Verschiedene
Zukünfte erfordern verschiedene Vorhersagen und damit verschiedene innere
Repräsentationen. -/
theorem G4_implies_G1 {s : System Obs} {err gap : ℝ} (h : G4 s err gap) : G1 s gap := by
  obtain ⟨_, hgap, ⟨w⟩⟩ := h
  exact ⟨hgap, ⟨w.a, w.b, w.ne, w.sep⟩⟩

/-! ## G6 → G1 -/

/-- **Generalisierung setzt unterscheidbare Repräsentationen voraus.** -/
theorem G6_implies_G1 {s : System Obs} {gap : ℝ} (h : G6 s gap) : G1 s gap := by
  obtain ⟨hgap, ⟨w⟩⟩ := h
  exact ⟨hgap, ⟨w.a, w.b, w.ne, w.sep⟩⟩

/-! ## G7 → G1 -/

/-- **Rekombination setzt unterscheidbare Repräsentationen voraus.** -/
theorem G7_implies_G1 {s : System Obs} {err gap : ℝ} (h : G7 s err gap) : G1 s gap := by
  obtain ⟨_, hgap, ⟨w⟩⟩ := h
  exact ⟨hgap, ⟨w.a, w.b, w.ne, w.sep⟩⟩

/-! ## Transitivität der Abhängigkeiten -/

/-- Eine Abhängigkeit zwischen zwei Sollzuständen: für jedes System folgt aus
der einen Aussage die andere. -/
def GoalImplication (P Q : System Obs → Prop) : Prop := ∀ s, P s → Q s

/-- Abhängigkeiten sind transitiv. -/
theorem GoalImplication.trans {P Q R : System Obs → Prop}
    (hPQ : GoalImplication P Q) (hQR : GoalImplication Q R) : GoalImplication P R :=
  fun s h => hQR s (hPQ s h)

/-! ## Der Abhängigkeitsgraph -/

/-- Die Sollzustände als benannte Knoten. -/
def goalNames : List String := ["G0", "G1", "G2", "G3", "G4", "G5", "G6", "G7"]

/-- Die Kanten des Abhängigkeitsgraphen. Eine Kante `(a, b)` bedeutet:
„`b` setzt `a` voraus" — `a` wird also **nach** `b` eingeordnet. -/
def dependencyEdges : List (String × String) :=
  [("G1", "G2"), ("G2", "G3"), ("G1", "G3"),
   ("G1", "G4"), ("G2", "G5"), ("G1", "G5"),
   ("G1", "G6"), ("G1", "G7")]

/-- Die Rangzahl eines Sollzustands. Entlang jeder Abhängigkeitskante steigt
die Rangzahl streng an. -/
def goalRank : String → ℕ
  | "G1" => 0
  | "G2" => 1
  | "G3" => 2
  | "G4" => 3
  | "G5" => 4
  | "G6" => 5
  | "G7" => 6
  | "G0" => 7
  | _ => 8

/-- **Die Rangzahl steigt entlang jeder Abhängigkeitskante streng an.** Damit
ist der Abhängigkeitsgraph azyklisch: ein gerichteter Zyklus würde eine streng
wachsende Kette liefern, die zu ihrem Ausgangswert zurückkehrt. -/
theorem dependencyEdges_rank_pair : ∀ a b : String, (a, b) ∈ dependencyEdges →
    goalRank a < goalRank b := by
  intro a b he
  simp only [dependencyEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals decide

theorem dependencyEdges_rank_increases : ∀ e ∈ dependencyEdges,
    goalRank e.1 < goalRank e.2 := by
  intro e he
  rcases e with ⟨a, b⟩
  exact dependencyEdges_rank_pair a b he

/-- Der Abhängigkeitsgraph enthält keine Selbstschleife. -/
theorem dependencyEdges_irreflexive : ∀ a b : String, (a, b) ∈ dependencyEdges → a ≠ b := by
  intro a b he
  simp only [dependencyEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals decide

/-- **Kein gerichteter Zyklus der Länge 2.** Eine wechselseitige Abhängigkeit
zweier Sollzustände ist ausgeschlossen. -/
theorem dependencyEdges_no_two_cycle : ∀ a b : String, (a, b) ∈ dependencyEdges →
    (b, a) ∈ dependencyEdges → False := by
  intro a b hab hba
  have h1 := dependencyEdges_rank_pair a b hab
  have h2 := dependencyEdges_rank_pair b a hba
  omega

/-- **Die transitive Hülle der Abhängigkeiten.** `Depends a b` bedeutet:
„`b` setzt `a` voraus" — direkt oder über Zwischenschritte. -/
inductive Depends : String → String → Prop
  /-- Eine direkte Abhängigkeitskante. -/
  | direct {a b : String} : (a, b) ∈ dependencyEdges → Depends a b
  /-- Die Verkettung zweier Abhängigkeiten. -/
  | chain {a b c : String} : Depends a b → Depends b c → Depends a c

/-- **Die Rangzahl steigt entlang jeder Abhängigkeit streng an** — auch entlang
der transitiven Hülle. Der Beweis folgt der Struktur der Induktion. -/
theorem depends_rank_lt : ∀ {a b : String}, Depends a b → goalRank a < goalRank b := by
  intro a b h
  induction h with
  | direct h =>
    exact dependencyEdges_rank_pair _ _ h
  | chain _ _ ih₁ ih₂ =>
    exact lt_of_lt_of_le ih₁ (Nat.le_of_lt ih₂)

/-- **Azyklizität des Abhängigkeitsgraphen.** Der Abhängigkeitsgraph enthält
keinen gerichteten Zyklus — auch nicht einen, der Zwischenschritte benutzt.

Beweisidee: Wegen `depends_rank_lt` steigt die Rangzahl entlang jeder
Abhängigkeit streng an. Ein Zyklus `a → … → a` verlangte dagegen
`goalRank a < goalRank a` — unmöglich. -/
theorem dependency_acyclic : ∀ a : String, ¬ Depends a a := by
  intro a h
  have hlt := depends_rank_lt h
  omega

/-- **Der Abhängigkeitsgraph ist azyklisch.** Kein Sollzustand kann (mittelbar)
von sich selbst abhängen. -/
theorem dependencyEdges_acyclic : ∀ a : String, ¬ Depends a a :=
  dependency_acyclic

end Research
