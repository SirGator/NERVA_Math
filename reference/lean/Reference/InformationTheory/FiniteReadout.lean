import Mathlib

/-! # Kapazität einer endlichen Einzelzell-Ausgabe

Die Referenz prüft unterscheidbare Klassen anhand von Antwortsymbolen.
`none` bezeichnet eine Abfrage ohne genau einen aktiven Ausgang.
-/

namespace Reference.FiniteReadout

variable {Label Channel Old New Sensor Hidden Motor : Type*}

def Selective (answer : Label → Option Channel) : Prop :=
  (∀ c, ∃ channel, answer c = some channel) ∧ Function.Injective answer

theorem class_count_le_output_count [Fintype Label] [Fintype Channel]
    (answer : Label → Option Channel) (h : Selective answer) :
    Fintype.card Label ≤ Fintype.card Channel := by
  classical
  choose code hc using h.1
  apply Fintype.card_le_of_injective code
  intro a b hab
  apply h.2
  rw [hc a, hc b, hab]

theorem old_and_new_count_le_output_count [Fintype Old] [Fintype New] [Fintype Channel]
    (answer : Old ⊕ New → Option Channel) (h : Selective answer) :
    Fintype.card Old + Fintype.card New ≤ Fintype.card Channel := by
  simpa only [Fintype.card_sum] using class_count_le_output_count answer h

/-- Positive Verbindungen eines vollständigen Pfads für zwei Teilreize. -/
structure TwoCuePaths (Label Sensor Hidden Motor : Type*) where
  first : Label → Sensor
  second : Label → Sensor
  cell : Label → Hidden
  output : Label → Motor
  different : ∀ c, first c ≠ second c
  separateCells : Function.Injective cell

/-- Zwei Eingangsverbindungen pro Pfad und eine Ausgangsverbindung
pro Pfad sind erforderlich, wenn die Verarbeitungszellen getrennt sind. -/
theorem positive_edge_count_lower_bound [Fintype Label]
    (paths : TwoCuePaths Label Sensor Hidden Motor)
    (incoming : Finset (Sensor × Hidden)) (outgoing : Finset (Hidden × Motor))
    (hfirst : ∀ c, (paths.first c, paths.cell c) ∈ incoming)
    (hsecond : ∀ c, (paths.second c, paths.cell c) ∈ incoming)
    (hout : ∀ c, (paths.cell c, paths.output c) ∈ outgoing) :
    3 * Fintype.card Label ≤ incoming.card + outgoing.card := by
  classical
  let into : Label × Bool → incoming := fun (c, flag) =>
    ⟨(if flag then paths.first c else paths.second c, paths.cell c), by
      cases flag <;> simp [hfirst, hsecond]⟩
  have hinj : Function.Injective into := by
    intro a b h
    rcases a with ⟨a, flagA⟩
    rcases b with ⟨b, flagB⟩
    have hpair := congrArg Subtype.val h
    have hab : a = b := paths.separateCells (congrArg Prod.snd hpair)
    subst b
    have hflag : flagA = flagB := by
      have e := congrArg Prod.fst hpair
      cases flagA <;> cases flagB <;> simp [into] at e ⊢
      · exact (paths.different a e.symm).elim
      · exact (paths.different a e).elim
    simp [hflag]
  let out : Label → outgoing := fun c => ⟨(paths.cell c, paths.output c), hout c⟩
  have houtinj : Function.Injective out := by
    intro a b h
    exact paths.separateCells (congrArg (fun edge => edge.val.1) h)
  have hi := Fintype.card_le_of_injective into hinj
  have he := Fintype.card_le_of_injective out houtinj
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at hi
  rw [Fintype.card_coe] at he
  omega

end Reference.FiniteReadout
