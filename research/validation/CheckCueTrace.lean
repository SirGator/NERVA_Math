import Mathlib

/-!
H141 und H142. Beobachtbarkeit der 26 Buchstaben je Auftrag.
Die leere Kontrolle gehört nicht zum Alphabet. Ein Beobachter sieht
ausschließlich den untersuchten Kanal. Eine korrekte Zuordnung durch
Dritte ist keine motorische Antwort des Netzes.
-/
namespace Research.CueTrace
noncomputable section
open Finset Equiv
open scoped Classical

abbrev Zeichen := Fin 26
abbrev Wahl := Option Zeichen

variable {X Y : Type}

def klassen (spur : Zeichen → X) := (univ.image spur).card

def treffer (spur : Zeichen → X) (lesen : X → Wahl) :=
  (univ.filter fun i => lesen (spur i) = some i).card

/-- Zwei gleiche Beobachtungen können nicht beide verschiedene Buchstaben
korrekt identifizieren. Die Grenze schließt Enthaltungen ein. -/
theorem obergrenze (spur : Zeichen → X) (lesen : X → Wahl) :
    treffer spur lesen ≤ klassen spur := by
  let gut := univ.filter fun i => lesen (spur i) = some i
  have inj : Set.InjOn spur (↑gut) := by
    intro i hi j hj eq
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    exact Option.some.inj (a.symm.trans ((congrArg lesen eq).trans b))
  change gut.card ≤ (univ.image spur).card
  rw [← card_image_iff.mpr inj]
  exact card_le_card (image_mono spur (filter_subset _ _))

/-- Mit Kenntnis aller Paare kann ein externer Beobachter genau einen
Vertreter je Klasse nennen. Das ist eine Grenze auf demselben Datensatz.
Sie sagt nichts über die Wahl auf einem neuen Datensatz aus. -/
theorem scharf (spur : Zeichen → X) :
    ∃ lesen, treffer spur lesen = klassen spur := by
  let lesen := fun x => some (Function.invFun spur x)
  refine ⟨lesen, le_antisymm (obergrenze spur lesen) ?_⟩
  let gut := univ.filter fun i => lesen (spur i) = some i
  change (univ.image spur).card ≤ gut.card
  apply le_trans _ (card_image_le (s := gut) (f := spur))
  apply card_le_card
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  have h : spur (Function.invFun spur (spur i)) = spur i :=
    Function.invFun_eq ⟨i, rfl⟩
  exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, by simp [lesen, h]⟩, h⟩

theorem verdichtung (vor : Zeichen → X) (nach : Zeichen → Y)
    (bedingt : ∀ i j, vor i = vor j → nach i = nach j) :
    klassen nach ≤ klassen vor := by
  let f := fun x => nach (Function.invFun vor x)
  have gleich : nach = f ∘ vor := by
    funext i
    exact (bedingt _ i (Function.invFun_eq ⟨i, rfl⟩)).symm
  rw [gleich, klassen, klassen, ← Finset.image_image]
  exact card_image_le

section Dynamik
variable {S U : Type}
variable (schritt : ℕ → S → U → S) (lesen : ℕ → S → U → X)
    (zustand : ℕ → Zeichen → S) (eingabe : ℕ → Zeichen → U)
    (regel : ∀ t i, zustand (t+1) i = schritt t (zustand t i) (eingabe t i))
include regel

/-- Der vollständige Zustand enthält auch Rezeptoren, Uhren, Zufallszustand
und ausstehende Kopien. Die Eingaben umfassen jede spätere Zusatzinformation. -/
theorem ab_jetzt (t : ℕ) (i j : Zeichen) (start : zustand t i = zustand t j)
    (gleich : ∀ n, eingabe (t+n) i = eingabe (t+n) j) (n : ℕ) :
    zustand (t+n) i = zustand (t+n) j ∧
    lesen (t+n) (zustand (t+n) i) (eingabe (t+n) i) =
      lesen (t+n) (zustand (t+n) j) (eingabe (t+n) j) := by
  have h : zustand (t+n) i = zustand (t+n) j := by
    induction n with
    | zero => exact start
    | succ k ih =>
      rw [← Nat.add_assoc, regel, regel, ih, gleich]
  exact ⟨h, by rw [h, gleich]⟩

/-- Sogar die gesamte künftige Beobachtungsfolge bleibt durch die Zahl
der verschiedenen vollständigen Zustände am Schnittzeitpunkt begrenzt. -/
theorem zukunft (t : ℕ) (gleich : ∀ i j, zustand t i = zustand t j →
    ∀ n, eingabe (t+n) i = eingabe (t+n) j)
    (auswerten : (ℕ → X) → Wahl) :
    treffer (fun i n => lesen (t+n) (zustand (t+n) i) (eingabe (t+n) i)) auswerten ≤
      klassen (zustand t) := by
  apply le_trans (obergrenze _ auswerten)
  apply verdichtung
  intro i j h
  funext n
  exact (ab_jetzt schritt lesen zustand eingabe regel t i j h (gleich i j h) n).2

end Dynamik

/-- Ein stummer beobachteter Kanal kann zu allen 26 verschiedenen
Folgewerten führen. Hier bleibt der vollständige Zustand erhalten. -/
theorem verdeckt :
    let lesen := fun (t : ℕ) (s : Zeichen) => if t = 0 then (0 : Zeichen) else s
    klassen (lesen 0) = 1 ∧ klassen (lesen 1) = 26 := by
  simp [klassen, Zeichen, image_const univ_nonempty]

/-! Ausschließlich die Abstände bestimmen die Wahl. Die Matrix D enthält
die Abstände von den 26 linken zu den 26 rechten Spuren. Die Gegenrichtung
verwendet dieselbe Matrix transponiert, wie bei L1 und Hamming. -/

def minimum (d : Zeichen → ℕ) (j : Zeichen) := ∀ k, k ≠ j → d j < d k

def naechster (d : Zeichen → ℕ) : Wahl :=
  if h : ∃ j, minimum d j then some h.choose else none

theorem genau (d : Zeichen → ℕ) (j : Zeichen) :
    naechster d = some j ↔ minimum d j := by
  unfold naechster
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · intro eq
      rw [← eq]
      exact h.choose_spec
    · intro gut
      by_contra ungleich
      exact lt_asymm (gut _ ungleich) (h.choose_spec _ (Ne.symm ungleich))
  · rename_i h
    simp [show ¬ minimum d j from fun hj => h ⟨j,hj⟩]

theorem gleichstand (d : Zeichen → ℕ) (i j : Zeichen) (anders : i ≠ j)
    (gleich : d i = d j) (klein : ∀ k, d i ≤ d k) : naechster d = none := by
  cases h : naechster d with
  | none => rfl
  | some k =>
    have gut := (genau d k).mp h
    by_cases hi : i = k
    · subst k
      exact absurd (gut j anders.symm) (by omega)
    · exact absurd (gut i hi) (not_lt.mpr (klein k))

/-- Vertauschen der Speicherpositionen kann bei Gleichstand keinen
Sieger erzeugen und verschiebt eindeutige Wahlen entsprechend mit. -/
theorem umordnung (d : Zeichen → ℕ) (e : Perm Zeichen) (j : Zeichen) :
    naechster (d ∘ e) = some j ↔ naechster d = some (e j) := by
  rw [genau, genau]
  constructor
  · intro h k hk
    obtain ⟨l,rfl⟩ := e.surjective k
    exact h l (fun eq => hk (congrArg e eq))
  · intro h k hk
    exact h _ (e.injective.ne hk)

abbrev Vergleich := Zeichen → Zeichen → ℕ
abbrev Vorschlag := Zeichen → Wahl

def hin (D : Vergleich) : Vorschlag := fun i => naechster (D i)
def zurueck (D : Vergleich) : Vorschlag := fun j => naechster fun i => D i j
def punkt (a : Wahl) (b : Zeichen) : ℕ := if a = some b then 1 else 0
def aktiv (a : Wahl) : ℕ := if a = none then 0 else 1
def richtig (p : Vorschlag) (e : Perm Zeichen) := ∑ i, punkt (p i) (e i)
def gewaehlt (p : Vorschlag) := ∑ i, aktiv (p i)

/-- Auch die externe Distanzsuche kann auf der Anfrageseite höchstens
so viele Treffer liefern, wie verschiedene Spuren zu sehen sind. -/
theorem distanzgrenze (a b : Zeichen → X) (d : X → X → ℕ) :
    richtig (hin fun i j => d (a i) (b j)) (Equiv.refl Zeichen) ≤ klassen a := by
  let f := fun x => naechster fun j => d x (b j)
  unfold richtig punkt
  rw [Finset.sum_boole]
  exact obergrenze a f

private theorem einmal (w : Wahl) (i : Zeichen) :
    (∑ e : Perm Zeichen, punkt w (e i)) * 26 =
      Fintype.card (Perm Zeichen) * aktiv w := by
  have gleich (j : Zeichen) :
      (∑ e : Perm Zeichen, punkt w (e i)) = ∑ e : Perm Zeichen, punkt w (e j) := by
    have eq := Equiv.sum_comp (Equiv.mulRight (swap i j)) (fun e => punkt w (e i))
    change (∑ e : Perm Zeichen, punkt w (e (swap i j i))) = _ at eq
    rw [swap_apply_left] at eq
    exact eq.symm
  have summe (e : Perm Zeichen) : (∑ j, punkt w (e j)) = aktiv w := by
    rw [Equiv.sum_comp e (punkt w)]
    cases w <;> simp [aktiv, punkt]
  calc
    _ = ∑ _j : Zeichen, ∑ e : Perm Zeichen, punkt w (e i) := by simp [Zeichen, mul_comm]
    _ = ∑ j : Zeichen, ∑ e : Perm Zeichen, punkt w (e j) :=
      sum_congr rfl fun j _ => gleich j
    _ = ∑ e : Perm Zeichen, ∑ j : Zeichen, punkt w (e j) := Finset.sum_comm
    _ = _ := by simp [summe]

theorem erwartung (p : Vorschlag) :
    (∑ e : Perm Zeichen, richtig p e) * 26 =
      Fintype.card (Perm Zeichen) * gewaehlt p := by
  unfold richtig gewaehlt
  rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun i _ => einmal (p i) i

/-- Exakter Mittelwert bei einer gemeinsamen gleichverteilten Bijektion.
Je Richtung erwartet man die Zahl eindeutiger Wahlen geteilt durch 26.
Das gilt auch bei abhängigen Entscheidungen in beiden Richtungen. -/
theorem beide (D : Vergleich) :
    (∑ e : Perm Zeichen, (richtig (hin D) e + richtig (zurueck D) e⁻¹)) * 26 =
    Fintype.card (Perm Zeichen) * (gewaehlt (hin D) + gewaehlt (zurueck D)) := by
  rw [Finset.sum_add_distrib, add_mul, erwartung, mul_add]
  have h := Equiv.sum_comp (Equiv.inv (Perm Zeichen)) (richtig (zurueck D))
  change (∑ e : Perm Zeichen, richtig (zurueck D) e⁻¹) = _ at h
  rw [h, erwartung]

end
end Research.CueTrace
