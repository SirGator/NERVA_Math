import Mathlib

/-!
H222. Ein fester Startzustand einschließlich der letzten Eigenkopie.
Das erste Bit wechselt das Zielwort, das zweite die bisherige
Terminalausgabe gegen die leere Ansicht. Jeder Wert beschreibt
genau eine ausgelesene Wahl. Die Freigabe im folgenden Modell
bedeutet allein, dass eine Taste gewählt wird. Die gemessene
Hemmung lässt sich daraus nicht ablesen.
-/
namespace Research.ReleaseFactors

abbrev Tabelle (K : Type) := Bool → Bool → Option K

variable {K : Type} (f : Tabelle K)

theorem nur_wort :
    (∃ w : Bool → Option K, ∀ t v, f t v = w t) ↔
      f false false = f false true ∧ f true false = f true true := by
  constructor
  · rintro ⟨w,h⟩
    simp [h]
  · rintro ⟨a,b⟩
    refine ⟨fun t => f t false,?_⟩
    intro t v
    cases t <;> cases v <;> simp [a,b]

theorem nur_ansicht :
    (∃ g : Bool → Option K, ∀ t v, f t v = g v) ↔
      f false false = f true false ∧ f false true = f true true := by
  constructor
  · rintro ⟨g,h⟩
    simp [h]
  · rintro ⟨a,b⟩
    refine ⟨fun v => f false v,?_⟩
    intro t v
    cases t <;> cases v <;> simp [a,b]

def passt (g : Bool → Bool) (w : Bool → K) :=
  ∀ t v, f t v = if g v then some (w t) else none

/-- Die Ansicht allein bestimmt das Auftreten einer Taste genau
dann, wenn beide Texte je Ansicht denselben Pausenstatus haben.
Für die getrennte Auswahl muss außerdem bei gleichem Text jede
auftretende Taste dieselbe sein. -/
theorem zerlegung [Nonempty K] :
    (∃ g w, passt f g w) ↔
      (∀ v, (f false v).isSome = (f true v).isSome) ∧
      (∀ t a b, f t false = some a → f t true = some b → a = b) := by
  constructor
  · rintro ⟨g,w,h⟩
    constructor
    · intro v
      rw [h,h]
      cases g v <;> rfl
    · intro t a b ha hb
      rw [h] at ha hb
      split at ha <;> split at hb <;> simp_all
  · rintro ⟨status,eindeutig⟩
    let g := fun v => (f false v).isSome
    let k : K := Classical.choice inferInstance
    let w := fun t => (f t false).getD ((f t true).getD k)
    refine ⟨g,w,?_⟩
    intro t v
    have eq : g v = (f t v).isSome := by cases t; exact rfl; exact status v
    rw [eq]
    cases e : f t v with
    | none => rfl
    | some a =>
      change some a = some (w t)
      cases v
      · simp [w,e]
      · cases b : f t false with
        | none => simp [w,b,e]
        | some z => simp [w,b,eindeutig t z a b e]

/-- Ein bestimmtes Vierermuster erfordert beide Faktoren. Nur
innerhalb des getrennten Modells legt es auch beide Funktionen fest. -/
theorem vier (a b : K) (verschieden : a ≠ b)
    (h₀ : f false false = none) (h₁ : f true false = none)
    (h₂ : f false true = some a) (h₃ : f true true = some b) :
    (¬ ∃ w : Bool → Option K, ∀ t v, f t v = w t) ∧
    (¬ ∃ g : Bool → Option K, ∀ t v, f t v = g v) ∧
    ∀ g w, passt f g w ↔ g = id ∧ w = (fun t => if t then b else a) := by
  rw [nur_wort, nur_ansicht]
  refine ⟨by simp [h₀,h₂],by simp [h₂,h₃,verschieden],?_⟩
  intro g w
  constructor
  · intro h
    have a₀ := h false false
    have a₁ := h false true
    have b₁ := h true true
    cases p : g false <;> cases q : g true <;>
      simp [p,q,h₀,h₂,h₃] at a₀ a₁ b₁
    constructor
    · funext v
      cases v <;> assumption
    · funext t
      cases t
      · exact a₁.symm
      · exact b₁.symm
  · rintro ⟨rfl,rfl⟩ t v
    cases t <;> cases v <;> simp [h₀,h₁,h₂,h₃]

/-- Zwei hypothetische Auswahlen stimmen nach der Freigabe in
allen vier Fällen überein. Hinter der gesperrten Ausgabe darf
die zweite Auswahl trotzdem zusätzlich von der Ansicht abhängen. -/
def ausgabe (wahl : Bool → Bool → Bool) : Tabelle Bool :=
  fun t v => if v then some (wahl t v) else none

theorem verborgen :
    ∃ p q : Bool → Bool → Bool, ausgabe p = ausgabe q ∧
      (∀ t, p t false = p t true) ∧ (∀ t, q t false ≠ q t true) := by
  refine ⟨fun t _ => t,fun t v => if v then t else !t,?_,?_,?_⟩
  · funext t v
    cases v <;> rfl
  · exact fun _ => rfl
  · intro t
    cases t <;> decide

/-- Die erste Dimension bezeichnet hier die bekannte oder eine
neue Formulierung. Selbst bei unveränderter Freigabe und getrennter
Auswahl auf beiden Textpaaren kann die neue Zuordnung umkehren. -/
theorem transfer :
    ∃ p q : Bool → Tabelle Bool,
      p false = q false ∧ passt (p false) id id ∧
      passt (p true) id id ∧ passt (q true) id Bool.not ∧
      ∀ t, p true t true ≠ q true t true := by
  refine ⟨fun _ => ausgabe (fun t _ => t),
    fun neu => ausgabe (fun t _ => if neu then !t else t),
    rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro t
  cases t <;> decide

end Research.ReleaseFactors
