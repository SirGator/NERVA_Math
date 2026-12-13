import Mathlib

/-!
H265. Eindeutigkeit bezieht sich auf den Ort, unabhängig
von der Anzahl der dort passenden Vorlagen. Eine Prüfung
der anderen Gruppen kann eine örtliche Mehrdeutigkeit ausblenden.
-/
namespace Research.UniqueMargins

variable {T D : Type} (lokal gesamt : T → D → Prop)

def eindeutig (f : T → D → Prop) (d : D) : Prop :=
  (∃ t, f t d) ∧ ∀ t e, f t e → e = d

theorem teilmenge (d : D) (h : eindeutig lokal d)
    (sub : ∀ t e, gesamt t e → lokal t e) (existiert : ∃ t e, gesamt t e) :
    eindeutig gesamt d := by
  obtain ⟨i,e,hi⟩ := existiert
  have fixiert (t : T) (x : D) (ht : gesamt t x) := h.2 t x (sub t x ht)
  exact ⟨⟨i,fixiert i e hi ▸ hi⟩,fixiert⟩

/-- Zwei Vorlagen an einem Ort sind zulässig. Zwei Orte
derselben Vorlage genügen zum Ausschluss dieser Beobachtung. -/
theorem mehrfach :
    eindeutig (fun (_ : Bool) (x : Bool) => x = true) true ∧
    ¬ ∃ d, eindeutig (fun (_ : Unit) (_ : Bool) => True) d := by
  refine ⟨⟨⟨true,rfl⟩,fun _ _ h => h⟩,?_⟩
  rintro ⟨d,_,h⟩
  exact Bool.false_ne_true ((h () false trivial).trans (h () true trivial).symm)

/-- Die Umkehrung der Teilmengenaussage scheitert, wenn eine
andere Gruppe eine der zwei Vorlagen bereits ausgeschlossen hat. -/
theorem keine_umkehrung :
    let a := fun t x : Bool => t = x
    let b := fun t x : Bool => t = x ∧ t = true
    (∀ t e, b t e → a t e) ∧ eindeutig b true ∧ ¬ ∃ d, eindeutig a d := by
  refine ⟨fun _ _ h => h.1,⟨⟨true,rfl,rfl⟩,fun _ _ h => h.1.symm.trans h.2⟩,?_⟩
  rintro ⟨d,_,h⟩
  exact Bool.false_ne_true ((h false false rfl).trans (h true true rfl).symm)

end Research.UniqueMargins
