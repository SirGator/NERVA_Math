import Mathlib

/-!
H259. Jede Ortsgruppe bleibt dieselbe, aber eine Verschiebung
muss nun zusätzlich zu den bisherigen Stellen die Umgebung prüfen.
Die Aussagen betreffen den optischen Abruf vor der Motorintegration.
-/
namespace Research.ContactContext

variable {T G D I : Type}
variable (ok : T → D → I → Prop) (erlaubt : G → D → Prop)

def lage (felder : G → Set I) (t : T) (g : G) : Set D :=
  {d | erlaubt g d ∧ ∀ i ∈ felder g, ok t d i}

def trifft (felder : G → Set I) (t : T) :=
  ∀ g, (lage ok erlaubt felder t g).Nonempty

variable (kern umfeld : G → Set I)

theorem mehr_stellen (t : T) (g : G) :
    lage ok erlaubt (fun h => kern h ∪ umfeld h) t g =
      lage ok erlaubt kern t g ∩ lage ok erlaubt umfeld t g := by
  ext d
  simp only [lage, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
  grind

/-- Nur bei derselben Gruppierung. Eine feinere Teilung kann neue Treffer zulassen. -/
theorem kein_neuer_treffer {t : T}
    (h : trifft ok erlaubt (fun g => kern g ∪ umfeld g) t) :
    trifft ok erlaubt kern t := by
  intro g
  obtain ⟨d,hd⟩ := h g
  rw [mehr_stellen] at hd
  exact ⟨d,hd.1⟩

theorem sperre (t : T) :
    ¬ trifft ok erlaubt (fun g => kern g ∪ umfeld g) t ↔
      ∃ g, ∀ d ∈ lage ok erlaubt kern t g, ∃ i ∈ umfeld g, ¬ ok t d i := by
  constructor
  · intro hn
    by_contra! h
    apply hn
    intro g
    obtain ⟨d,hd,hneu⟩ := h g
    refine ⟨d,?_⟩
    rw [mehr_stellen]
    exact ⟨hd,hd.1,hneu⟩
  · rintro ⟨g,hg⟩ ht
    obtain ⟨d,hd⟩ := ht g
    rw [mehr_stellen] at hd
    obtain ⟨i,hi,hne⟩ := hg d hd.1
    exact hne (hd.2.2 i hi)

/-- Die erste Störung kann für jeden Versatz an einer anderen Stelle liegen.
Eine einzige mögliche Lage genügt zum Erhalt der Gruppe. -/
theorem eindeutig {t : T}
    (erhalt : ∀ g, ∃ d ∈ lage ok erlaubt kern t g, ∀ i ∈ umfeld g, ok t d i) :
    (∀ u, trifft ok erlaubt (fun g => kern g ∪ umfeld g) u ↔ u = t) ↔
    (∀ u, u ≠ t → trifft ok erlaubt kern u →
      ∃ g, ∀ d ∈ lage ok erlaubt kern u g, ∃ i ∈ umfeld g, ¬ ok u d i) := by
  constructor
  · intro h u hu _
    exact (sperre _ _ _ _ _).mp fun hh => hu ((h u).mp hh)
  · intro h u
    constructor
    · intro hu
      by_contra ne
      exact (sperre _ _ _ _ _).mpr (h u ne (kein_neuer_treffer _ _ _ _ hu)) hu
    · rintro rfl g
      obtain ⟨d,hd,hn⟩ := erhalt g
      refine ⟨d,?_⟩
      rw [mehr_stellen]
      exact ⟨hd,hd.1,hn⟩

/-- Zwei gleiche Vorschlagszustände liefern bei gleicher deterministischer
Auslese dieselbe Wahl. Eine weitere feste Filterung dieses Zustands allein
kann zwei verschiedene Zielzeichen im Paar daher nicht beide liefern. -/
theorem gleiche_auslese {S A : Type} (lesen : S → A) {x y : S} {a b : A}
    (gleich : x = y) (verschieden : a ≠ b) :
    ¬ (lesen x = a ∧ lesen y = b) := by
  rintro ⟨ha,hb⟩
  exact verschieden (ha.symm.trans ((congrArg lesen gleich).trans hb))

end Research.ContactContext
