import Mathlib

/-!
H272 · Lokale Ergänzung beim Abruf einer festen Vorlage.

Die Aussage betrifft dieselbe optische Eingabe vor der Motorwahl. Ein
bestehender Treffer kann bestehen bleiben, während eine andere Vorlage
zusätzlich passt. Weder die Relaismenge noch die Motorwahl ist damit festgelegt.
-/
namespace Research.RetinalBridge

/-- Nur bestätigte Kontakte, die zu genau einer Variante im Feld gehören,
zählen im Nenner. Die Zahl aktiver Kontakte bezeichnet den Zähler. -/
def genug (aktiv gesamt : ℕ) : Prop :=
  0 < gesamt ∧ 3 * gesamt ≤ 4 * aktiv

theorem leer (aktiv : ℕ) : ¬ genug aktiv 0 := by
  simp [genug]

/-- Scharfe Grenze, wenn genau k der bisher aktiven Kontakte still werden,
keine anderen aktiv werden und die bestätigte Menge bestehen bleibt. -/
theorem ausfall {aktiv gesamt k : ℕ} (vorher : genug aktiv gesamt) (hk : k ≤ aktiv) :
    ¬ genug (aktiv - k) gesamt ↔ (4 * aktiv - 3 * gesamt) / 4 < k := by
  unfold genug at *
  omega

/-- Bei voller Ausgangsaktivität darf genau ein Viertel ausfallen,
abgerundet auf eine ganze Anzahl. -/
theorem volle_aktivitaet {gesamt k : ℕ} (h : 0 < gesamt) (hk : k ≤ gesamt) :
    genug (gesamt - k) gesamt ↔ k ≤ gesamt / 4 := by
  unfold genug
  omega

section Feld

variable {V : Type} (sichtbar stimme : V → Prop)

/-- Ein optisch besetztes Feld lässt nur seine optischen Varianten zu.
Die Ergänzung erfordert genau einen Kandidaten, der die Schwelle
mindestens erreicht. -/
def zulässig (v : V) : Prop :=
  sichtbar v ∨ ((∀ w, ¬ sichtbar w) ∧ stimme v ∧ ∀ w, stimme w → w = v)

theorem besetzt {w : V} (h : sichtbar w) (v : V) :
    zulässig sichtbar stimme v ↔ sichtbar v := by
  exact ⟨fun z => z.elim id (fun e => (e.1 w h).elim), Or.inl⟩

theorem eindeutig {u v : V} (leerfeld : ∀ w, ¬ sichtbar w)
    (hu : zulässig sichtbar stimme u) (hv : zulässig sichtbar stimme v) : u = v := by
  exact (hv.resolve_left (leerfeld v)).2.2 u (hu.resolve_left (leerfeld u)).2.1

theorem konkurrenz {u v : V} (leerfeld : ∀ w, ¬ sichtbar w)
    (hu : stimme u) (hv : stimme v) (verschieden : u ≠ v) (w : V) :
    ¬ zulässig sichtbar stimme w := by
  intro hw
  have einzig := (hw.resolve_left (leerfeld w)).2.2
  exact verschieden ((einzig u hu).trans (einzig v hv).symm)

/-- Bei gleichbleibenden Kontaktmengen und ausschließlich sinkenden
Aktivitäten wird kein neuer Konkurrent zugelassen. Für einen zuvor
eindeutigen Treffer entscheidet dann seine eigene Ausfallgrenze. -/
theorem ergaenzung {v : V} (leerfeld : ∀ w, ¬ sichtbar w)
    (aktiv gesamt verlust : V → ℕ) (hk : ∀ w, verlust w ≤ aktiv w)
    (alt : zulässig sichtbar (fun w => genug (aktiv w) (gesamt w)) v) :
    zulässig sichtbar (fun w => genug (aktiv w - verlust w) (gesamt w)) v ↔
      verlust v ≤ (4 * aktiv v - 3 * gesamt v) / 4 := by
  obtain ⟨_,hv,allein⟩ := alt.resolve_left (leerfeld v)
  have grenze := ausfall hv (hk v)
  constructor
  · intro h
    exact le_of_not_gt (fun falsch => grenze.mpr falsch (h.resolve_left (leerfeld v)).2.1)
  · intro h
    refine Or.inr ⟨leerfeld,Classical.byContradiction (fun nein => (not_lt_of_ge h) (grenze.mp nein)),?_⟩
    intro w hw
    exact allein w ⟨hw.1,hw.2.trans (Nat.mul_le_mul_left 4 (Nat.sub_le _ _))⟩

end Feld

section Vorlage

variable {I V : Type} (optisch stimme : I → V → Prop) (ziel : I → V)

/-- In H272 umfasst I vier Felder. Höchstens ein Feld darf von der
Zusatzbahn abhängen. Die Variante enthält keine erfundene Ortsangabe. -/
def passt : Prop :=
  (∀ i, zulässig (optisch i) (stimme i) (ziel i)) ∧
  (∀ i j, ¬ optisch i (ziel i) → ¬ optisch j (ziel j) → i = j)

theorem erhalt (exakt : ∀ i, optisch i (ziel i)) : passt optisch stimme ziel := by
  exact ⟨fun i => Or.inl (exakt i), fun i _ fehlt _ => (fehlt (exakt i)).elim⟩

theorem einziges_loch (h : passt optisch stimme ziel) {i : I} (fehlt : ¬ optisch i (ziel i)) :
    (∀ v, ¬ optisch i v) ∧ stimme i (ziel i) ∧ (∀ v, stimme i v → v = ziel i) ∧
    ∀ j, j ≠ i → optisch j (ziel j) := by
  obtain ⟨leerfeld,aktiv,allein⟩ := (h.1 i).resolve_left fehlt
  exact ⟨leerfeld,aktiv,allein,fun j anders =>
    Classical.byContradiction fun hj => anders (h.2 j i hj fehlt)⟩

end Vorlage

/-- Eine gleich große Störung an rekurrenten Ausgängen gibt ohne Modell
der Folgewelle keine Grenze für deren Ausfälle vor. Als Gegenbeispiel
hängen vier exklusive Eingänge von einem gemeinsamen Vorgänger ab.
Eine direkte Stilllegung eines Eingangs erhält die Schwelle, der Ausfall
dieses einen Vorgängers unterschreitet sie. Dies ist ein konstruiertes
Beispiel, keine Messung der tatsächlichen Verschaltung. -/
example : (let folge := fun aktiv : Bool => if aktiv then 4 else 0
           genug (folge true - 1) 4 ∧ ¬ genug (folge false) 4) := by
  norm_num [genug]

end Research.RetinalBridge
