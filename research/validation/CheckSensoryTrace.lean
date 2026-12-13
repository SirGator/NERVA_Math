import Mathlib

/-!
H225. Die lokale Spur einer ortsunabhängigen Musterkennung speichert
deren Aktivität vor der ersten Änderung mit eigener Tastenkopie.
Der Erwartungswert und die sichtbare Änderung des Bildes sind
gesonderte Beobachtungen. Eine Änderung irgendwo im Bild kann die
Anwesenheit einer bestimmten Kennung unverändert lassen.

Die Untersuchung endet mit der ersten Auslese beim Aufgabenwechsel.
Der Vergleich mit einer extern aufgenommenen anderen Ansicht
erfolgt ausschließlich in den Aussagen über die Rekonstruktion.
-/
namespace Research.SensoryTrace
open Finset

structure Spur where
  aktiv : Bool
  alt : Option Bool
  zaehler : ℕ

structure Eingang where
  aktiv : Bool
  kopie : Bool
  ruhe : Bool
  wechsel : Bool

def start (b : Bool) : Spur := ⟨b,none,0⟩

def ursprung (s : Spur) := s.alt.getD s.aktiv

def gueltig (s : Spur) :=
  s.zaehler ≤ 2 ∧ (s.alt = none → s.zaehler = 0) ∧
    ∀ b, s.alt = some b → b ≠ s.aktiv

def bestaetigung (s : Spur) (e : Eingang) : Prop :=
  s.alt ≠ none ∧ e.aktiv = s.aktiv ∧ e.kopie = false ∧ e.ruhe = true ∧ e.wechsel = false

instance (s : Spur) (e : Eingang) : Decidable (bestaetigung s e) := by
  unfold bestaetigung
  infer_instance

/-- Die Fortschreibung ist für die Vorgeschichte definiert. Bei
der späteren Auslese zählt die Spur vor der neuen Beobachtung. -/
def schritt (s : Spur) (e : Eingang) : Spur :=
  let alt := if e.aktiv = s.aktiv then s.alt
    else if e.kopie = true ∧ e.aktiv ≠ ursprung s then some (ursprung s) else none
  ⟨e.aktiv,alt,if bestaetigung s e then min 2 (s.zaehler+1)
    else if e.aktiv = s.aktiv ∧ s.zaehler = 2 then 2 else 0⟩

theorem erhaltung (s : Spur) (e : Eingang) (hs : gueltig s) : gueltig (schritt s e) := by
  by_cases h : e.aktiv = s.aktiv
  · simp only [gueltig,schritt,ite_eq_left h]
    refine ⟨by split_ifs <;> omega,?_,?_⟩
    · intro leer
      simp [bestaetigung,leer,hs.2.1 leer]
    · intro b hb
      rw [h]
      exact hs.2.2 b hb
  · by_cases neu : e.kopie = true ∧ e.aktiv ≠ ursprung s
    · simp [gueltig, schritt, h, neu, bestaetigung, Ne.symm neu.2]
    · simp [gueltig, schritt, h, neu, bestaetigung]

theorem invariant (a : Bool) (xs : List Eingang) : gueltig (xs.foldl schritt (start a)) := by
  suffices ∀ s, gueltig s → gueltig (xs.foldl schritt s) from this _ (by simp [gueltig,start])
  induction xs with
  | nil => exact fun _ h => h
  | cons e xs ih => exact fun s h => ih _ (erhaltung s e h)

/-- Nur eine Änderung dieser Kennung ohne Kopie ersetzt den Bezug
durch den neuen Wert. Das Löschen der Markierung bei Rückkehr zum
Ausgangswert erhält den Bezug. -/
theorem bezug (s : Spur) (e : Eingang) :
    ursprung (schritt s e) =
      if e.aktiv ≠ s.aktiv ∧ e.kopie = false then e.aktiv else ursprung s := by
  by_cases h : e.aktiv = s.aktiv
  · simp [ursprung, schritt, h]
  · have r : ursprung (schritt s e) =
        (if e.kopie = true ∧ e.aktiv ≠ ursprung s then some (ursprung s) else none).getD e.aktiv := by
      simp only [ursprung,schritt,ite_eq_right h]
    rw [r]
    cases e.kopie <;> simp [h]
    split <;> simp_all

theorem loeschen (s : Spur) (e : Eingang) (h : e.aktiv ≠ s.aktiv)
    (hx : e.kopie = false ∨ e.aktiv = ursprung s) : schritt s e = start e.aktiv := by
  have nein : ¬ (e.kopie = true ∧ e.aktiv ≠ ursprung s) := by
    rcases hx with hx | hx <;> simp [hx]
  simp [schritt,start,bestaetigung,h,nein]

theorem kopien (s : Spur) (xs : List Eingang) (h : ∀ e ∈ xs, e.kopie = true) :
    ursprung (xs.foldl schritt s) = ursprung s := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    rw [List.foldl_cons,ih _ (fun x hx => h _ (List.mem_cons_of_mem _ hx)),bezug]
    simp [h e (by simp)]

/-- Nach einer beliebig langen Folge eigener Kopien steht die
ursprüngliche Aktivität genau dann in der Markierung, wenn sich
der aktuelle Wert von ihr unterscheidet. -/
theorem markierung (a : Bool) (xs : List Eingang) (h : ∀ e ∈ xs, e.kopie = true) :
    let s := xs.foldl schritt (start a)
    s.alt = if s.aktiv = a then none else some a := by
  have bez := kopien (start a) xs h
  have inv := invariant a xs
  let s := xs.foldl schritt (start a)
  change s.alt.getD s.aktiv = a at bez
  change gueltig s at inv
  change s.alt = _
  cases he : s.alt with
  | none =>
    simp [he] at bez
    rw [ite_eq_left bez]
  | some b =>
    have anders := inv.2.2 b he
    simp [he] at bez
    subst b
    rw [ite_eq_right anders.symm]

theorem abbruch (s : Spur) (e : Eingang) (hs : s.zaehler < 2) (h : ¬ bestaetigung s e) :
    (schritt s e).zaehler = 0 := by simp [schritt,h,hs.ne]

theorem reif (s : Spur) (e : Eingang) (hs : s.zaehler = 2) (he : e.aktiv = s.aktiv) :
    (schritt s e).zaehler = 2 ∧ (schritt s e).alt = s.alt := by
  simp [schritt,he,hs]

theorem zwei (s : Spur) (a b : Eingang) (hs : s.zaehler = 0) :
    (schritt (schritt s a) b).zaehler = 2 ↔
      bestaetigung s a ∧ bestaetigung (schritt s a) b := by
  have zaehler (u : Spur) (e : Eingang) (hu : u.zaehler < 2) : (schritt u e).zaehler =
      if bestaetigung u e then min 2 (u.zaehler+1) else 0 := by simp [schritt,hu.ne]
  have erste := zaehler s a (by omega)
  have klein : (schritt s a).zaehler < 2 := by rw [erste]; split <;> omega
  rw [zaehler _ _ klein,erste,hs]
  by_cases ha : bestaetigung s a <;> by_cases hb : bestaetigung (schritt s a) b <;>
    simp [ha,hb]

structure Schalter where
  neueEntfernen : Bool
  fehlendeErgaenzen : Bool

/-- Die unerwartete Änderung betrifft das ganze Bild. Nur eine
unverändert gebliebene Kennung kann lokal korrigiert werden. -/
def bereit (s : Spur) (e : Eingang) :=
  e.kopie = false ∧ e.ruhe = true ∧ e.wechsel = true ∧
  e.aktiv = s.aktiv ∧ s.alt ≠ none ∧ s.zaehler = 2

def aktivieren (m : Schalter) (s : Spur) (e : Eingang) :=
  bereit s e ∧ (if e.aktiv then m.neueEntfernen else m.fehlendeErgaenzen) = true

instance (m : Schalter) (s : Spur) (e : Eingang) : Decidable (aktivieren m s e) := by
  unfold aktivieren bereit
  infer_instance

def lesen (m : Schalter) (s : Spur) (e : Eingang) :=
  if aktivieren m s e then ursprung s else e.aktiv

theorem umkehr (m : Schalter) (s : Spur) (e : Eingang) (hs : gueltig s) :
    lesen m s e ≠ e.aktiv ↔ aktivieren m s e := by
  by_cases h : aktivieren m s e
  · have eq := h.1.2.2.2.1
    have belegt := h.1.2.2.2.2.1
    cases hb : s.alt with
    | none => exact (belegt hb).elim
    | some b =>
      have anders := hs.2.2 b hb
      rw [lesen,ite_eq_left h,eq]
      simp [ursprung,hb,anders]
      exact h
  · simp [lesen,h]

theorem kein_wechsel (m : Schalter) (s : Spur) (e : Eingang)
    (h : e.wechsel = false ∨ e.ruhe = false ∨ e.kopie = true ∨ e.aktiv ≠ s.aktiv) :
    lesen m s e = e.aktiv := by
  have nein : ¬ aktivieren m s e := by
    unfold aktivieren bereit
    rcases h with h | h | h | h <;> simp [h]
  simp [lesen,nein]

/-- Die beiden Schalter kontrollieren verschiedene Richtungen.
Ein aktives Muster kann nur entfernt, ein inaktives nur ergänzt werden. -/
theorem richtungen (m : Schalter) (s : Spur) (e : Eingang) (hs : gueltig s) :
    ((e.aktiv = true ∧ lesen m s e = false) ↔
      bereit s e ∧ e.aktiv = true ∧ m.neueEntfernen = true) ∧
    ((e.aktiv = false ∧ lesen m s e = true) ↔
      bereit s e ∧ e.aktiv = false ∧ m.fehlendeErgaenzen = true) := by
  have h := umkehr m s e hs
  unfold aktivieren at h
  cases a : e.aktiv <;> cases b : lesen m s e <;> simp [a,b] at h ⊢ <;> tauto

section Vergleich

variable {I : Type} [Fintype I] [DecidableEq I]

def menge (b : I → Bool) := univ.filter fun i => b i = true

variable (m : Schalter) (s : I → Spur) (e : I → Eingang)

def geaendert := univ.filter fun i => aktivieren m (s i) (e i)
def aktuell := menge fun i => (e i).aktiv
def ausgabe := menge fun i => lesen m (s i) (e i)

open scoped symmDiff

omit [DecidableEq I] in
theorem lokal (hs : ∀ i, gueltig (s i)) (ziel : I → Bool) :
    ausgabe m s e = menge ziel ↔
      ∀ i, aktivieren m (s i) (e i) ↔ ziel i ≠ (e i).aktiv := by
  rw [Finset.ext_iff]
  apply forall_congr'
  intro i
  simp only [ausgabe, menge, mem_filter, mem_univ, true_and, ← umkehr _ _ _ (hs i)]
  cases lesen m (s i) (e i) <;> cases ziel i <;> cases (e i).aktiv <;> decide

/-- Exakt die Kennungen im Unterschied zwischen aktuellem Bild und
Vergleichsbild müssen umschalten. Auch eine überflüssige Korrektur
einer gemeinsamen Kennung verhindert die exakte Rekonstruktion. -/
theorem genau (hs : ∀ i, gueltig (s i)) (ziel : I → Bool) :
    ausgabe m s e = menge ziel ↔ geaendert m s e = aktuell e ∆ menge ziel := by
  rw [lokal m s e hs, Finset.ext_iff]
  apply forall_congr'
  intro i
  simp only [geaendert, aktuell, menge, Finset.symmDiff_def, mem_filter, mem_univ,
             mem_union, mem_sdiff, true_and]
  cases ziel i <;> cases (e i).aktiv <;> simp

end Vergleich

section Grenzen

def beide : Schalter := ⟨true,true⟩

/-- Der Musterwert wechselt mit einer Eigenkopie. Zweimal folgt
sensorische Ruhe ohne Kopie bei erfüllter Ruhevorhersage. -/
def beispiel (alt : Bool) : Spur :=
  let a := schritt (start alt) ⟨!alt,true,false,true⟩
  let b := schritt a ⟨!alt,false,true,false⟩
  schritt b ⟨!alt,false,true,false⟩

def ueberraschung (b : Bool) : Eingang := ⟨b,false,true,true⟩

theorem beide_richtungen :
    ∀ a : Bool, (beispiel a).zaehler = 2 ∧
      lesen beide (beispiel a) (ueberraschung (!a)) = a ∧
      lesen ⟨false,false⟩ (beispiel a) (ueberraschung (!a)) = !a := by
  decide

/-- Beide Orte können dieselbe Kennung liefern. Der erste Ort
trägt die bisherige Ausgabe, der zweite den neuen Aufgabentext.
Die Gegenansicht ohne die alte Ausgabe löscht nur den ersten Ort. -/
def vorhanden (ausgabe text : Bool) := ausgabe || text

/-- Beim Wechsel kommt das Muster auch im neuen Text vor. Das
gepoolte Bit bleibt eins. Seine Korrektur auf null verliert die
Kennung, obwohl sie in der Gegenansicht weiterhin vorkommt. -/
theorem doppelter_ort :
    vorhanden true false = vorhanden true true ∧
    vorhanden false true = true ∧
    lesen beide (beispiel false) (ueberraschung (vorhanden true true)) = false := by
  decide

theorem pooling_grenze :
    ¬ ∃ regel : Spur → Eingang → Bool, ∀ text,
      regel (beispiel false) (ueberraschung (vorhanden true text)) =
        vorhanden false text := by
  rintro ⟨regel,h⟩
  have unmoeglich : false = true := (h false).symm.trans (h true)
  contradiction

/-- Zwei mögliche Ursachen für identische Messungen. In der ersten
Welt erzeugt die eigene Taste das neue Muster. In der zweiten würde
es zeitgleich auch ohne die Taste entstehen. Die Kopie und alle
späteren Beobachtungen stimmen überein. -/
def ursachenfolge (wirkung : Bool → Bool) : List Eingang :=
  let b := wirkung true
  [⟨b,true,false,true⟩,⟨b,false,true,false⟩,⟨b,false,true,false⟩,ueberraschung b]

theorem kopie_ist_kein_beweis :
    ¬ ∃ regel : List Eingang → Bool, ∀ wirkung : Bool → Bool,
        wirkung true = true → regel (ursachenfolge wirkung) = wirkung false := by
  rintro ⟨regel,h⟩
  have eigen := h id rfl
  have aussen := h (fun _ => true) rfl
  have unmoeglich : false = true := eigen.symm.trans aussen
  contradiction

end Grenzen
end Research.SensoryTrace
