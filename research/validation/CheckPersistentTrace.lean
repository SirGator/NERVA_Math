import Mathlib

/-!
H227. Die ortsgebundene Spur wirkt nach der Freigabe über weitere
Fenster. Jedes Feld vergleicht seine Rohwerte. Der gelesene Wert
ersetzt diese Vergleichsgrundlage nie. Die Vorhersage erhält
anschließend jede gelesene Kennung einmal.

Die Aussagen betreffen die lokale Dynamik und die eingefrorenen
Vorhersagezellen. Sie entscheiden weder über die Ursache eines
Bildwechsels noch über eine Motorwahl.
-/
namespace Research.PersistentTrace
open Finset

structure Spur where
  roh : ℕ
  basis : ℕ
  zahl : ℕ
  an : Bool

structure Signal where
  kopie : Bool
  ruhe : Bool
  optik : Bool

def start (a : ℕ) : Spur := ⟨a,a,0,false⟩
def lesen (s : Spur) := if s.an then s.basis else s.roh
def wechsel (u : Signal) := u.ruhe && !u.kopie && u.optik
def stabil (u : Signal) := u.ruhe && !u.kopie && !u.optik

/-- Ohne Markierung steht in der Basis der aktuelle Rohwert.
Bei einer erneuten Änderung mit Kopie behält die Zelle den ersten
Ursprung bis zur Rückkehr. Der Zähler beginnt dann von vorn. -/
def schritt (s : Spur) (u : Signal) (b : ℕ) : Spur :=
  if b ≠ s.roh then
    if u.kopie then ⟨b,s.basis,0,false⟩ else start b
  else if s.basis = s.roh then start b
  else if s.zahl = 2 then {s with an := s.an || wechsel u}
  else {s with zahl := if stabil u then s.zahl + 1 else 0}

def gueltig (s : Spur) :=
  s.zahl ≤ 2 ∧ (s.basis = s.roh → s.zahl = 0) ∧ (s.an = true → s.zahl = 2)

theorem erhaltung (s : Spur) (u : Signal) (b : ℕ) (h : gueltig s) :
    gueltig (schritt s u b) := by
  unfold gueltig at *
  unfold schritt
  split_ifs <;> simp [start] <;> grind

theorem aenderung (s : Spur) (u : Signal) (b : ℕ) (h : b ≠ s.roh) :
    (schritt s u b).an = false ∧ (schritt s u b).zahl = 0 ∧
    lesen (schritt s u b) = b ∧
    (schritt s u b).basis = (if u.kopie then s.basis else b) := by
  cases hc : u.kopie <;> simp [schritt,h,hc,start,lesen]

/-- Ein unverändertes aktives Feld hat keine zeitliche Ablaufgrenze.
Eine Folgetaste an anderer Stelle schließt die Freigabe nicht. -/
theorem bleibt (s : Spur) (u : Signal) (h : gueltig s) (ha : s.an = true) :
    schritt s u s.roh = s := by
  have reif := h.2.2 ha
  have anders : s.basis ≠ s.roh := fun he => by have := h.2.1 he; omega
  simp [schritt,anders,reif,ha]
  rw [← ha,← reif]

theorem dauer (s : Spur) (us : List Signal) (h : gueltig s) (ha : s.an = true) :
    us.foldl (fun r u => schritt r u s.roh) s = s := by
  induction us with
  | nil => rfl
  | cons u us ih => rw [List.foldl_cons,bleibt _ _ h ha,ih]

/-- Ein bisher inaktives Feld benötigt vor dem Wechsel bereits
zwei Bestätigungen. Eine Kopie kann die Spur nicht freigeben. -/
theorem freigabe (s : Spur) (u : Signal) (b : ℕ) (ha : s.an = false) :
    (schritt s u b).an = true ↔
      b = s.roh ∧ s.basis ≠ s.roh ∧ s.zahl = 2 ∧ wechsel u = true := by
  by_cases hb : b = s.roh
  · simp [schritt,hb,ha,start]
    split_ifs <;> simp_all
  · simp [(aenderung s u b hb).1,hb]

theorem bestaetigung (s : Spur) (u v : Signal) (h : s.basis ≠ s.roh) (h0 : s.zahl = 0) :
    (schritt (schritt s u s.roh) v s.roh).zahl = 2 ↔
      stabil u = true ∧ stabil v = true := by
  cases hu : stabil u <;> cases hv : stabil v <;> simp [schritt,h,h0,hu,hv]

/-- Der entscheidende Spezialfall nach einer selbst ausgeführten
Taste. Genau die geänderten Felder liefern ihre neuen Rohwerte.
Alle übrigen Felder lesen weiter wie vor der Taste. -/
theorem folgetaste (s : Spur) (u : Signal) (b : ℕ) (hk : u.kopie = true) :
    lesen (schritt s u b) = if b ≠ s.roh then b else lesen s := by
  by_cases hb : b = s.roh
  · subst b
    by_cases ha : s.basis = s.roh
    · simp [schritt,ha,start,lesen]
    · simp [schritt,ha,wechsel,hk,lesen]
      split <;> rfl
  · rw [(aenderung s u b hb).2.2.1,ite_eq_left hb]

section Orte

variable {F : Type} [Fintype F] [DecidableEq F]

def wirkung (s : F → Spur) (b : F → ℕ) := univ.filter fun i => b i ≠ (s i).roh

/-- p gibt die zuvor gelesenen Feldwerte an. D enthält die von
der Taste geänderten Orte, W ihre neuen Codes ohne Mehrfachzählung. -/
def nach (p : F → ℕ) (D : Finset F) (W : Finset ℕ) := (univ \ D).image p ∪ W

theorem projektion (s : F → Spur) (u : Signal) (b : F → ℕ) (hk : u.kopie = true) :
    univ.image (fun i => lesen (schritt (s i) u (b i))) =
      nach (lesen ∘ s) (wirkung s b) ((wirkung s b).image b) := by
  ext x
  simp only [folgetaste _ _ _ hk,nach,wirkung,mem_union,mem_image,mem_univ,
    mem_sdiff,mem_filter,true_and,not_not,Function.comp_apply]
  constructor
  · rintro ⟨i,hi⟩
    split at hi
    · exact Or.inr ⟨i,by assumption,hi⟩
    · exact Or.inl ⟨i,by simpa using ‹¬ b i ≠ (s i).roh›,hi⟩
  · rintro (⟨i,h,hi⟩ | ⟨i,h,hi⟩)
    · exact ⟨i, by simpa [h] using hi⟩
    · exact ⟨i, by simpa [h] using hi⟩

theorem vorhanden (p : F → ℕ) (D : Finset F) (W : Finset ℕ) (x : ℕ) :
    x ∈ nach p D W ↔ (∃ i, i ∉ D ∧ p i = x) ∨ x ∈ W := by
  simp [nach]

/-- Vergleich unter kontrollierten Annahmen. Die bisher gelesenen
Werte stimmen feldweise überein. Beide Wirkungen schreiben dieselbe
Menge W, jedoch an den Positionen D bzw. V. Ein exklusiver alter
Code bleibt bei der Verschiebung genau dann übrig, wenn D alle
seine Vorkommen trifft, V mindestens eines verfehlt und der Code
nicht erneut unter den neuen Werten vorkommt. -/
theorem verschoben (p : F → ℕ) (D V : Finset F) (W : Finset ℕ) (x : ℕ) :
    x ∈ nach p V W \ nach p D W ↔
      x ∉ W ∧ (∀ i, p i = x → i ∈ D) ∧ (∃ i, i ∈ D \ V ∧ p i = x) := by
  rw [mem_sdiff,vorhanden,vorhanden]
  constructor
  · rintro ⟨h,hD⟩
    have alle : ∀ i, p i = x → i ∈ D :=
      fun i hi => by_contra fun hn => hD (Or.inl ⟨i,hn,hi⟩)
    rcases h with ⟨i,hi,hx⟩ | h
    · exact ⟨fun hw => hD (Or.inr hw),alle,i,mem_sdiff.mpr ⟨alle i hx,hi⟩,hx⟩
    · exact (hD (Or.inr h)).elim
  · rintro ⟨hw,alle,i,hi,hx⟩
    refine ⟨Or.inl ⟨i,(mem_sdiff.mp hi).2,hx⟩,?_⟩
    rintro (⟨j,hj,hxj⟩ | h)
    · exact hj (alle j hxj)
    · exact hw h

/-- Disjunkte Wirkorte erhalten bei V alle früheren Beiträge
der Orte aus D, auch wenn sie in D vollständig verschwänden. -/
theorem getrennt (p : F → ℕ) (D V : Finset F) (W : Finset ℕ) (h : Disjoint D V) :
    D.image p ⊆ nach p V W := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (vorhanden p V W _).mpr (Or.inl ⟨i,disjoint_left.mp h hi,rfl⟩)

end Orte

/-- E und H enthalten die vertrauten Codes mit bzw. ohne bestätigte
Verbindung zur untersuchten Zelle. Toleranz acht für die Vorhersage
einer Wirkung und null für eine Ruhevorhersage. -/
def feuert (E H : Finset ℕ) (t : ℕ) (X : Finset ℕ) :=
  (X ∩ E).Nonempty ∧ (X ∩ H).card ≤ t

/-- Ein verbliebener erregender Code genügt genau bei eingehaltenem
Gesamtbudget. Unter D schweigt die Zelle genau bei fehlender
Erregung oder zu vielen vertrauten Gegenbeispielen. -/
theorem alte_bahn {F : Type} [Fintype F] [DecidableEq F]
    (p : F → ℕ) (D V : Finset F) (W E H : Finset ℕ) (t : ℕ)
    (hd : Disjoint D V) (he : (D.image p ∩ E).Nonempty) :
    (feuert E H t (nach p V W) ∧ ¬ feuert E H t (nach p D W)) ↔
      (nach p V W ∩ H).card ≤ t ∧
        ((nach p D W ∩ E) = ∅ ∨ t < (nach p D W ∩ H).card) := by
  obtain ⟨x,hx⟩ := he
  obtain ⟨hxD,hxE⟩ := mem_inter.mp hx
  have pos : (nach p V W ∩ E).Nonempty :=
    ⟨x,mem_inter.mpr ⟨getrennt p D V W hd hxD,hxE⟩⟩
  simp only [feuert,pos,true_and]
  rw [not_and_or,not_nonempty_iff_eq_empty,not_le]

section Beispiel

/-- Zwei Feldpositionen und drei gelesene Codes. An der ersten
Position liegt der rohe Code 4. Bei einer externen Änderung an
der zweiten Position schaltet die zuvor bestätigte Spur auf 1. -/
def eigen : Signal := ⟨true,false,true⟩
def pause : Signal := ⟨false,true,false⟩
def aussen : Signal := ⟨false,true,true⟩

def vorbereitet (i : Bool) : Spur :=
  let b := if i then 0 else 4
  let s := schritt (start (if i then 0 else 1)) eigen b
  let t := schritt (schritt s pause b) pause b
  schritt t aussen (if i then 2 else b)

def referenz (i : Bool) := start (if i then 2 else 1)
def muster (s : Bool → Spur) := univ.image (lesen ∘ s)

/-- In der Referenz trifft die Folgetaste die erste Position.
Mit alter Ausgabe trifft dieselbe neue Kennung 3 die zweite. -/
def direkt (i : Bool) := schritt (referenz i) eigen (if i then 2 else 3)
def versetzt (i : Bool) := schritt (vorbereitet i) eigen (if i then 3 else 4)

theorem ausgang :
    (vorbereitet false).an = true ∧ (vorbereitet false).roh = 4 ∧
    (∀ i, lesen (vorbereitet i) = lesen (referenz i)) ∧
    muster vorbereitet = {1,2} ∧ muster direkt = {2,3} ∧ muster versetzt = {1,3} ∧
    (versetzt false).an = true ∧ lesen (versetzt false) = 1 := by
  decide +kernel

/-- Bei denselben drei vertrauten Codes erhält die alte Bahn die
Bestätigung durch 1 und die neue durch 3. Die Ruhezelle ist mit
2 und 3 verbunden. Die Verschiebung kann beide Wirkungsvorhersagen
gleichzeitig zulassen und die Ruhevorhersage entfernen. -/
theorem konkurrenz :
    let alt := feuert {1} {2,3} 8
    let neu := feuert {3} {1,2} 8
    let ruhe := feuert {2,3} {1} 0
    alt (muster vorbereitet) ∧ ¬ neu (muster vorbereitet) ∧
    ¬ alt (muster direkt) ∧ neu (muster direkt) ∧ ruhe (muster direkt) ∧
    alt (muster versetzt) ∧ neu (muster versetzt) ∧ ¬ ruhe (muster versetzt) := by
  obtain ⟨_,_,_,vor,normal,verschiebung,_⟩ := ausgang
  rw [vor,normal,verschiebung]
  unfold feuert
  decide +kernel

end Beispiel
end Research.PersistentTrace
