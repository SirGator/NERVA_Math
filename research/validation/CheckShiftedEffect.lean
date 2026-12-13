import Mathlib

/-!
H228. Vergleich vor der zweiten Motorwahl. Die vor dem ersten
Anschlag gelesenen Feldwerte p stimmen ortsweise überein. Die
Rohwerte, die Wirkorte und die neu gesetzten Codes dürfen sich
unterscheiden. K bezeichnet die Folge mit alter Ausgabe in H227,
R die zurückgesetzte Vergleichsfolge in H223. Beide Auslesungen
benutzen dieselben eingefrorenen Kontakte.

Die Mengen des jeweils anderen Verlaufs werden nur zur externen
Diagnose herangezogen. Gleiche Motorzustände werden nicht vorausgesetzt.
-/
namespace Research.ShiftedEffect
open Finset

section Herkunft

variable {F : Type} [Fintype F] [DecidableEq F]

structure Wirkung (F : Type) where
  vorher : F → ℕ
  danach : F → ℕ

def orte (w : Wirkung F) := univ.filter fun i => w.danach i ≠ w.vorher i
def geschrieben (w : Wirkung F) := (orte w).image w.danach
def alt (p : F → ℕ) := univ.image p
def rest (p : F → ℕ) (w : Wirkung F) := (univ \ orte w).image p

/-- Bei einer Kopie ist der neue Rohwert genau an den geänderten
Feldern maßgeblich. Alle anderen behalten ihren gelesenen Wert.
Im Vergleich ohne Spuren gilt p = vorher. -/
def ausgabe (p : F → ℕ) (w : Wirkung F) (i : F) :=
  if w.danach i ≠ w.vorher i then w.danach i else p i

def pool (p : F → ℕ) (w : Wirkung F) := univ.image (ausgabe p w)

omit [DecidableEq F] in
theorem ohne_spur (w : Wirkung F) : pool w.vorher w = univ.image w.danach := by
  unfold pool ausgabe
  congr 1
  funext i
  split <;> grind

theorem wirkung (p : F → ℕ) (w : Wirkung F) :
    pool p w = rest p w ∪ geschrieben w := by
  ext x
  simp only [pool,ausgabe,rest,geschrieben,orte,mem_union,mem_image,mem_univ,
    mem_sdiff,mem_filter,true_and,not_not]
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : w.danach i = w.vorher i
    · exact Or.inl ⟨i,h,by simpa [h] using hi⟩
    · exact Or.inr ⟨i,h,by simpa [h] using hi⟩
  · rintro (⟨i,h,hi⟩ | ⟨i,h,hi⟩) <;> exact ⟨i,by simpa [h] using hi⟩

/-- In der Auswertung werden die gelesenen Werte verglichen.
Eine Rohänderung kann unsichtbar bleiben, wenn ihr neuer Wert
genau dem vorher gelesenen Wert entspricht. -/
def sichtbar (p : F → ℕ) (w : Wirkung F) : Wirkung F := ⟨p,ausgabe p w⟩

omit [DecidableEq F] in
theorem messung (p : F → ℕ) (w : Wirkung F) :
    pool p (sichtbar p w) = pool p w ∧
      ∀ i, i ∈ orte (sichtbar p w) ↔ i ∈ orte w ∧ w.danach i ≠ p i := by
  refine ⟨ohne_spur (sichtbar p w),?_⟩
  intro i
  simp [orte,sichtbar,ausgabe]

/-- Auch bei Änderung des Rohwerts kann der alte gelesene Wert
am selben Ort erhalten sein. Hier liegt vorher eine aktive Spur
von 2 auf 1 vor. Beim Anschlag kehrt das Rohfeld selbst auf 1 zurück. -/
theorem rueckkehr :
    let w : Wirkung Bool := ⟨fun _ => 2,fun _ => 1⟩
    let p : Bool → ℕ := fun _ => 1
    true ∈ orte w ∧ true ∉ orte (sichtbar p w) := by
  decide +kernel

theorem fehlt (p : F → ℕ) (w : Wirkung F) (x : ℕ) :
    x ∉ pool p w ↔ x ∉ geschrieben w ∧ ∀ i, p i = x → i ∈ orte w := by
  rw [wirkung]
  simp only [rest,mem_union,mem_image,mem_sdiff,mem_univ,true_and]
  grind

/-- Ein alter Code kann nur in K übrig bleiben, wenn R alle
bisherigen Vorkommen trifft und den Code nirgends neu schreibt.
Mindestens ein solches Feld muss K auslassen. K darf den Code
zusätzlich noch an anderer Stelle neu schreiben. -/
theorem uebrig (p : F → ℕ) (K R : Wirkung F) (x : ℕ) :
    x ∈ (pool p K \ pool p R) ∩ rest p K ↔
      x ∉ geschrieben R ∧ (∀ i, p i = x → i ∈ orte R) ∧
        ∃ i ∈ orte R \ orte K, p i = x := by
  rw [mem_inter,mem_sdiff,fehlt,wirkung p K]
  simp only [rest,mem_union,mem_image,mem_sdiff,mem_univ,true_and]
  grind

/-- Ausschließlich aus der alten Projektion stammt ein solcher
Code, falls er auch in K nicht neu geschrieben wird. -/
theorem nur_alt (p : F → ℕ) (K R : Wirkung F) (x : ℕ) :
    x ∈ (pool p K \ pool p R) \ geschrieben K ↔
      x ∉ geschrieben K ∧ x ∉ geschrieben R ∧
        (∀ i, p i = x → i ∈ orte R) ∧ ∃ i ∈ orte R \ orte K, p i = x := by
  rw [← uebrig, mem_sdiff,mem_inter,mem_sdiff,wirkung p K,mem_union]
  tauto

omit [DecidableEq F] in
theorem neu (p : F → ℕ) (K R : Wirkung F) (x : ℕ) :
    x ∈ (pool p K \ pool p R) \ alt p ↔
      x ∉ alt p ∧ x ∈ geschrieben K ∧ x ∉ geschrieben R := by
  classical
  have ha (w : Wirkung F) : rest p w ⊆ alt p :=
    image_mono p sdiff_subset
  have hk := @ha K x
  have hr := @ha R x
  simp only [mem_sdiff,wirkung,mem_union]
  tauto

/-- Die Einteilung nach Vorkommen vor dem Anschlag kann einen
dritten Fall verdecken. Ein alter Code kann an allen ursprünglichen
Orten ausgefallen und ausschließlich neu geschrieben worden sein. -/
theorem ersetzt (p : F → ℕ) (K R : Wirkung F) (x : ℕ) :
    x ∈ ((pool p K \ pool p R) ∩ alt p) \ rest p K ↔
      x ∈ alt p ∧ x ∉ rest p K ∧ x ∈ geschrieben K ∧ x ∉ pool p R := by
  simp only [mem_sdiff,mem_inter,wirkung p K,mem_union]
  tauto

/-- Wie in der Auswertung zählen unveränderte und neu belegte
Positionen getrennt. Dieselbe Kennung kann in beiden Gruppen
vertreten sein. Die Aussagen über die Wirkorte gelten auch für
die sichtbaren Änderungen, weil deren Pool identisch ist. -/
theorem quellen (p : F → ℕ) (K R : Wirkung F) :
    let extra := pool p K \ pool p R
    let s := sichtbar p K
    (rest p s ∩ extra) ∪ (geschrieben s ∩ extra) = extra := by
  dsimp only
  rw [← union_inter_distrib_right, ← wirkung, (messung p K).1]
  exact inter_eq_right.mpr sdiff_subset

end Herkunft

section Gegenprobe

/-- E und H enthalten die vertrauten Codes mit bzw. ohne Bestätigung
an einer festen Bahn. In der Vorhersage gilt t = 8, bei Ruhe t = 0. -/
def hemmung (H X : Finset ℕ) := (X ∩ H).card
def feuert (E H : Finset ℕ) (t : ℕ) (X : Finset ℕ) :=
  (X ∩ E).Nonempty ∧ hemmung H X ≤ t

variable (E H : Finset ℕ) (t : ℕ) (K R : Finset ℕ)

theorem zerlegung :
    hemmung H K = hemmung H (K ∩ R) + hemmung H (K \ R) := by
  have eq : K ∩ R ∪ K \ R = K := by ext i; simp
  unfold hemmung
  rw [← card_union_of_disjoint,← union_inter_distrib_right,eq]
  exact (disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp (mem_inter.mp h').1).2 (mem_inter.mp (mem_inter.mp h).1).2)

/-- Auch bei zwei Ursprüngen belastet ein hemmender Code das
Budget genau einmal. A und B stehen für die beiden Mengen aus
`quellen`, X für alle exklusiven Codes. -/
theorem drei_beitraege (A B X : Finset ℕ) (h : A ∪ B = X) :
    hemmung H X =
      hemmung H (A \ B) + hemmung H (B \ A) + hemmung H (A ∩ B) := by
  subst X
  have eq : (A ∪ B) \ A = B \ A := by ext i; simp
  rw [zerlegung H (A ∪ B) A, inter_eq_right.mpr subset_union_left, eq,zerlegung H A B]
  omega

theorem monoton {X Y : Finset ℕ} (h : X ⊆ Y) : hemmung H X ≤ hemmung H Y :=
  card_le_card (inter_subset_inter h Subset.rfl)

/-- Nach dem Entfernen aller nur in K vorkommenden Codes verbleibt
die Schnittmenge. Wenn R feuert, belegt ein Treffer dort genau eine
gemeinsame Erregung. Die übrigen Hemmungen sind bereits durch R
nach oben beschränkt. -/
theorem schnitt (hr : feuert E H t R) :
    feuert E H t (K \ (K \ R)) ↔ (K ∩ R ∩ E).Nonempty := by
  have eq : K \ (K \ R) = K ∩ R := by ext i; simp
  rw [eq,feuert,and_iff_left ((monoton H inter_subset_right).trans hr.2)]

/-- Bei gemeinsamer Erregung entscheidet einzig die Zahl der nur
in K auftretenden hemmenden Codes im Verhältnis zum Restbudget. -/
theorem unterdrueckt (hr : feuert E H t R) (he : (K ∩ R ∩ E).Nonempty) :
    ¬ feuert E H t K ↔ t - hemmung H (K ∩ R) < hemmung H (K \ R) := by
  have hk : (K ∩ E).Nonempty :=
    he.mono (inter_subset_inter inter_subset_left Subset.rfl)
  have := (monoton H (show K ∩ R ⊆ R from inter_subset_right)).trans hr.2
  rw [feuert,and_iff_right hk,zerlegung H K R]
  omega

/-- Beim Einfügen aller fehlenden Codes ist die Erregung von R
garantiert. Zu den Hemmungen aus R kommen sämtliche exklusiven
Hemmungen aus K hinzu. -/
theorem ergaenzen (hr : feuert E H t R) :
    feuert E H t (K ∪ (R \ K)) ↔ hemmung H R + hemmung H (K \ R) ≤ t := by
  have eq : K ∪ (R \ K) = R ∪ (K \ R) := by ext i; simp; tauto
  have he : ((R ∪ (K \ R)) ∩ E).Nonempty :=
    hr.1.mono (inter_subset_inter subset_union_left Subset.rfl)
  rw [eq,feuert,and_iff_right he]
  unfold hemmung
  rw [union_inter_distrib_right,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp (mem_inter.mp h').1).2 (mem_inter.mp h).1

/-- Bei erhaltener Erregung und ausbleibender Antwort kann auch
das Hinzufügen beliebig vieler weiterer Codes nicht helfen. -/
theorem keine_ergaenzung (he : (K ∩ E).Nonempty) (hk : ¬ feuert E H t K)
    (X : Finset ℕ) (hx : K ⊆ X) : ¬ feuert E H t X :=
  fun hit => hk ⟨he,(monoton H hx).trans hit.2⟩

/-- Die Gegenrichtung ist falsch. In K fehlt nur eine Erregung.
Beim Einfügen aller fehlenden Codes kommt aber mit der Erregung
ein weiterer Hemmcode hinzu. Der Misserfolg der Vereinigung allein
beweist daher keine Überschreitung der Toleranz in K. -/
theorem grenze :
    let E := ({0} : Finset ℕ)
    let H := ({1,2} : Finset ℕ)
    let K := ({1} : Finset ℕ)
    let R := ({0,2} : Finset ℕ)
    feuert E H 1 R ∧ ¬ feuert E H 1 K ∧ hemmung H K = 1 ∧
    ¬ feuert E H 1 (K ∪ R) ∧ feuert E H 1 (insert 0 K) := by
  unfold feuert hemmung
  decide +kernel

end Gegenprobe
end Research.ShiftedEffect
