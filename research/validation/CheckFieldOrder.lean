import Mathlib

/-!
H246. Eine Zeile besteht aus den Codes überlappender 8 × 8 Felder
in aufsteigender horizontaler Lage. Der Abstand d zählt Schritte
zwischen Feldanfängen. Ein Paar beginnt links und endet d Schritte
weiter rechts in derselben Zeile. Am Bildrand gibt es keinen Umlauf.
Die Zerlegung in Ausschnitte bezieht sich auf Feldcodes. Für einen
Vergleich von Schriftzügen sind auch die überlappenden Randfelder
am tatsächlichen Bild zu prüfen.
-/
namespace Research.FieldOrder

variable {I : Type} [DecidableEq I]

def paare (d : ℕ) (s : List I) :=
  (s.take (s.length - d)).zip (s.drop d)

def zahl (d : ℕ) (s : List I) (p : I × I) := (paare d s).count p

def ende (d : ℕ) (s : List I) := s.drop (s.length - d)

def rand (d : ℕ) (a b : List I) (p : I × I) :=
  ((ende d a).zip (b.take d)).count p

variable (d : ℕ) (p : I × I)

omit [DecidableEq I] in
/-- Bei wenigstens d Feldern pro Teil gibt es genau d Paare über
der Grenze. Sie verbinden das Ende des linken mit dem Anfang
des rechten Abschnitts. -/
theorem zerlegung (a b : List I) (ha : d ≤ a.length) (hb : d ≤ b.length) :
    paare d (a ++ b) = paare d a ++ (((ende d a).zip (b.take d)) ++ paare d b) := by
  have links : (a ++ b).take ((a ++ b).length - d) =
      a.take (a.length - d) ++ (ende d a ++ b.take (b.length - d)) := by
    rw [List.length_append, show a.length + b.length - d = a.length + (b.length - d) by omega,
        List.take_length_add_append, ← List.append_assoc]
    simp [ende]
  have rechts : (a ++ b).drop d = a.drop d ++ (b.take d ++ b.drop d) := by
    rw [List.drop_append_of_le_length ha, List.take_append_drop]
  have h₁ : (a.take (a.length - d)).length = (a.drop d).length := by simp
  have h₂ : (ende d a).length = (b.take d).length := by
    simp only [ende,List.length_drop,List.length_take]
    omega
  unfold paare
  rw [links,rechts,List.zip_append h₁,List.zip_append h₂]

theorem teilen (a b : List I) (ha : d ≤ a.length) (hb : d ≤ b.length) :
    zahl d (a ++ b) p = zahl d a p + (rand d a b p + zahl d b p) := by
  simp only [zahl,rand,zerlegung d a b ha hb,List.count_append]

theorem vorne (a b c : List I) (ha : d ≤ a.length) (hb : d ≤ b.length) :
    zahl d (a ++ (b ++ c)) p = zahl d a p + (rand d a b p + zahl d (b ++ c) p) := by
  have h : d ≤ (b ++ c).length := by simp only [List.length_append]; omega
  rw [teilen d p a (b ++ c) ha h]
  simp only [rand,List.take_append_of_le_length hb]

section Tausch

variable (L A M B R : List I)

def zeile := L ++ (A ++ (M ++ (B ++ R)))

def wechsel :=
  rand d L A p + rand d A M p + rand d M B p + rand d B R p

theorem einzeln (x : I) :
    (zeile L A M B R).count x = (zeile L B M A R).count x := by
  simp only [zeile,List.count_append]
  omega

variable (hL : d ≤ L.length) (hA : d ≤ A.length) (hM : d ≤ M.length)
  (hB : d ≤ B.length) (hR : d ≤ R.length)
include hL hA hM hB hR

/-- Die inneren Paare der fünf Abschnitte heben sich beim Vergleich
auf. Entscheidend ist die Summe der vier gerichteten Randbeiträge.
Ein einzelner veränderter Rand kann also ausgeglichen werden. -/
theorem unterscheidung :
    zahl d (zeile L A M B R) p ≠ zahl d (zeile L B M A R) p ↔
      wechsel d p L A M B R ≠ wechsel d p L B M A R := by
  unfold zeile wechsel
  rw [vorne d p L A _ hL hA, vorne d p A M _ hA hM, vorne d p M B _ hM hB,
      teilen d p B R hB hR, vorne d p L B _ hL hB, vorne d p B M _ hB hM,
      vorne d p M A _ hM hA, teilen d p A R hA hR]
  omega

theorem trennbar :
    zahl d (zeile L A M B R) ≠ zahl d (zeile L B M A R) ↔
      ∃ q, wechsel d q L A M B R ≠ wechsel d q L B M A R := by
  rw [Ne,funext_iff]
  push Not
  exact exists_congr fun q => unterscheidung d q L A M B R hL hA hM hB hR

theorem blind (hl : A.take d = B.take d) (hr : ende d A = ende d B) :
    zahl d (zeile L A M B R) = zahl d (zeile L B M A R) := by
  funext q
  by_contra h
  apply (unterscheidung d q L A M B R hL hA hM hB hR).mp h
  simp only [wechsel,rand,hl,hr]

end Tausch

section Verschiebung

variable (s v : List I) (h : d ≤ s.length)
include h

/-- Auch bei einem schmalen linken Rand hängen die zusätzlichen
Paare nur von diesem Rand und den ersten d Werten der Zeile ab. -/
theorem links :
    zahl d (v ++ s) p =
      (v.zip ((v ++ s.take d).drop d)).count p + zahl d s p := by
  have hl : (v ++ s).take ((v ++ s).length - d) = v ++ s.take (s.length - d) := by
    rw [List.length_append,show v.length + s.length - d = v.length + (s.length - d) by omega,
        List.take_length_add_append]
  have hlen : d ≤ (v ++ s.take d).length := by
    simp only [List.length_append,List.length_take]
    omega
  have hr : (v ++ s).drop d = (v ++ s.take d).drop d ++ s.drop d := by
    rw [← List.drop_append_of_le_length hlen,List.append_assoc,List.take_append_drop]
  have hn : v.length = ((v ++ s.take d).drop d).length := by
    simp only [List.length_drop,List.length_append,List.length_take]
    omega
  unfold zahl paare
  rw [hl,hr,List.zip_append hn,List.count_append]

theorem rechts :
    zahl d (s ++ v) p =
      zahl d s p + (((ende d s ++ v).take v.length).zip v).count p := by
  have hl : (s ++ v).take ((s ++ v).length - d) =
      s.take (s.length - d) ++ (ende d s ++ v).take v.length := by
    rw [List.length_append,show s.length + v.length - d = (s.length-d) + v.length by omega,
        List.take_add,List.take_append_of_le_length (Nat.sub_le _ _),
        List.drop_append_of_le_length (Nat.sub_le _ _)]
    rfl
  have hn : (s.take (s.length-d)).length = (s.drop d).length := by simp
  unfold zahl paare
  rw [hl,List.drop_append_of_le_length h,List.zip_append hn,List.count_append]

end Verschiebung

/-- Rechts entfällt v, links tritt u hinzu. Beide Fragen verlieren
denselben Streifen und gewinnen denselben neuen Streifen. Diese
Streifen dürfen sich voneinander unterscheiden. So können am linken
Rand erstmals sichtbare Teilfelder rechte Leerfelder ersetzen.
Die gemeinsamen d Randwerte betreffen die verbleibenden Bereiche. -/
theorem randwechsel (a b v u : List I) (ha : d ≤ a.length) (hb : d ≤ b.length)
    (hl : a.take d = b.take d) (hr : ende d a = ende d b) :
    (zahl d (a ++ v) p : ℤ) - zahl d (b ++ v) p =
    (zahl d (u ++ a) p : ℤ) - zahl d (u ++ b) p := by
  rw [rechts d p a v ha,rechts d p b v hb,links d p a u ha,links d p b u hb,hl,hr]
  omega

/-- Eine Randliste v wird von rechts nach links verlegt. Sie darf kürzer
als d sein. Durch gleiche Anfänge und Enden beider Fragen bleibt der
Kontrast erhalten, selbst wenn sich jede einzelne Häufigkeit ändert. -/
theorem kontrast (a b v : List I) (ha : d ≤ a.length) (hb : d ≤ b.length)
    (hl : a.take d = b.take d) (hr : ende d a = ende d b) :
    (zahl d (a ++ v) p : ℤ) - zahl d (b ++ v) p =
    (zahl d (v ++ a) p : ℤ) - zahl d (v ++ b) p :=
  randwechsel d p a b v v ha hb hl hr

/-- Für eine einzelne Zeile bleibt die Häufigkeit bei einer
Verschiebung um n Stellen erhalten, wenn die ersten und letzten
d Codes des verbleibenden Bereichs bereits leer sind. -/
theorem leerraum (s : List I) (z : I) (n : ℕ) (h : d ≤ s.length)
    (hl : s.take d = List.replicate d z) (hr : ende d s = List.replicate d z) :
    zahl d (s ++ List.replicate n z) = zahl d (List.replicate n z ++ s) := by
  funext q
  rw [rechts d q s _ h,links d q s _ h,hl,hr,← List.replicate_add,← List.replicate_add]
  simp [add_comm]

section Bild

variable {F : Type} [Fintype F] (a b v : F → List I)

def bild := ∑ i, zahl d (a i) p

/-- Nach dem Zusammenzählen aller Zeilen genügt eine Änderung in
einer einzelnen Zeile nur dann, wenn andere Zeilen sie bei diesem
Paar nicht exakt ausgleichen. -/
theorem bildvergleich :
    (fun q => bild d q a) ≠ (fun q => bild d q b) ↔
      ∃ q, (∑ i, ((zahl d (a i) q : ℤ) - zahl d (b i) q)) ≠ 0 := by
  rw [Ne,funext_iff]
  push Not
  apply exists_congr
  intro q
  simp only [bild, Finset.sum_sub_distrib, ← Nat.cast_sum]
  omega

theorem bildrandwechsel (u : F → List I)
    (ha : ∀ i, d ≤ (a i).length) (hb : ∀ i, d ≤ (b i).length)
    (hl : ∀ i, (a i).take d = (b i).take d)
    (hr : ∀ i, ende d (a i) = ende d (b i)) :
    (bild d p (fun i => a i ++ v i) : ℤ) - bild d p (fun i => b i ++ v i) =
    (bild d p (fun i => u i ++ a i) : ℤ) - bild d p (fun i => u i ++ b i) := by
  simp only [bild, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    randwechsel d p (a i) (b i) (v i) (u i) (ha i) (hb i) (hl i) (hr i)

theorem bildverschiebung
    (ha : ∀ i, d ≤ (a i).length) (hb : ∀ i, d ≤ (b i).length)
    (hl : ∀ i, (a i).take d = (b i).take d)
    (hr : ∀ i, ende d (a i) = ende d (b i)) :
    (bild d p (fun i => a i ++ v i) : ℤ) - bild d p (fun i => b i ++ v i) =
    (bild d p (fun i => v i ++ a i) : ℤ) - bild d p (fun i => v i ++ b i) :=
  bildrandwechsel d p a b v v ha hb hl hr

end Bild

def ungeordnet (d : ℕ) (s : List ℕ) :=
  (paare d s).map fun q => (min q.1 q.2,max q.1 q.2)

/-- Zwei gleich umrandete Ausschnitte. Der kurze Abstand verpasst
die Vertauschung. Bei Abstand vier unterscheidet bereits das Paar
(1,2) beide Reihenfolgen mit den Häufigkeiten eins und null.
Ohne Richtung bleiben sogar die Paarlisten identisch. -/
theorem beispiel :
    let a := zeile [0] [0,1,0] [0] [0,2,0] [0]
    let b := zeile [0] [0,2,0] [0] [0,1,0] [0]
    (∀ x, a.count x = b.count x) ∧ zahl 1 a = zahl 1 b ∧
      zahl 4 a (1,2) = 1 ∧ zahl 4 b (1,2) = 0 ∧ ungeordnet 4 a = ungeordnet 4 b := by
  refine ⟨einzeln _ _ _ _ _,?_,by decide,by decide,by decide⟩
  exact blind 1 [0] [0,1,0] [0] [0,2,0] [0] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end Research.FieldOrder
