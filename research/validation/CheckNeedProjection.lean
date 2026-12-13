import Mathlib

/-!
H238. Erster freier Blick auf denselben Text bei zwei zuvor
sichtbaren Quellen. Eine Maske bezeichnet die tatsächlich aktiven
Feldspuren. An diesen Orten gelangt der gespeicherte Ursprungswert
zur Bildvorhersage, überall sonst der gegenwärtige Rohwert.

Die Masken, die Vorgeschichte und der unveränderte Rohkanal sind
keine zusätzlichen Eingänge des hier betrachteten Lesers. Aussagen
über die Ununterscheidbarkeit seiner Eingänge gelten nur unter
dieser Einschränkung und für denselben eingefrorenen Lernstand.
-/
namespace Research.NeedProjection
open Finset

section Felder

variable {I C : Type}

def projektion (m : I → Bool) (alt roh : I → C) (i : I) :=
  if m i then alt i else roh i

/-- Exaktes Kriterium für beliebige indexierte Felder. Bei
verschiedenen Masken zählt auf einem nur einseitig ersetzten
Feld der Vergleich mit dem Rohwert der jeweils anderen Seite. -/
theorem gleich (m n : I → Bool) (a b x y : I → C) :
    projektion m a x = projektion n b y ↔
      (∀ i, m i = true → n i = true → a i = b i) ∧
      (∀ i, m i = true → n i = false → a i = y i) ∧
      (∀ i, m i = false → n i = true → x i = b i) ∧
      (∀ i, m i = false → n i = false → x i = y i) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩ <;> intro i hm hn <;>
      simpa [projektion,hm,hn] using congrFun h i
  · rintro ⟨h11,h10,h01,h00⟩
    funext i
    cases hm : m i <;> cases hn : n i
    · exact (by simpa [projektion,hm,hn] using h00 i hm hn)
    · exact (by simpa [projektion,hm,hn] using h01 i hm hn)
    · exact (by simpa [projektion,hm,hn] using h10 i hm hn)
    · exact (by simpa [projektion,hm,hn] using h11 i hm hn)

/-- Gemeinsamer Ursprungswert je Ort und gleicher roher Rest
außerhalb beider Masken. Auf der symmetrischen Differenz muss
der unmaskierte Wert jeweils dem Ursprung entsprechen. -/
theorem ursprung (m n : I → Bool) (a x y : I → C)
    (rest : ∀ i, m i = false → n i = false → x i = y i) :
    projektion m a x = projektion n a y ↔
      (∀ i, m i = true → n i = false → y i = a i) ∧
      (∀ i, m i = false → n i = true → x i = a i) := by
  rw [gleich]
  constructor
  · rintro ⟨_,h,k,_⟩
    exact ⟨fun i hm hn => (h i hm hn).symm,k⟩
  · rintro ⟨h,k⟩
    exact ⟨fun _ _ _ => rfl,fun i hm hn => (h i hm hn).symm,k,rest⟩

/-- Wenn alle Abweichungen von einer gemeinsamen Vergleichsansicht
durch passende Masken erfasst werden, bleibt auch ein neuer Text
an den unmaskierten Stellen unverändert erhalten. -/
theorem rekonstruktion (m : I → Bool) (a x ziel : I → C) :
    projektion m a x = ziel ↔
      (∀ i, m i = true → a i = ziel i) ∧ (∀ i, m i = false → x i = ziel i) := by
  constructor
  · intro h
    constructor <;> intro i hm <;> simpa [projektion,hm] using congrFun h i
  · rintro ⟨ha,hx⟩
    funext i
    cases hm : m i
    · simpa [projektion,hm] using hx i hm
    · simpa [projektion,hm] using ha i hm

end Felder

section Auslese

variable {I C J : Type} [Fintype I] [DecidableEq C]

def pool (x : I → C) := univ.image x

/-- Ein einziger Ort genügt. Die Häufigkeit und der Ort einer
Kennung gehen nicht in die räumliche Vorhersage ein. -/
theorem zusammen (x y : I → C) :
    pool x = pool y ↔ ∀ c, (∃ i, x i = c) ↔ ∃ j, y j = c := by
  simp [pool,Finset.ext_iff]

def vertraut (V X : Finset C) := V ∩ X
def erregung (V E X : Finset C) := (vertraut V X ∩ E).card
def messung (V : Finset C) (E : J → Finset C) (X : Finset C) :=
  ((vertraut V X).card,fun j => erregung V (E j) X)

def feuert (V E X : Finset C) (t : ℕ) :=
  0 < erregung V E X ∧ (vertraut V X).card - erregung V E X ≤ t

omit [Fintype I] in
theorem schwach (V X Y : Finset C) (E : J → Finset C)
    (h : vertraut V X = vertraut V Y) :
    messung V E X = messung V E Y ∧
    ∀ j t, feuert V (E j) X t ↔ feuert V (E j) Y t := by
  simp [messung,feuert,erregung,h]

omit [Fintype I] in
/-- Für alle denkbaren Kontaktmengen ist das Kriterium auch
notwendig. Eine einzelne festgelegte Sammlung von Bahnen kann
dagegen verschiedene vertraute Mengen gleich auswerten. -/
theorem alle_kontakte (V X Y : Finset C) :
    vertraut V X = vertraut V Y ↔ ∀ E, erregung V E X = erregung V E Y := by
  constructor
  · intro h E
    simp [erregung,h]
  · intro h
    ext c
    have e := h {c}
    by_cases hx : c ∈ vertraut V X <;> by_cases hy : c ∈ vertraut V Y <;>
      simp [erregung,inter_singleton_of_notMem,hx,hy] at e ⊢

end Auslese

section Auswahl

variable {A : Type}

/-- Für denselben Auftrag soll nur im zweiten Fall nachgesehen
werden. Beide Entscheidungen verwenden dieselbe deterministische
Funktion des jeweils bezeichneten Eingangs. -/
def selektiv (lesen : A → Bool) (da fehlt : A) :=
  lesen da = false ∧ lesen fehlt = true

/-- Verschiedene Eingänge erlauben eine beliebige Trennfunktion
auf diesen beiden Beispielen. Das beweist weder das Erlernen
einer solchen Funktion noch ihre Verwendung im Netz. -/
theorem moeglich (da fehlt : A) : (∃ f, selektiv f da fehlt) ↔ da ≠ fehlt := by
  classical
  constructor
  · rintro ⟨f,hd,hf⟩ rfl
    simp [hd] at hf
  · intro hn
    exact ⟨fun x => decide (x = fehlt),by simp [selektiv,hn]⟩

theorem keine_auswahl {I C : Type} [Fintype I] [DecidableEq C]
    (x y : I → C) (h : x = y) :
    (¬ ∃ f, selektiv f x y) ∧ (¬ ∃ g, selektiv g (pool x) (pool y)) := by
  simp [moeglich,h]

theorem gleiche_kenntnis {C J : Type} [DecidableEq C] (V X Y : Finset C)
    (E : J → Finset C) (h : vertraut V X = vertraut V Y) :
    ¬ ∃ f, selektiv f (messung V E X) (messung V E Y) := by
  rw [moeglich]
  exact fun hn => hn (schwach V X Y E h).1

theorem gleiche_muster {C J : Type} [DecidableEq C] (V X Y : Finset C)
    (E : J → Finset C) (h : X = Y) :
    ¬ ∃ f, selektiv f (messung V E X) (messung V E Y) :=
  gleiche_kenntnis V X Y E (congrArg (vertraut V) h)

end Auswahl

section Beispiele

/-- Drei abstrakte Positionen. Eine Quelle erscheint als Code 3
links, die andere als Code 5 in der Mitte. Der neue Text rechts
mit Code 9 bleibt erhalten. Der Wert vor der jeweiligen Ausgabe
war an beiden Quellorten 0. -/
def maske (b : Bool) (i : Fin 3) := decide (i = if b then 1 else 0)
def roh (b : Bool) (i : Fin 3) : ℕ :=
  if i = 2 then 9 else if maske b i then (if b then 5 else 3) else 0
def gelesen (b : Bool) := projektion (maske b) (fun _ => 0) (roh b)

theorem verdeckt :
    maske false ≠ maske true ∧ roh false ≠ roh true ∧
    gelesen false = gelesen true ∧ gelesen false 2 = 9 ∧
    ¬ ∃ f, selektiv f (gelesen false) (gelesen true) := by
  have eq : gelesen false = gelesen true := by funext i; fin_cases i <;> rfl
  exact ⟨fun h => (by decide : maske false 0 ≠ maske true 0) (congrFun h 0),
    fun h => (by decide : roh false 0 ≠ roh true 0) (congrFun h 0),eq,rfl,
    (moeglich _ _).not.mpr (not_not.mpr eq)⟩

/-- Mit zusätzlichem Rohkanal genügt das Vorkommen des Codes 5.
Alternativ genügt ein aus der Vergangenheit erhaltenes Bit.
Das sind mögliche Unterscheidungen, keine gemessenen Motorwege. -/
theorem weitere_eingaenge :
    let a := pool (gelesen false)
    let b := pool (gelesen true)
    a = b ∧
    selektiv (fun p : Finset ℕ × Finset ℕ => decide (5 ∈ p.2))
      (a,pool (roh false)) (b,pool (roh true)) ∧
    selektiv (fun p : Finset ℕ × Bool => p.2) (a,false) (b,true) := by
  refine ⟨congrArg pool verdeckt.2.2.1,?_⟩
  unfold selektiv
  decide +kernel

/-- Zwei verschiedene Feldanordnungen mit exakt denselben
Kennungen. Keine der lokalen Positionen stimmt überein. -/
theorem ortsverlust :
    let x := fun i : Bool => i
    let y := fun i : Bool => !i
    (∀ i, x i ≠ y i) ∧ pool x = pool y := by
  decide +kernel

/-- Die Auslese kann nochmals Information verlieren. In der
ersten Zeile unterscheiden sich nur unbekannte Codes. In der
zweiten sind die vertrauten Codes verschieden und eine konkrete
Bahn misst trotzdem dieselbe Vertrautheit und Erregung. -/
theorem gleiche_messung :
    let X : Finset ℕ := {1,2}
    let Y : Finset ℕ := {1,3}
    let E := fun _ : Unit => ({1} : Finset ℕ)
    let V : Finset ℕ := {1,2,3}
    X ≠ Y ∧ vertraut {1} X = vertraut {1} Y ∧
      vertraut V X ≠ vertraut V Y ∧ messung V E X = messung V E Y := by
  refine ⟨by decide,by decide,by decide,?_⟩
  apply Prod.ext
  · decide
  · funext i
    cases i
    decide

end Beispiele
end Research.NeedProjection
