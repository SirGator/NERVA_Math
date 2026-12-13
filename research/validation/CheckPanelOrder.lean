import Mathlib

/-!
H180. Eine nichtleere Folge besteht aus dem Startmenü s und der Liste
der folgenden Menüs. Für jedes Startmenü und jeden gerichteten Übergang
wird ein fester Block von Beobachtungspaaren (x,z) vorausgesetzt. Bei
verzögertem Eingang gehört das erste Paar zum jeweiligen Übergang.
Ob dieselben Paare in weiteren Versuchen wiederkehren, bleibt zu messen.

Für einen Kontakt kann man als additive Größen die Anzahl und die Summen
von x, z und x*z verwenden. Eine gemeinsame Vorgeschichte wird einmal
addiert. Die Aussagen betreffen die lokale Statistik bei festem Ablesebild.
Der dynamische Motorzustand und tatsächliche Tastenfolgen bleiben offen.
-/
namespace Research.PanelOrder

inductive Menue
  | A | B
  deriving DecidableEq

open Menue

structure Zahlen where
  aa : ℕ
  ab : ℕ
  ba : ℕ
  bb : ℕ
  deriving DecidableEq

def plus : Menue → Menue → Zahlen → Zahlen
  | A, A, z => {z with aa := z.aa + 1}
  | A, B, z => {z with ab := z.ab + 1}
  | B, A, z => {z with ba := z.ba + 1}
  | B, B, z => {z with bb := z.bb + 1}

def anzahl : Menue → List Menue → Zahlen
  | _, [] => ⟨0,0,0,0⟩
  | s, t :: xs => plus s t (anzahl t xs)

def ende : Menue → List Menue → Menue
  | s, [] => s
  | _, t :: xs => ende t xs

section Statistik

variable {G : Type} [AddCommMonoid G] (vor : G)
  (start : Menue → G) (block : Menue → Menue → G)

def folge : Menue → List Menue → G
  | _, [] => 0
  | s, t :: xs => block s t + folge t xs

def auswertung (z : Zahlen) : G :=
  z.aa • block A A + z.ab • block A B + z.ba • block B A + z.bb • block B B

theorem uebergaenge (s : Menue) (xs : List Menue) :
    folge block s xs = auswertung block (anzahl s xs) := by
  induction xs generalizing s with
  | nil => simp [folge, auswertung, anzahl]
  | cons t xs ih =>
    rw [folge, ih, anzahl]
    cases s <;> cases t <;> simp only [plus, auswertung, succ_nsmul] <;> abel

def statistik (s : Menue) (xs : List Menue) : G :=
  vor + start s + folge block s xs

/-- Der erste Block kommt genau einmal hinzu. Die vier Vielfachheiten
genügen gemeinsam mit dem Startmenü für jede additive Statistik. -/
theorem zusammenfassung (s : Menue) (xs : List Menue) :
    statistik vor start block s xs = vor + start s + auswertung block (anzahl s xs) := by
  rw [statistik, uebergaenge]

theorem gleich (s : Menue) (xs ys : List Menue) (h : anzahl s xs = anzahl s ys) :
    statistik vor start block s xs = statistik vor start block s ys := by
  rw [zusammenfassung, zusammenfassung, h]

end Statistik

/-- Pro Kontakt werden die vier Summen (n, X, Z, P) komponentenweise
addiert. Erst danach wird der signierte Beitrag ausgewertet. -/
abbrev Zaehler := ℤ × ℤ × ℤ × ℤ

def beitrag (q : ℤ) (daten : Zaehler) : ℤ :=
  let (n, x, z, p) := daten
  (n * p - x * z) * Int.sign (n * q - x)

theorem strom {J : Type} [Fintype J] (vor : J → Zaehler)
    (start : Menue → J → Zaehler) (block : Menue → Menue → J → Zaehler)
    (s : Menue) (xs ys : List Menue) (h : anzahl s xs = anzahl s ys) (q : J → ℤ) :
    (∑ j, beitrag (q j) (statistik vor start block s xs j)) =
    (∑ j, beitrag (q j) (statistik vor start block s ys j)) := by
  rw [gleich vor start block s xs ys h]

def wert : Menue → ℤ
  | A => 0
  | B => 1

/-- AB erhöht den Wert um eins, BA senkt ihn um eins. -/
theorem randbilanz (s : Menue) (xs : List Menue) :
    ((anzahl s xs).ab : ℤ) - (anzahl s xs).ba = wert (ende s xs) - wert s := by
  induction xs generalizing s with
  | nil => simp [anzahl, ende]
  | cons t xs ih =>
    specialize ih t
    cases s <;> cases t <;> simp [anzahl, ende, wert, plus] at * <;> omega

/-- Das letzte Menü lässt sich aus dem Start und den Wechselzahlen bestimmen. -/
def schluss (s : Menue) (z : Zahlen) : Menue :=
  if 0 < wert s + z.ab - z.ba then B else A

theorem letztes (s : Menue) (xs : List Menue) :
    schluss s (anzahl s xs) = ende s xs := by
  have h := randbilanz s xs
  have e : wert s + (anzahl s xs).ab - (anzahl s xs).ba = wert (ende s xs) := by omega
  rw [schluss, e]
  cases ende s xs <;> decide

def weiter (s t : Menue) (z : Zahlen) := plus (schluss s z) t z

private theorem tausche (a b c d : Menue) (z : Zahlen) :
    plus a b (plus c d z) = plus c d (plus a b z) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem anhaengen (s : Menue) (xs : List Menue) (t : Menue) :
    anzahl s (xs ++ [t]) = weiter s t (anzahl s xs) := by
  rw [weiter, letztes]
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append, anzahl, ih, anzahl, ende, tausche]

/-- Nach n Übergängen hat jede Folge n+1 Blöcke einschließlich des
Startblocks. Gleiche Zählstände werden in der Menge zusammengefasst. -/
def erreichbar (s : Menue) : ℕ → Finset Zahlen
  | 0 => {⟨0,0,0,0⟩}
  | n+1 => (erreichbar s n).image (weiter s A) ∪ (erreichbar s n).image (weiter s B)

/-- Beide Anhängemöglichkeiten erzeugen genau die erreichbaren Zählstände.
Die Menge enthält jeden Zustand genau einmal. Seine Häufigkeit bleibt offen. -/
theorem vollstaendig (s : Menue) (n : ℕ) (z : Zahlen) :
    z ∈ erreichbar s n ↔ ∃ xs : List Menue, xs.length = n ∧ anzahl s xs = z := by
  induction n generalizing z with
  | zero => simp [erreichbar, anzahl, eq_comm]
  | succ n ih =>
    rw [erreichbar, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
      · obtain ⟨xs,hx,rfl⟩ := (ih u).mp hu
        exact ⟨xs ++ [A], by simp [hx], anhaengen s xs A⟩
      · obtain ⟨xs,hx,rfl⟩ := (ih u).mp hu
        exact ⟨xs ++ [B], by simp [hx], anhaengen s xs B⟩
    · rintro ⟨xs,hx,rfl⟩
      have ne : xs ≠ [] := by
        rintro rfl
        simp at hx
      have h : anzahl s xs.dropLast ∈ erreichbar s n :=
        (ih _).mpr ⟨xs.dropLast, by simp [hx], rfl⟩
      have step := anhaengen s xs.dropLast (xs.getLast ne)
      rw [List.dropLast_append_getLast] at step
      cases e : xs.getLast ne <;> rw [e] at step
      · exact Or.inl ⟨_,h,step.symm⟩
      · exact Or.inr ⟨_,h,step.symm⟩

end Research.PanelOrder
