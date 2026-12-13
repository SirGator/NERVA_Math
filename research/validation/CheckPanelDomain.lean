import Mathlib

/-!
H181. Gebietsabdeckung für jede nichtleere Folge aus A und B mit
L mindestens 65. Das erste Menü und das letzte werden jeweils fixiert.
Jeder Anfang und jeder gerichtete Übergang liefert einen festen Beitrag
zu einer der Summen n, X, Z oder P. Wir skalieren alle mit t = 1/L.

Die sechs Gewichte einer Prismahälfte sind für alle Kontaktstatistiken
dieselben. Sie liefern die konvexe Darstellung in CheckPanelCone.lean.
Die Ecken des einschließenden Prismas müssen selbst keine beobachtbaren
Folgen sein. Insbesondere dient t = 0 nur als Rand der Rechnung.
-/
namespace Research.PanelDomain

inductive Menue
  | A | B
  deriving DecidableEq
open Menue

def ind (a b : Menue) : ℕ := if a = b then 1 else 0

def ende : Menue → List Menue → Menue
  | s, [] => s
  | _, t :: xs => ende t xs

def zahl (a b : Menue) : Menue → List Menue → ℕ
  | _, [] => 0
  | s, t :: xs => ind a s * ind b t + zahl a b t xs

def laenge (xs : List Menue) := xs.length + 1
def anzahlA (s : Menue) (xs : List Menue) := (s :: xs).count A

/-- Ausgehende Übergänge von A, eingehende Übergänge nach B und
Wechselbilanz. Die Folge besteht aus s und dem Rest xs. -/
theorem bilanz (s : Menue) (xs : List Menue) :
    anzahlA s xs = zahl A A s xs + zahl A B s xs + ind A (ende s xs) ∧
    laenge xs = anzahlA s xs + zahl A B s xs + zahl B B s xs + ind B s ∧
    zahl A B s xs + ind B s = zahl B A s xs + ind B (ende s xs) := by
  induction xs generalizing s with
  | nil => cases s <;> decide
  | cons t xs ih =>
    specialize ih t
    cases e : ende t xs <;> cases s <;> cases t <;>
      simp [anzahlA, laenge, zahl, ende, ind, e] at ih ⊢ <;> omega

structure Punkt where
  α : ℚ
  ρ : ℚ
  t : ℚ

def normiert (s : Menue) (xs : List Menue) : Punkt :=
  ⟨anzahlA s xs / (laenge xs : ℚ), zahl A B s xs / (laenge xs : ℚ), 1 / (laenge xs : ℚ)⟩

def prisma (p : Punkt) : Prop :=
  0 ≤ p.α ∧ p.α ≤ 1 ∧ 0 ≤ p.ρ ∧ p.ρ ≤ min p.α (1-p.α) ∧ 0 ≤ p.t ∧ p.t ≤ 1/65

theorem gebiet (s : Menue) (xs : List Menue) (h : 65 ≤ laenge xs) :
    prisma (normiert s xs) := by
  obtain ⟨ha,hb,_⟩ := bilanz s xs
  have hl : (65 : ℚ) ≤ laenge xs := by exact_mod_cast h
  have hp : (0 : ℚ) < laenge xs := by linarith
  have h₁ : (anzahlA s xs : ℚ) ≤ laenge xs := by exact_mod_cast (show anzahlA s xs ≤ laenge xs by omega)
  have h₂ : (zahl A B s xs : ℚ) ≤ anzahlA s xs := by
    exact_mod_cast (show zahl A B s xs ≤ anzahlA s xs by omega)
  have h₃ : (zahl A B s xs : ℚ) + anzahlA s xs ≤ laenge xs := by
    exact_mod_cast (show zahl A B s xs + anzahlA s xs ≤ laenge xs by omega)
  refine ⟨by simp only [normiert]; positivity, (div_le_one hp).mpr h₁,
    by simp only [normiert]; positivity, le_min (div_le_div_of_nonneg_right h₂ hp.le) ?_,
    by simp only [normiert]; positivity, one_div_le_one_div_of_le (by norm_num) hl⟩
  rw [le_sub_iff_add_le]
  simpa only [normiert, ← add_div] using (div_le_one hp).mpr h₃

/-- Die vier normierten Übergangszahlen. Die Startanteile sind
t · ind A s und t · ind B s. -/
theorem anteile (s : Menue) (xs : List Menue) :
    let p := normiert s xs
    let e := ende s xs
    let d := (ind B e : ℚ) - ind B s
    p.t * zahl A A s xs = p.α - p.ρ - p.t * ind A e ∧
    p.t * zahl A B s xs = p.ρ ∧
    p.t * zahl B A s xs = p.ρ - d * p.t ∧
    p.t * zahl B B s xs = 1 - p.α - p.ρ - p.t * ind B s := by
  obtain ⟨ha,hb,hc⟩ := bilanz s xs
  have hl : (laenge xs : ℚ) ≠ 0 := by
    unfold laenge
    positivity
  have aa : (anzahlA s xs : ℚ) = zahl A A s xs + (zahl A B s xs : ℚ) + ind A (ende s xs) := by
    exact_mod_cast ha
  have bb : (laenge xs : ℚ) = anzahlA s xs + (zahl A B s xs : ℚ) + zahl B B s xs + ind B s := by
    exact_mod_cast hb
  have ab : (zahl A B s xs : ℚ) + ind B s = zahl B A s xs + (ind B (ende s xs) : ℚ) := by
    exact_mod_cast hc
  simp only [normiert]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> linarith

/-- Jede Hälfte hat drei Ecken bei t = 0 und drei bei t = 1/65.
Für α = 1/2 sind beide Darstellungen zulässig. -/
def haelfte (p : Punkt) (s : ℚ) := (s = 0 ∧ p.α ≤ 1/2) ∨ (s = 1 ∧ 1/2 ≤ p.α)

theorem abdeckung (p : Punkt) : haelfte p 0 ∨ haelfte p 1 := by
  rcases le_total p.α (1/2) with h | h
  · exact Or.inl (Or.inl ⟨rfl,h⟩)
  · exact Or.inr (Or.inr ⟨rfl,h⟩)

def ecke (s : ℚ) : Fin 6 → Punkt :=
  ![⟨s,0,0⟩, ⟨1/2,1/2,0⟩, ⟨1/2,0,0⟩,
    ⟨s,0,1/65⟩, ⟨1/2,1/2,1/65⟩, ⟨1/2,0,1/65⟩]

def gewicht (p : Punkt) : Fin 6 → ℚ :=
  let u := min p.α (1-p.α)
  let v := 65*p.t
  ![(1-2*u)*(1-v), 2*p.ρ*(1-v), 2*(u-p.ρ)*(1-v),
    (1-2*u)*v, 2*p.ρ*v, 2*(u-p.ρ)*v]

theorem nichtnegativ (p : Punkt) (h : prisma p) (i : Fin 6) : 0 ≤ gewicht p i := by
  obtain ⟨_,_,hr,hu,ht,ht'⟩ := h
  have a : 0 ≤ 1-2*min p.α (1-p.α) := by
    linarith [min_le_left p.α (1-p.α), min_le_right p.α (1-p.α)]
  have b := sub_nonneg.mpr hu
  have c : 0 ≤ 1-65*p.t := by linarith
  fin_cases i <;> simp [gewicht] <;> positivity

theorem normierung (p : Punkt) : ∑ i, gewicht p i = 1 := by
  simp [Fin.sum_univ_succ, gewicht]
  ring

def affin (f : Punkt → ℚ) : Prop :=
  ∃ a b c d : ℚ, ∀ p, f p = a + b*p.α + c*p.ρ + d*p.t

theorem mischung (p : Punkt) (s : ℚ) (hs : haelfte p s) (f : Punkt → ℚ) (hf : affin f) :
    f p = ∑ i, gewicht p i * f (ecke s i) := by
  obtain ⟨a,b,c,d,h⟩ := hf
  simp only [h, Fin.sum_univ_succ, gewicht, ecke, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rcases hs with ⟨rfl,h₀⟩ | ⟨rfl,h₁⟩
  · rw [min_eq_left (show p.α ≤ 1-p.α by linarith)]
    ring
  · rw [min_eq_right (show 1-p.α ≤ p.α by linarith)]
    ring

/-- Ein beliebiger skalarer Beitrag zu n, X, Z oder P. Die Vorgeschichte
erhält denselben Faktor t wie die einmaligen Startblöcke. -/
structure Summen where
  vor : ℚ
  start : Menue → ℚ
  block : Menue → Menue → ℚ

def beitrag (m : Summen) (s e : Menue) (p : Punkt) : ℚ :=
  p.t*m.vor + p.t*ind A s*m.start A + p.t*ind B s*m.start B +
    (p.α-p.ρ-p.t*ind A e)*m.block A A + p.ρ*m.block A B +
    (p.ρ-((ind B e : ℚ)-ind B s)*p.t)*m.block B A +
    (1-p.α-p.ρ-p.t*ind B s)*m.block B B

theorem beitrag_affin (m : Summen) (s e : Menue) : affin (beitrag m s e) := by
  refine ⟨m.block B B, m.block A A - m.block B B,
    -m.block A A + m.block A B + m.block B A - m.block B B,
    m.vor + ind A s*m.start A + ind B s*m.start B - ind A e*m.block A A -
      ((ind B e : ℚ)-ind B s)*m.block B A - ind B s*m.block B B, ?_⟩
  intro p
  unfold beitrag
  ring

def gesamt (m : Summen) (s : Menue) (xs : List Menue) : ℚ :=
  m.vor + m.start s + zahl A A s xs*m.block A A + zahl A B s xs*m.block A B +
    zahl B A s xs*m.block B A + zahl B B s xs*m.block B B

theorem skaliert (m : Summen) (s : Menue) (xs : List Menue) :
    (normiert s xs).t * gesamt m s xs = beitrag m s (ende s xs) (normiert s xs) := by
  obtain ⟨ha,hb,hc,hd⟩ := anteile s xs
  have start : (ind A s : ℚ)*m.start A + ind B s*m.start B = m.start s := by
    cases s <;> simp [ind]
  unfold beitrag gesamt
  rw [← ha, ← hc, ← hd, ← hb, ← start]
  ring

/-- Für jede Folge ab 65 Blöcken gibt es eine gemeinsame Darstellung
aller normierten Summen mit sechs nichtnegativen Gewichten. -/
theorem darstellung (s : Menue) (xs : List Menue) (h : 65 ≤ laenge xs) :
    let p := normiert s xs
    0 < p.t ∧ (∀ i, 0 ≤ gewicht p i) ∧ (∑ i, gewicht p i = 1) ∧
      ∃ r : ℚ, (r = 0 ∨ r = 1) ∧ ∀ m : Summen,
        p.t * gesamt m s xs = ∑ i, gewicht p i * beitrag m s (ende s xs) (ecke r i) := by
  dsimp only
  refine ⟨?_, nichtnegativ _ (gebiet s xs h), normierung _, ?_⟩
  · simp only [normiert, laenge]
    positivity
  · rcases abdeckung (normiert s xs) with links | rechts
    · exact ⟨0, Or.inl rfl, fun m =>
        (skaliert m s xs).trans (mischung _ _ links _ (beitrag_affin _ _ _))⟩
    · exact ⟨1, Or.inr rfl, fun m =>
        (skaliert m s xs).trans (mischung _ _ rechts _ (beitrag_affin _ _ _))⟩

end Research.PanelDomain
