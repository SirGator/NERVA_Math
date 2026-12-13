import Mathlib

/-!
Strukturelle Voraussetzungen für Untersuchungen zur Regionenbildung.
Die Nummerierung des Zyklus darf beliebig permutiert sein. Zufälligkeit
ist keine Beweisannahme. Die Gruppenbezeichnung wird nur zur Analyse
festgehalten. Sie ist kein Eingang der Ersetzungsregel.
-/
namespace Research.Regionalization

variable {n : ℕ}
abbrev Netz (n : ℕ) := Fin n → Finset (Fin n)

def ort (p : Equiv.Perm (Fin n)) (hn : 0 < n) (k : ℕ) : Fin n :=
  p ⟨k % n,Nat.mod_lt _ hn⟩

def kante (s : Netz n) (x y : Fin n) := x ∈ s y

def ring (p : Equiv.Perm (Fin n)) (hn : 0 < n) (s : Netz n) :=
  ∀ k, kante s (ort p hn k) (ort p hn (k+1))

def budget (s : Netz n) := ∀ y, (s y).card = 8 ∧ y ∉ s y

def umfang (s : Netz n) := ∑ y, (s y).card

/-- Im gerichteten Graphen ohne Selbstkontakte ist acht nur ab neun
Zellen möglich und ab zehn Zellen echt sparsamer als volle Kopplung. -/
theorem kosten {s : Netz n} (hs : budget s) (hn : 0 < n) :
    9 ≤ n ∧ umfang s = n*8 ∧
    umfang (fun y : Fin n => Finset.univ.erase y) = n*(n-1) ∧
    (umfang s < n*(n-1) ↔ 9 < n) := by
  let x : Fin n := ⟨0,hn⟩
  have size := Finset.card_le_univ (insert x (s x))
  rw [Finset.card_insert_of_notMem (hs x).2,(hs x).1,Fintype.card_fin] at size
  have total : umfang s = n*8 := by
    simp [umfang, fun y => (hs y).1]
  refine ⟨by omega,total,?_,?_⟩
  · simp [umfang,Finset.card_erase_of_mem]
  · rw [total, Nat.mul_lt_mul_left hn]
    omega

theorem erreichbar {s : Netz n} {p : Equiv.Perm (Fin n)} {hn : 0 < n}
    (hr : ring p hn s) (x y : Fin n) : Relation.ReflTransGen (kante s) x y := by
  have weg (i j : ℕ) (h : i ≤ j) :
      Relation.ReflTransGen (kante s) (ort p hn i) (ort p hn j) := by
    induction j, h using Nat.le_induction with
    | base => exact .refl
    | succ k _ ih => exact ih.tail (hr k)
  have ord (v : Fin n) : ort p hn (p.symm v).val = v := by
    simp [ort,Nat.mod_eq_of_lt (p.symm v).isLt]
  have ziel : ort p hn ((p.symm y).val+n) = y := by
    simpa [ort] using ord y
  have h := weg (p.symm x).val ((p.symm y).val+n) (by omega)
  rwa [ord,ziel] at h

/-- Erreichbarkeit erzwingt bei jedem nichttrivialen Schnitt mindestens
einen Übergang. Der umgekehrte Übergang folgt durch Vertauschen der Enden. -/
theorem bruecke {s : Netz n} {p : Equiv.Perm (Fin n)} {hn : 0 < n}
    (hr : ring p hn s) (U : Set (Fin n)) {x y : Fin n} (hx : x ∈ U) (hy : y ∉ U) :
    ∃ a ∈ U, ∃ b ∉ U, kante s a b := by
  by_contra! h
  apply hy
  clear hy
  induction erreichbar hr x y with
  | refl => exact hx
  | tail _ step ih => exact by_contradiction fun hb => h _ ih _ hb step

section Austausch

/-- Ein Ziel, ein alter und ein neuer Eingang. Die Marge ist nichtnegativ.
Ein Tausch ist nur an einem ungeschützten Platz zulässig. -/
structure Angebot (n : ℕ) where
  ziel : Fin n
  alt : Fin n
  neu : Fin n
  wert : Fin n → ℤ
  marge : ℕ

variable {p : Equiv.Perm (Fin n)} {hn : 0 < n}

def erlaubt (p : Equiv.Perm (Fin n)) (hn : 0 < n) (s : Netz n) (a : Angebot n) :=
  a.alt ∈ s a.ziel ∧ a.neu ∉ s a.ziel ∧ a.neu ≠ a.ziel ∧
  (∀ k, ort p hn (k+1) = a.ziel → ort p hn k ≠ a.alt)

def tausche (s : Netz n) (a : Angebot n) : Netz n :=
  if a.wert a.alt + a.marge < a.wert a.neu then
    Function.update s a.ziel (insert a.neu ((s a.ziel).erase a.alt))
  else s

theorem veraenderung {s : Netz n} {a : Angebot n} (h : erlaubt p hn s a) :
    tausche s a ≠ s ↔ a.wert a.alt + a.marge < a.wert a.neu := by
  unfold tausche
  split
  · rename_i hlt
    refine iff_of_true (fun eq => h.2.1 ?_) hlt
    rw [← eq,Function.update_self]
    exact Finset.mem_insert_self _ _
  · simp_all

theorem erhalt {s : Netz n} {a : Angebot n} (h : erlaubt p hn s a)
    (hs : budget s) (hr : ring p hn s) :
    budget (tausche s a) ∧ ring p hn (tausche s a) := by
  obtain ⟨halt,hneu,hselbst,schutz⟩ := h
  unfold tausche
  split
  · constructor
    · intro y
      by_cases ey : y = a.ziel
      · subst y
        rw [Function.update_self]
        have hn' : a.neu ∉ (s a.ziel).erase a.alt :=
          fun hm => hneu (Finset.mem_of_mem_erase hm)
        rw [Finset.card_insert_of_notMem hn',Finset.card_erase_of_mem halt,(hs a.ziel).1]
        simp [Ne.symm hselbst,(hs a.ziel).2]
      · rw [Function.update_of_ne ey]
        exact hs y
    · intro k
      have step := hr k
      unfold kante at step ⊢
      by_cases eq : ort p hn (k+1) = a.ziel
      · rw [eq] at step ⊢
        rw [Function.update_self]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨schutz k eq,step⟩)
      · rw [Function.update_of_ne eq]
        exact step
  · exact ⟨hs,hr⟩

/- Eine Auswertung an festen Gruppen. Ein vorher gemessener starker
Innenkontakt kann nicht durch einen Außenkontakt ersetzt werden, wenn
der neue Wert höchstens die Marge über dem alten liegt. Die Ersetzung
innerhalb einer Gruppe bleibt frei. -/
variable {R : Type} [DecidableEq R] (gruppe : Fin n → R)

def innen (s : Netz n) (y : Fin n) :=
  ((s y).filter fun x => gruppe x = gruppe y).card

def abstand (a : Angebot n) :=
  gruppe a.alt = gruppe a.ziel → gruppe a.neu ≠ gruppe a.ziel →
    a.wert a.neu ≤ a.wert a.alt + a.marge

theorem stabil {s : Netz n} {a : Angebot n}
    (h : erlaubt p hn s a) (ha : abstand gruppe a) (y : Fin n) :
    innen gruppe s y ≤ innen gruppe (tausche s a) y := by
  unfold innen tausche
  split
  · rename_i hlt
    by_cases ey : y = a.ziel
    · subst y
      rw [Function.update_self]
      by_cases alt : gruppe a.alt = gruppe a.ziel
      · have neu : gruppe a.neu = gruppe a.ziel :=
          by_contradiction fun hn' => (ha alt hn').not_gt hlt
        have hold : a.alt ∈ (s a.ziel).filter (fun x => gruppe x = gruppe a.ziel) :=
          Finset.mem_filter.mpr ⟨h.1,alt⟩
        simp only [Finset.filter_insert,neu,↓reduceIte,Finset.filter_erase]
        rw [Finset.card_insert_of_notMem,Finset.card_erase_of_mem hold]
        · omega
        · exact fun hm => h.2.1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).1
      · apply Finset.card_le_card
        intro i hi
        obtain ⟨him,hig⟩ := Finset.mem_filter.mp hi
        have hne : i ≠ a.alt := fun eq => alt (eq ▸ hig)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne,him⟩),hig⟩
    · rw [Function.update_of_ne ey]
  · exact le_rfl

/-- Für das Ziel ist die Bedingung auch notwendig. Ein erfolgreicher
Tausch von innen nach außen kostet genau einen Eingang derselben Gruppe. -/
theorem verlust {s : Netz n} {a : Angebot n}
    (h : erlaubt p hn s a) (ha : ¬ abstand gruppe a) :
    innen gruppe (tausche s a) a.ziel + 1 = innen gruppe s a.ziel := by
  unfold abstand at ha
  push Not at ha
  obtain ⟨alt,neu,hwert⟩ := ha
  have hold : a.alt ∈ (s a.ziel).filter (fun x => gruppe x = gruppe a.ziel) :=
    Finset.mem_filter.mpr ⟨h.1,alt⟩
  unfold innen tausche
  split
  · simp only [Function.update_self,Finset.filter_insert,neu,↓reduceIte,Finset.filter_erase]
    exact Finset.card_erase_add_one hold
  · contradiction

theorem genau_dann {s : Netz n} {a : Angebot n} (h : erlaubt p hn s a) :
    innen gruppe s a.ziel ≤ innen gruppe (tausche s a) a.ziel ↔ abstand gruppe a := by
  refine ⟨fun hle => ?_, fun ha => stabil gruppe h ha a.ziel⟩
  by_contra ha
  have := verlust gruppe h ha
  omega

def schritt (p : Equiv.Perm (Fin n)) (hn : 0 < n) (s t : Netz n) :=
  ∃ a, erlaubt p hn s a ∧ abstand gruppe a ∧ t = tausche s a

/-- Beliebig viele zulässige Angebote unter derselben Gruppenbedingung.
Die lokalen Bewertungen dürfen sich zwischen den Schritten ändern. -/
theorem verlauf {s t : Netz n} (hs : budget s) (hr : ring p hn s)
    (h : Relation.ReflTransGen (schritt gruppe p hn) s t) :
    budget t ∧ ring p hn t ∧ ∀ y, innen gruppe s y ≤ innen gruppe t y := by
  induction h with
  | refl => exact ⟨hs,hr,fun _ => le_rfl⟩
  | tail _ h ih =>
    obtain ⟨a,ok,ha,rfl⟩ := h
    obtain ⟨hb,hk⟩ := erhalt ok ih.1 ih.2.1
    exact ⟨hb,hk,fun y => (ih.2.2 y).trans (stabil gruppe ok ha y)⟩

end Austausch

/-- Kontrastmodell ohne Spezialisierung. Jede Zelle erhält denselben
äußeren Reiz und summiert ihre gleich gewichteten Eingänge. Gemeinsame
Anfangswerte erhalten identische Aktivität in jeder Gruppe, sogar unter
zeitlich veränderlicher Verdrahtung mit festem Eingangsbudget. -/
def zustand (s : ℕ → Netz n) (reiz : ℕ → ℤ) (start : ℤ) : ℕ → Fin n → ℤ
  | 0, _ => start
  | t+1, y => reiz t + ∑ x ∈ s t y, zustand s reiz start t x

theorem synchron (s : ℕ → Netz n) (reiz : ℕ → ℤ) (start : ℤ)
    (hs : ∀ t, budget (s t)) (t : ℕ) :
    ∃ z, ∀ y, zustand s reiz start t y = z := by
  induction t with
  | zero => exact ⟨start,fun _ => rfl⟩
  | succ t ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨reiz t + 8*z,fun y => by simp [zustand,hz,(hs t y).1]⟩

namespace Beispiel

/- Zwei vorgegebene Gruppen zu je acht Zellen veranschaulichen nur die
logische Grenze. Der Aufbau ist kein Vorschlag zur Initialisierung. -/

def block (v : Fin 16) := v.val / 8

def zwei : Netz 16 := fun y =>
  let aussen : Fin 16 := if y = 0 then 15 else if y = 8 then 7 else y+8
  insert aussen (Finset.univ.filter fun x => x ≠ y ∧ block x = block y)

theorem sieben : budget zwei ∧ ∀ y, innen block zwei y = 7 := by
  constructor <;> intro y <;> fin_cases y <;> decide

theorem verbunden : ring (Equiv.refl _) (by decide : 0 < 16) zwei := by
  have schritt16 (v : Fin 16) : v ∈ zwei ⟨(v.val+1)%16,by omega⟩ := by
    fin_cases v <;> decide
  intro i
  have h := schritt16 ⟨i%16,by omega⟩
  change (⟨i%16,_⟩ : Fin 16) ∈ zwei ⟨(i+1)%16,_⟩
  change (⟨i%16,_⟩ : Fin 16) ∈ zwei ⟨(i%16+1)%16,_⟩ at h
  have eq : (i%16+1)%16 = (i+1)%16 := by omega
  exact (show (⟨(i%16+1)%16,by omega⟩ : Fin 16) = ⟨(i+1)%16,by omega⟩
         from Fin.ext eq) ▸ h

theorem keine_trennung (reiz : ℕ → ℤ) (start : ℤ) (t : ℕ) :
    block 0 ≠ block 8 ∧
    zustand (fun _ => zwei) reiz start t 0 = zustand (fun _ => zwei) reiz start t 8 := by
  obtain ⟨z,hz⟩ := synchron (fun _ => zwei) reiz start (fun _ => sieben.1) t
  exact ⟨by decide,(hz 0).trans (hz 8).symm⟩

end Beispiel
end Research.Regionalization
