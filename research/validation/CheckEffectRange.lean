import Mathlib

/-!
H215. Lokale optische Auslese an festgehaltenen Kontakten ohne
Kopieabzug. n zählt die aktiven Merkmale. d i zählt die Elemente der
symmetrischen Differenz zwischen der Eingabe und der Leitungsmenge
der Zelle i. Beide Stufen verwenden dieselben Werte n und d.

Die Tabellen sind externe Messannahmen. Lean prüft die Schlüsse aus
diesen Zahlen. Die Rechnung gibt keine Tasten aus und sagt weder die
Motorwahl noch das Verhalten nach weiteren Lernschritten voraus.
-/
namespace Research.EffectRange
open Finset
open scoped symmDiff

def antrieb (n k r : ℕ) : ℤ := (n : ℤ) - (k : ℤ) * (r : ℤ)

theorem schwelle (n k r : ℕ) : 8 ≤ antrieb n k r ↔ 8 + k*r ≤ n := by
  rw [antrieb, ← Nat.cast_mul]
  omega

variable {I : Type} [Fintype I] [DecidableEq I]

def feuer (n : ℕ) (d : I → ℕ) (k : ℕ) : Finset I :=
  univ.filter fun i => 8 + k*d i ≤ n

def dual (n : ℕ) (d : I → ℕ) : Finset I :=
  if feuer n d 16 = ∅ then feuer n d 4 else feuer n d 16

omit [DecidableEq I] in
theorem optik {J : Type} [DecidableEq J] (X : Finset J) (L : I → Finset J)
    (i : I) (k : ℕ) :
    i ∈ feuer X.card (fun j => (X ∆ L j).card) k ↔
      8 ≤ antrieb X.card k (X ∆ L i).card := by
  simp [feuer, schwelle]

theorem erhaltung (n : ℕ) (d : I → ℕ) (h : (feuer n d 16).Nonempty) :
    dual n d = feuer n d 16 := ite_eq_right h.ne_empty

theorem einschluss (n : ℕ) (d : I → ℕ) :
    feuer n d 16 ⊆ dual n d ∧ dual n d ⊆ feuer n d 4 := by
  have sub : feuer n d 16 ⊆ feuer n d 4 := by
    intro i hi
    simp [feuer] at hi ⊢
    omega
  unfold dual
  split
  · exact ⟨sub,Subset.rfl⟩
  · exact ⟨Subset.rfl,sub⟩

/-- Selbst eine strenge Mehrfachantwort bleibt genau erhalten.
Ein zuvor korrektes Ergebnis geht nur bei verlangter Stille verloren. -/
theorem verlust (n : ℕ) (d : I → ℕ) (ziel : Finset I) (h : feuer n d 16 = ziel) :
    dual n d ≠ ziel ↔ ziel = ∅ ∧ (feuer n d 4).Nonempty := by
  by_cases hz : ziel = ∅
  · simp [dual, h, hz, nonempty_iff_ne_empty]
  · simp [dual, h, hz]

/-- Kein Vorzug für eine Zielzelle ist Teil der Auslese. Zur externen
Prüfung genügt die kleinste Distanz unter allen übrigen Zellen. -/
def fremd (d : I → ℕ) (ziel : I) (m : ℕ) :=
  (∀ i, i ≠ ziel → m ≤ d i) ∧ ∃ i, i ≠ ziel ∧ d i = m

theorem einzeln (n k : ℕ) (d : I → ℕ) (ziel : I) (m : ℕ) (h : fremd d ziel m) :
    feuer n d k = {ziel} ↔ 8 + k*d ziel ≤ n ∧ n < 8 + k*m := by
  obtain ⟨hl,j,hj,hmin⟩ := h
  constructor
  · intro e
    have a : ziel ∈ feuer n d k := e.symm ▸ mem_singleton_self ziel
    have b : j ∉ feuer n d k := by rw [e]; simpa using hj
    simp [feuer, hmin] at a b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    ext i
    by_cases hi : i = ziel
    · simp [feuer, hi, a]
    · have h₀ := Nat.mul_le_mul_left k (hl i hi)
      simp [feuer, hi]
      omega

theorem stille (n k : ℕ) (d : I → ℕ) (ziel : I) (m : ℕ) (h : fremd d ziel m) :
    feuer n d k = ∅ ↔ n < 8 + k*d ziel ∧ n < 8 + k*m := by
  obtain ⟨hl,j,_,hmin⟩ := h
  constructor
  · intro e
    have a : ziel ∉ feuer n d k := by simp [e]
    have b : j ∉ feuer n d k := by simp [e]
    simp [feuer, hmin] at a b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    ext i
    by_cases hi : i = ziel
    · simp [feuer, hi, a]
    · have h₀ := Nat.mul_le_mul_left k (hl i hi)
      simp [feuer]
      omega

def zertifikat (n r m : ℕ) :=
  (8 + 16*r ≤ n ∧ n < 8 + 16*m) ∨
  (n < 8 + 16*r ∧ 8 + 4*r ≤ n ∧ n < 8 + 4*m)

theorem genau (n : ℕ) (d : I → ℕ) (ziel : I) (m : ℕ) (h : fremd d ziel m) :
    dual n d = {ziel} ↔ zertifikat n (d ziel) m := by
  by_cases hz : feuer n d 16 = ∅
  · rw [dual, ite_eq_left hz, einzeln _ _ _ _ _ h, zertifikat]
    rw [stille n 16 d ziel m h] at hz
    omega
  · rw [dual, ite_eq_right hz, einzeln _ _ _ _ _ h, zertifikat]
    rw [stille n 16 d ziel m h] at hz
    omega

/-!
H211 train/states/clean-1.nvm nach acht weiteren Übungen, Takt 29232.
Der SHA-256 der Datei lautet
5c7ecfc5a59d63a3bc43a268618385d68967fb5b2318567b50a8515aab3fd46d.
Jede Zeile enthält die Merkmalszahl, die Zieldistanz und das Minimum
der 28 fremden Distanzen. Die ersten sieben Zeilen folgen den
Vorführungen von ls und pwd einschließlich der jeweiligen Ausgabe.
Alle vier Vorführungen pro Befehl ergeben dieselben Werte. Die
H136-Reihe folgt dem Alphabet und umfasst vier identische Muster je
Buchstabe. Die Zuordnung der Zahlen zu Bildern wird extern geprüft.
-/

def terminal : List (ℕ × ℕ × ℕ) :=
  [(78,0,20), (97,0,24), (247,49,185),
   (106,0,25), (105,0,35), (111,0,41), (222,18,172)]

def buchstaben : List (ℕ × ℕ × ℕ) :=
  [(111,0,30), (107,0,25), (89,0,21), (111,0,41), (105,0,37), (84,0,27),
   (124,0,38), (82,0,7), (76,0,20), (89,0,37), (93,0,35), (78,0,20),
   (91,0,24), (81,0,7), (98,0,37), (106,0,25), (104,0,38), (84,0,25),
   (97,0,24), (80,0,22), (81,0,31), (88,0,32), (105,0,35), (103,0,45),
   (100,0,32), (88,0,30)]

theorem alle : ∀ t ∈ terminal ++ buchstaben, zertifikat t.1 t.2.1 t.2.2 := by
  unfold zertifikat
  decide

theorem messung (n : ℕ) (d : I → ℕ) (ziel : I) (m : ℕ) (h : fremd d ziel m)
    (wert : (n,d ziel,m) ∈ terminal ++ buchstaben) : dual n d = {ziel} :=
  (genau n d ziel m h).mpr (alle _ wert)

/-- Bereits p mit kleinster Fremddistanz 25 und Enter nach ls
begrenzen den gemeinsamen Faktor der sieben Terminalfälle auf vier. -/
theorem sieben (k : ℕ) :
    (∀ t ∈ terminal, 8 + k*t.2.1 ≤ t.1 ∧ t.1 < 8 + k*t.2.2) ↔ k = 4 := by
  constructor
  · intro h
    have enter := (h (247,49,185) (by decide)).1
    have p := (h (106,0,25) (by decide)).2
    dsimp only at enter p
    omega
  · rintro rfl
    decide

/-- Für das H136-Bild von n ist h mit Abstand sieben der nächste
Fremdkontakt. Beide Bedingungen sind auch für ganzzahlige Faktoren
ohne Vorzeichenbeschränkung unvereinbar. -/
theorem konflikt (k : ℤ) :
    (8 ≤ 247 - k*49 ↔ k ≤ 4) ∧ (81 - k*7 < 8 ↔ 11 ≤ k) ∧
      ¬ (8 ≤ 247 - k*49 ∧ 81 - k*7 < 8) := by
  omega

theorem kein_faktor : ¬ ∃ k : ℕ, ∀ t ∈ terminal ++ buchstaben,
    8 + k*t.2.1 ≤ t.1 ∧ t.1 < 8 + k*t.2.2 := by
  rintro ⟨k,h⟩
  have enter := (h (247,49,185) (by decide)).1
  have n := (h (81,0,7) (by decide)).2
  dsimp only at enter n
  omega

end Research.EffectRange
