import Mathlib

/-!
H273 · Konkurrenz bei der Ergänzung einer optisch fehlenden Variante.

Die Zähler betreffen die letzte Welle an den exklusiven Kontakten eines
Felds. Die Mengen bestätigter Kontakte und der optische Befund bleiben
fest. Eine Unterbrechung rekurrenter Ausgänge muss die Zähler nicht
monoton senken. Die Ausfallsätze setzen diese zusätzliche Annahme voraus.
Sie beschreiben die Freigabe am Feld vor Relais und Motorentscheidung.
-/
namespace Research.RetinalCompetition

def stark (a n : ℕ) : Prop := 0 < n ∧ 3 * n ≤ 4 * a

def schwach (a n : ℕ) : Prop := 4 * a ≤ n

theorem getrennt {a n : ℕ} (h : stark a n) : ¬ schwach a n := by
  unfold stark at h
  unfold schwach
  omega

theorem leere_bank : ¬ stark 0 0 ∧ schwach 0 0 := by
  simp [stark, schwach]

variable {V : Type}

/-- In H272 musste genau eine starke Variante vorliegen und es durfte
keinen direkten optischen Treffer in diesem Feld geben. -/
def bisher (besetzt : Prop) (a n : V → ℕ) (v : V) : Prop :=
  ¬ besetzt ∧ stark (a v) (n v) ∧ ∀ u, stark (a u) (n u) → u = v

def frei (besetzt : Prop) (a n : V → ℕ) (v : V) : Prop :=
  bisher besetzt a n v ∧ ∀ u, u ≠ v → schwach (a u) (n u)

/-- Der zusätzliche Vergleich schließt schon für sich jeden zweiten
starken Kandidaten aus. Kontakte anderer Felder kommen hier nicht vor. -/
theorem kriterium {p : Prop} {a n : V → ℕ} {v : V} :
    frei p a n v ↔ ¬ p ∧ stark (a v) (n v) ∧ ∀ u, u ≠ v → schwach (a u) (n u) := by
  constructor
  · exact fun h => ⟨h.1.1, h.1.2.1, h.2⟩
  · rintro ⟨hp, hv, rest⟩
    refine ⟨⟨hp, hv, ?_⟩, rest⟩
    intro u hu
    by_contra ungleich
    exact getrennt hu (rest u ungleich)

theorem eindeutig {p : Prop} {a n : V → ℕ} {v w : V}
    (hv : frei p a n v) (hw : frei p a n w) : v = w :=
  hw.1.2.2 v hv.1.2.1

/-- Ein bisher zulässiger Kandidat scheidet genau durch mindestens
einen Mitbewerber im offenen Zwischenbereich aus. -/
theorem neue_sperre {p : Prop} {a n : V → ℕ} {v : V}
    (alt : bisher p a n v) (gültig : ∀ u, a u ≤ n u) :
    ¬ frei p a n v ↔ ∃ u, u ≠ v ∧ n u < 4 * a u ∧ 4 * a u < 3 * n u := by
  constructor
  · intro hn
    have h : ¬ ∀ u, u ≠ v → schwach (a u) (n u) := fun h => hn ⟨alt,h⟩
    unfold schwach at h
    push Not at h
    obtain ⟨u, hne, hmehr⟩ := h
    have hle := gültig u
    refine ⟨u,hne,hmehr,?_⟩
    by_contra h3
    exact hne (alt.2.2 u ⟨by omega,by omega⟩)
  · rintro ⟨u,hne,hmehr,_⟩ h
    exact (not_le_of_gt hmehr) (h.2 u hne)

/-- Die natürliche Subtraktion im Bedarf setzt negative Werte auf null.
Die Mindestverluste sind für jeden Konkurrenten einzeln zu erfüllen.
Die übrigen Zähler dürfen nur abnehmen. -/
theorem nach_ausfall {p : Prop} {a n k : V → ℕ} {v : V}
    (hk : ∀ u, k u ≤ a u) :
    frei p (fun u => a u - k u) n v ↔
      ¬ p ∧ stark (a v) (n v) ∧ k v ≤ (4 * a v - 3 * n v) / 4 ∧
      ∀ u, u ≠ v → a u - n u / 4 ≤ k u := by
  rw [kriterium]
  unfold stark schwach
  have hv := hk v
  constructor
  · rintro ⟨hp, ⟨hn,ha⟩,rest⟩
    refine ⟨hp,⟨hn,by omega⟩,by omega,?_⟩
    intro u hne
    have := rest u hne
    omega
  · rintro ⟨hp, ⟨hn,ha⟩,hkv,rest⟩
    refine ⟨hp,⟨hn,by omega⟩,?_⟩
    intro u hne
    have := rest u hne
    omega

/-- Exakt dann entsteht eine neue Freigabe durch sinkende Zähler.
Mindestens eine Konkurrenz lag zuvor über einem Viertel. -/
theorem entsperrt {p : Prop} {a n k : V → ℕ} {v : V}
    (hk : ∀ u, k u ≤ a u) :
    (¬ frei p a n v ∧ frei p (fun u => a u - k u) n v) ↔
      ¬ p ∧ stark (a v) (n v) ∧ k v ≤ (4 * a v - 3 * n v) / 4 ∧
      (∀ u, u ≠ v → a u - n u / 4 ≤ k u) ∧ ∃ u, u ≠ v ∧ n u < 4 * a u := by
  rw [nach_ausfall hk]
  constructor
  · rintro ⟨hn,hp,hv,hk',rest⟩
    refine ⟨hp,hv,hk',rest,?_⟩
    by_contra! h
    exact hn (kriterium.mpr ⟨hp,hv,h⟩)
  · rintro ⟨hp,hv,hk',rest,u,hne,hmehr⟩
    exact ⟨fun h => (not_le_of_gt hmehr) (h.2 u hne),hp,hv,hk',rest⟩

/-- Bei bereits freiem Kandidaten können zusätzliche Ausfälle der
Konkurrenz die Entscheidung nicht mehr verhindern. -/
theorem erhalt {p : Prop} {a n k : V → ℕ} {v : V}
    (hk : ∀ u, k u ≤ a u) (alt : frei p a n v) :
    frei p (fun u => a u - k u) n v ↔ k v ≤ (4 * a v - 3 * n v) / 4 := by
  rw [nach_ausfall hk]
  refine ⟨fun h => h.2.2.1, fun h => ⟨alt.1.1,alt.1.2.1,h,?_⟩⟩
  intro u hne
  have hw := alt.2 u hne
  unfold schwach at hw
  omega

section Beispiel

def paar (x y : ℕ) (v : Bool) := if v then y else x

/-- H272-Zähler in der angegebenen Reihenfolge. Der zweite Kandidat
war allein stark. In H273 scheitert er am ersten. -/
theorem frueh :
    bisher False (paar 10 53) (paar 19 55) true ∧
    ∀ v, ¬ frei False (paar 10 53) (paar 19 55) v := by
  simp [frei,bisher,stark,schwach,Bool.forall_bool,paar]

/-- Beim zweiten Zahlenpaar ist der erste Kandidat zulässig. -/
theorem passend : frei False (paar 19 7) (paar 19 55) false := by
  simp [frei,bisher,stark,schwach,Bool.forall_bool,paar]

/-- Sensitivität des frühen Beispiels. Die erste Bank muss mindestens
sechs aktive Beiträge verlieren, die zweite verträgt höchstens elf.
Das sind Zählergrenzen, keine Anzahl zu kappender Ausgangskontakte. -/
theorem frueh_entsperrt (k l : ℕ) :
    frei False (paar (10-k) (53-l)) (paar 19 55) true ↔ 6 ≤ k ∧ l ≤ 11 := by
  rw [kriterium]
  simp [stark,schwach,paar]
  omega

end Beispiel
end Research.RetinalCompetition
