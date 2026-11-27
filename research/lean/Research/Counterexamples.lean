/-
# NERVA Research — Gegenbeispiele

Dieses Modul enthält **explizite Systeme**, die einen Sollzustand *nicht*
erfüllen. Es ist der Ort, an dem widerlegte Hypothesen festgehalten werden
(SPEC §6.3, SPEC §9: „Negative Ergebnisse müssen genauso dokumentiert werden wie
positive Ergebnisse").

| System | widerlegt |
|---|---|
| `rigidSystem` | „irgendein System erfüllt G1/G2" |
| `brittleSystem` | „ein einmaliger Zustandswechsel ist bereits Gedächtnis" |
| `growingSystem` | „Stabilität ergibt sich von selbst" |
| `uniform_update_no_selectivity` | „eine gleichförmige Lernregel kann selektiv assoziieren" |

**Methodische Bedeutung.** Ein Gegenbeispiel ist hier *nicht* nur ein
Programmfehler, sondern ein **Beweis über eine Klasse von Systemen**: Die
Gegenbeispiele sind so gewählt, dass sie jeweils eine ganze Klasse
ausschließen (unbewegliche Systeme, Systeme ohne obere Schranke, gleichförmige
Regeln). Damit liefern sie *notwendige* Bedingungen, nicht nur Fehlermeldungen.

Siehe `research/counterexamples/README.md` und die Untersuchung `LR-0003`.
-/
import Research.Necessary

namespace Research

variable {Obs : Type}

/-! ## Ein unbewegliches System -/

/-- **Das unbewegliche System.** Ein einziger Zustand, der sich unter keinem
Reiz verändert; Antwort, Gedächtnis und Ausgabe sind konstant null.

Dieses System steht für die *entartete* Lösung: es erfüllt keine der
funktionalen Anforderungen, erfüllt aber alle formalen Rahmenbedingungen
(kein globaler Fehler, kein Label, lokale Schritte). -/
def rigidSystem (Obs : Type) (reading : Obs → ℝ) : System Obs where
  State := Unit
  initial := ()
  advance := fun _ _ => ()
  reading := reading
  respond := fun _ _ => 0
  memory := fun _ _ => 0
  readout := fun _ => 0

/-- **Das unbewegliche System hat keine Repräsentation.** -/
theorem rigid_not_G1 {Obs : Type} {reading : Obs → ℝ} {gap : ℝ} (hgap : 0 < gap) :
    ¬ G1 (rigidSystem Obs reading) gap := by
  rintro ⟨_, ⟨a, b, hab, ⟨st, _, hsep⟩⟩⟩
  have hcontra := hsep
  simp [rigidSystem] at hcontra
  linarith

/-- **Das unbewegliche System hat kein Gedächtnis.** -/
theorem rigid_not_G2 {Obs : Type} {reading : Obs → ℝ} {d : ℝ} (hd : 0 < d) :
    ¬ G2 (rigidSystem Obs reading) d := by
  rintro ⟨_, ⟨w⟩⟩
  have hcontra := w.changed
  simp [rigidSystem] at hcontra
  linarith

/-- **Das unbewegliche System ist stabil — aber das genügt nicht.**

G0 gilt für `B = 1`: alle beobachtbaren Größen sind null. Stabilität allein ist
also *kein* hinreichendes Merkmal funktionaler Leistungsfähigkeit.

*Erkenntnis:* Die Sollzustände G0–G7 sind nicht ineinander enthalten. G0 ist
eine *Randbedingung*, kein Ersatz für G1–G7. -/
theorem rigid_is_stable {Obs : Type} {reading : Obs → ℝ} :
    G0 (rigidSystem Obs reading) 1 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro st _
    simp [rigidSystem]
  · intro st _ k
    simp [rigidSystem]
  · intro st _ o
    simp [rigidSystem]

/-! ## Ein System ohne Persistenz -/

/-- **Das zerbrechliche System.** Der Zustand zählt die Schritte; ein
Gedächtniswert existiert nur nach *genau einem* Schritt und ist danach wieder
verschwunden.

Dieses System zeigt: ein *einmaliger* Zustandswechsel ist kein Gedächtnis. Die
Persistenz-Klausel von G2 ist das eigentliche Unterscheidungsmerkmal. -/
def brittleSystem (Obs : Type) : System Obs where
  State := ℕ
  initial := 0
  advance := fun st _ => st + 1
  reading := fun _ => 0
  respond := fun st _ => if st = 1 then 1 else 0
  memory := fun st _ => if st = 1 then 1 else 0
  readout := fun st => if st = 1 then 1 else 0

/-- Der Schrittzähler des zerbrechlichen Systems entspricht der Länge der
verarbeiteten Reizfolge. -/
-- Der Schrittzähler des zerbrechlichen Systems: jeder Schritt erhöht ihn um eins.
private theorem brittle_fold (st : ℕ) (e : List Obs) :
    e.foldl (fun st _ => st + 1) st = st + e.length := by
  induction e generalizing st with
  | nil => rfl
  | cons a e ih =>
      rw [List.foldl_cons, ih (st + 1)]
      simp only [List.length_cons]
      omega

/-- Der Zustand des zerbrechlichen Systems nach einer Reizfolge. -/
@[simp] theorem brittle_run {Obs : Type} (e : List Obs) :
    (brittleSystem Obs).run e = e.length := by
  change e.foldl (fun st _ => st + 1) (0 : ℕ) = e.length
  rw [brittle_fold]
  simp

/-- **Das zerbrechliche System hat kein Gedächtnis.**

*Beweisidee:* G2 verlangt, dass der Gedächtnisinhalt die Erfahrung *überdauert*.
Hier trägt nur der Zustand nach genau einem Schritt einen Wert; nach der
wiederholten Erfahrung ist der Inhalt wieder verschwunden. -/
theorem brittle_not_G2 {Obs : Type} {d : ℝ} (hd : 0 < d) :
    ¬ G2 (brittleSystem Obs) d := by
  rintro ⟨_, ⟨w⟩⟩
  -- Die Erfahrung muss genau einen Schritt umfassen, damit überhaupt ein
  -- Gedächtniswert entsteht.
  have hlen : w.env.length = 1 := by
    by_cases h : w.env.length = 1
    · exact h
    · exfalso
      have hcontra := w.changed
      rw [brittle_run] at hcontra
      simp [brittleSystem, h] at hcontra
      linarith
  -- Nach der *wiederholten* Erfahrung ist der Gedächtnisinhalt wieder weg.
  have hpersist := w.persists w.env
  rw [brittle_run] at hpersist
  have hlen2 : (w.env ++ w.env).length = 2 := by simp [hlen]
  rw [hlen2] at hpersist
  simp [brittleSystem] at hpersist
  linarith

/-! ## Ein System ohne obere Schranke -/

/-- **Das wachsende System.** Der Gedächtnisinhalt wächst mit jedem Schritt
unbeschränkt.

Dieses System zeigt: Stabilität (G0) ist *nicht* automatisch. Die Beschränktheit
der Gewichte ist eine eigene, zu beweisende Eigenschaft. -/
def growingSystem (Obs : Type) : System Obs where
  State := ℕ
  initial := 0
  advance := fun st _ => st + 1
  reading := fun _ => 0
  respond := fun st _ => (st : ℝ)
  memory := fun st _ => (st : ℝ)
  readout := fun st => (st : ℝ)

/-- Das wachsende System zählt die Schritte. -/
-- Der Schrittzähler des wachsenden Systems: jeder Schritt erhöht ihn um eins.
private theorem growing_fold (st : ℕ) (e : List Obs) :
    e.foldl (fun st _ => st + 1) st = st + e.length := by
  induction e generalizing st with
  | nil => rfl
  | cons a e ih =>
      rw [List.foldl_cons, ih (st + 1)]
      simp only [List.length_cons]
      omega

/-- Der Zustand des wachsenden Systems nach einer Reizfolge. -/
@[simp] theorem growing_run {Obs : Type} (e : List Obs) :
    (growingSystem Obs).run e = e.length := by
  change e.foldl (fun st _ => st + 1) (0 : ℕ) = e.length
  rw [growing_fold]
  simp

/-- **Das wachsende System ist nicht stabil**: für jede Schranke `B` gibt es
einen erreichbaren Zustand, dessen Ausgabe `B` übersteigt. -/
theorem growing_not_G0 {Obs : Type} (hne : Nonempty Obs) {B : ℝ} :
    ¬ G0 (growingSystem Obs) B := by
  rintro ⟨_, hr, _, _⟩
  obtain ⟨o⟩ := hne
  have hlt : B < ((⌊B⌋₊ + 1 : ℕ) : ℝ) := by
    have h := Nat.lt_floor_add_one B
    simpa using h
  have hreach : (growingSystem Obs).Reachable (⌊B⌋₊ + 1) := by
    refine ⟨List.replicate (⌊B⌋₊ + 1) o, ?_⟩
    change (List.replicate (⌊B⌋₊ + 1) o).foldl (fun st _ => st + 1)
      (0 : ℕ) = (⌊B⌋₊ + 1 : ℕ)
    rw [growing_fold]
    simp [List.length_replicate]
  have hbound := hr (⌊B⌋₊ + 1) hreach
  simp only [growingSystem] at hbound
  have hnonneg : 0 ≤ ((⌊B⌋₊ + 1 : ℕ) : ℝ) := by positivity
  rw [abs_of_nonneg hnonneg] at hbound
  linarith

/-! ## Gleichförmige Regeln können nicht selektiv assoziieren -/

/-- **Gleichförmigkeit bleibt unter dem Schritt erhalten.**

Wenn die Aktualisierung eines Kanals nicht vom Kanal abhängt, dann sind alle
Kanäle zu jedem Zeitpunkt gleich — der Zustand trägt dann nur *einen*
Gedächtniswert, keine kanalgetrennten Spuren. -/
theorem mem_uniform_runFrom {s : System Obs}
    (hu : ∀ st o k, s.memory (s.advance st o) k = s.memory (s.advance st o) 0) :
    ∀ (st : s.State) (e : List Obs),
      (∀ k, s.memory st k = s.memory st 0) →
      ∀ (k : Channel), s.memory (s.runFrom st e) k = s.memory (s.runFrom st e) 0 := by
  intro st e
  induction e generalizing st with
  | nil =>
      intro h k
      exact h k
  | cons a e ih =>
      intro h k
      rw [System.runFrom_cons]
      exact ih (s.advance st a) (fun k' => hu st a k') k

/-- **Gleichförmigkeit über die gesamte Reizfolge.** -/
theorem mem_uniform_run {s : System Obs}
    (hu : ∀ st o k, s.memory (s.advance st o) k = s.memory (s.advance st o) 0)
    (hinit : ∀ k, s.memory s.initial k = s.memory s.initial 0) :
    ∀ (e : List Obs) (k : Channel), s.memory (s.run e) k = s.memory (s.run e) 0 := by
  intro e k
  exact mem_uniform_runFrom hu s.initial e hinit k

/-- **Eine gleichförmige Lernregel kann nicht selektiv assoziieren.**

*Die widerlegte Hypothese.* „Es genügt, eine einzige Lernregel zu verwenden;
die Kanaltrennung ergibt sich aus der Wahl der Reizfolge."

*Die Widerlegung.* Ist die Aktualisierung eines Kanals unabhängig vom Kanal,
so trägt das System zu jedem Zeitpunkt genau *einen* Gedächtniswert. Eine
selektive Assoziation — bei der `env₁` den Kanal `k₂` unberührt lässt — ist dann
unmöglich: `env₁` verändert zwingend *alle* Kanäle gleichermaßen.

*Konsequenz.* Selektive Assoziation setzt eine **kanalabhängige** Regel
voraus. Das ist eine notwendige Bedingung, keine Konstruktionsvorgabe: die
Regel muss nur *für jeden Kanal ein anderes, lokales* Gewicht verwenden — sie
muss die Kanäle nicht *kennen*. -/
theorem uniform_update_no_selectivity {s : System Obs}
    (hu : ∀ st o k, s.memory (s.advance st o) k = s.memory (s.advance st o) 0)
    (hinit : ∀ k, s.memory s.initial k = s.memory s.initial 0) :
    ¬ ∃ (env₁ env₂ : List Obs) (o₁ o₂ : Obs) (k₁ k₂ : Channel) (gap : ℝ),
        0 < gap ∧ k₁ ≠ k₂ ∧ o₁ ≠ o₂ ∧
        |s.memory (s.run env₁) k₁ - s.memory s.initial k₁| ≥ gap ∧
        |s.memory (s.run env₂) k₂ - s.memory s.initial k₂| ≥ gap ∧
        s.memory (s.run env₁) k₂ = s.memory s.initial k₂ ∧
        s.memory (s.run env₂) k₁ = s.memory s.initial k₁ := by
  rintro ⟨env₁, env₂, o₁, o₂, k₁, k₂, gap, hgap, hk, ho, h1, h2, h3, h4⟩
  have hurun := mem_uniform_run hu hinit
  have hk₂ : s.memory (s.run env₁) 0 = s.memory s.initial 0 := by
    rw [← hurun env₁ k₂, ← hinit k₂]
    exact h3
  have hk₁ : s.memory (s.run env₁) k₁ = s.memory (s.run env₁) 0 := hurun env₁ k₁
  have hi₁ : s.memory s.initial k₁ = s.memory s.initial 0 := hinit k₁
  have hz : |s.memory (s.run env₁) k₁ - s.memory s.initial k₁| = 0 := by
    rw [hk₁, hi₁, hk₂]
    simp
  rw [hz] at h1
  linarith

end Research
