import Mathlib

/-!
H220 und H221. Der deterministische Netzschritt umfasst ein ganzes
Fenster einschließlich Motorintegration und Auslese. Ein Bool gibt
an, ob der zusätzliche hemmende Strom in diesem Fenster tatsächlich
anliegt. Die Messung der Ruhezelle kann in beiden Armen aktiv sein.
Alle weiteren Einflüsse müssen im vollständigen Anfangszustand
oder den verglichenen Eingaben enthalten sein.

Die folgenden Vergleiche betreffen die physische Tastenwahl. Eine
Pause kann auch bei Motorimpulsen entstehen. Die konkrete Stärke
der Hemmung und der Verlauf einzelner Motorzellen werden hier
weder vorausgesetzt noch aus den Beobachtungen abgeleitet.
-/
namespace Research.QuietIntervention

abbrev Netz (S B K : Type) := S → B → Option K → Bool → S × Option K
abbrev Zustand (S K : Type) := S × Option K

def aus : ℕ → Bool := fun _ => false
def frei : ℕ → Bool := fun _ => true

section Vergleich

variable {S B K : Type} (f : Netz S B K) (z : Zustand S K)

/-- In einer gesperrten Vorschau ändert sich der innere Zustand.
Ein verworfener Vorschlag wird nie als eigene Taste zurückgemeldet. -/
def schritt (bild : B) (offen strom : Bool) : Zustand S K :=
  let neu := f z.1 bild z.2 strom
  (neu.1, if offen then neu.2 else none)

/-- Die zweite Komponente ist stets die zuletzt ausgeführte Taste
oder keine Taste. In einem Nachlauf ist dies die simulierte Wahl. -/
def lauf (bilder : ℕ → B) (aktiv strom : ℕ → Bool) : ℕ → Zustand S K
  | 0 => z
  | n+1 => schritt f (lauf bilder aktiv strom n) (bilder n) (aktiv n) (strom n)

def wahl (bilder : ℕ → B) (aktiv strom : ℕ → Bool) (n : ℕ) :=
  (lauf f z bilder aktiv strom (n+1)).2

variable (a b : ℕ → B) (aktiv h : ℕ → Bool)

/-- Identische Bilder, Freigaben und Ströme bis vor das Fenster n
erzwingen dort denselben Eingangszustand samt Eigenkopie. -/
theorem gemeinsam (p q : ℕ → Bool) (n : ℕ)
    (hb : ∀ i < n, a i = b i) (hs : ∀ i < n, p i = q i) :
    lauf f z a aktiv p n = lauf f z b aktiv q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq := ih (fun i hi => hb i (by omega)) (fun i hi => hs i (by omega))
    rw [lauf, lauf, eq, hb n (by omega), hs n (by omega)]

/-- Ein Wahlunterschied bei identischer Bildfolge erfordert eine
Stromänderung im aktuellen Fenster oder bereits vorher. -/
theorem irgendwann (n : ℕ) (hb : ∀ i ≤ n, a i = b i)
    (hd : wahl f z a aktiv aus n ≠ wahl f z b aktiv h n) :
    ∃ i ≤ n, h i = true := by
  by_contra hn
  push Not at hn
  have eq := gemeinsam f z a b aktiv aus h (n+1) (fun i hi => hb i (by omega))
    (fun i hi => by simp [aus, hn i (by omega)])
  exact hd (congrArg Prod.snd eq)

/-- Vergleich beider Eingriffe am identischen Zustand. Ein
ausbleibender Anschlag gilt nur dann als unmittelbar unterdrückt,
wenn ohne den Strom die angegebene Taste gewählt würde. -/
def unterdrueckt (bild : B) (k : K) :=
  (f z.1 bild z.2 false).2 = some k ∧ (f z.1 bild z.2 true).2 = none

/-- Ohne frühere Hemmung genügt der Vergleich bis einschließlich
der ersten verschiedenen Wahl. Selbst die Freigabe und das Anliegen
des zusätzlichen Stroms im abweichenden Fenster folgen daraus. -/
theorem unmittelbar (n : ℕ) (k : K)
    (hb : ∀ i ≤ n, a i = b i) (hs : ∀ i < n, h i = false)
    (taste : wahl f z a aktiv aus n = some k) (pause : wahl f z b aktiv h n = none) :
    lauf f z a aktiv aus n = lauf f z b aktiv h n ∧
    aktiv n = true ∧ h n = true ∧
    unterdrueckt f (lauf f z b aktiv h n) (b n) k := by
  have eq := gemeinsam f z a b aktiv aus h n (fun i hi => hb i hi.le)
    (fun i hi => (hs i hi).symm)
  have diff : wahl f z a aktiv aus n ≠ wahl f z b aktiv h n := by
    simp [taste, pause]
  obtain ⟨i,hi,an⟩ := irgendwann f z a b aktiv h n hb diff
  have jetzt : h n = true := by
    rcases hi.eq_or_lt with rfl | lt
    · exact an
    · simp [hs i lt] at an
  have offen : aktiv n = true := by
    by_contra block
    simp [wahl, lauf, schritt, block] at taste
  refine ⟨eq,offen,jetzt,?_,?_⟩
  · rw [wahl, lauf, eq, hb n le_rfl] at taste
    simpa [schritt, offen, aus] using taste
  · simpa [wahl, lauf, schritt, offen, jetzt] using pause

/-- Ein einzelner Schritt ab dem gespeicherten Zustand mit der
letzten Eigenkopie stimmt mit einem Eingriff nur im aktuellen
Fenster überein. Alle früheren Hemmungen bleiben im Verlauf. -/
theorem neuansatz (n : ℕ) (strom : Bool) :
    lauf f z b aktiv (Function.update h n strom) (n+1) =
      schritt f (lauf f z b aktiv h n) (b n) (aktiv n) strom := by
  have eq := gemeinsam f z b b aktiv (Function.update h n strom) h n
    (fun _ _ => rfl) (fun i hi => Function.update_of_ne hi.ne _ _)
  rw [lauf,eq,Function.update_self]

theorem einzelvergleich (n : ℕ) (k : K) (offen : aktiv n = true) :
    unterdrueckt f (lauf f z b aktiv h n) (b n) k ↔
      wahl f z b aktiv (Function.update h n false) n = some k ∧
      wahl f z b aktiv (Function.update h n true) n = none := by
  simp only [wahl,neuansatz,offen,schritt,unterdrueckt,ite_true]

end Vergleich

section Nachwirkung

/-- Ein einfaches Rechenbeispiel mit gespeicherter Ladung. Die
Zahlen sind frei gewählt und keine Messung aus H220. -/
def zelle : Netz ℤ ℤ Unit := fun rest reiz _ hemmen =>
  let neu := rest + reiz - (if hemmen then 2 else 0)
  (neu,if 2 ≤ neu then some () else none)

/-- Ein anliegender Strom und eine Pause sind mit passiver Stille
vereinbar. Bei einem stärkeren Reiz kann die Hemmung ursächlich
sein, bei einem noch stärkeren wird sie überwunden. -/
theorem drei_faelle :
    (zelle 0 0 none true).2 = none ∧ (zelle 0 0 none false).2 = none ∧
    unterdrueckt zelle (0,none) 2 () ∧
    (zelle 0 4 none true).2 = some () := by
  unfold unterdrueckt
  decide

def anfang : Zustand ℤ Unit := (0,none)
def konstant : ℕ → ℤ := fun _ => 1
def zuerst : ℕ → Bool := fun n => decide (n = 0)

/-- Gleiche Bilder in beiden Fenstern und dieselbe Pause im ersten
Fenster. Im zweiten fließt in keinem Lauf ein zusätzlicher Strom.
Dennoch sind die Ladungen verschieden und nur ein Lauf gibt eine
Taste aus. Ein Abschalten erst jetzt holt die Taste nicht zurück. -/
theorem nachwirkung :
    wahl zelle anfang konstant frei aus 0 = none ∧
    wahl zelle anfang konstant frei zuerst 0 = none ∧
    (lauf zelle anfang konstant frei aus 1).1 = 1 ∧
    (lauf zelle anfang konstant frei zuerst 1).1 = -1 ∧
    zuerst 1 = false ∧
    wahl zelle anfang konstant frei aus 1 = some () ∧
    wahl zelle anfang konstant frei zuerst 1 = none ∧
    ¬ unterdrueckt zelle (lauf zelle anfang konstant frei zuerst 1) 1 () := by
  unfold unterdrueckt
  decide

end Nachwirkung

section Erreichbarkeit

/-- H221 ändert im dritten Vergleich sowohl das Zielwort als auch
das Terminal. Selbst bei gleichen Antworten auf die ursprüngliche
und die gemeinsam geänderte Ansicht lassen zwei Systeme verschiedene
Antworten auf den alleinigen Wortwechsel zu. -/
theorem zwei_aenderungen :
    ¬ ∃ entscheiden : Option Unit → Option Unit → Option Unit,
      ∀ f : Netz Unit (Bool × Bool) Unit,
      entscheiden (f () (false,false) none false).2 (f () (true,true) none false).2 =
        (f () (true,false) none false).2 := by
  rintro ⟨entscheiden,h⟩
  have wort := h (fun _ x _ _ => ((),if x.1 then some () else none))
  have terminal := h (fun _ x _ _ => ((),if x.2 then some () else none))
  have unmoeglich : some () = none := wort.symm.trans terminal
  contradiction

/-- Zwei deterministische Modelle reagieren auf eine neue Ansicht.
Das erste reagiert immer, das zweite nur innerhalb seiner endlichen
Restzeit. Beide speichern dieselbe abnehmende Restzeit. -/
def reaktion (dauerhaft : Bool) : Netz ℕ Bool Unit := fun zeit neu _ _ =>
  (zeit-1, if neu = true ∧ (dauerhaft = true ∨ 0 < zeit) then some () else none)

theorem rest (d : Bool) (limit : ℕ) (bilder : ℕ → Bool) (n : ℕ) :
    (lauf (reaktion d) (limit,none) bilder frei aus n).1 = limit-n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lauf, schritt, reaktion] at ih ⊢
    omega

theorem reiz (d : Bool) (limit : ℕ) (bilder : ℕ → Bool) (n : ℕ) :
    wahl (reaktion d) (limit,none) bilder frei aus n = some () ↔
      bilder n = true ∧ (d = true ∨ n < limit) := by
  rw [wahl,lauf]
  cases d <;> simp [schritt, frei, rest, reaktion]

/-- Für jede endliche Prüfdauer gibt es Modelle, die selbst bei
beliebiger Wahl der bisherigen Testbilder gleich reagieren. Danach
kann eines dauerhaft stumm sein, das andere auf jeden neuen Reiz
reagieren. Einzelne erfolgreiche Anschläge belegen daher keine
dauerhafte Erreichbarkeit und erst recht keine freie Exploration. -/
theorem endliche_pruefung (limit : ℕ) :
    (∀ bilder i, i < limit →
      wahl (reaktion false) (limit,none) bilder frei aus i =
      wahl (reaktion true) (limit,none) bilder frei aus i) ∧
    (∀ bilder i, limit ≤ i →
      wahl (reaktion false) (limit,none) bilder frei aus i = none) ∧
    (∀ bilder i, bilder i = true →
      wahl (reaktion true) (limit,none) bilder frei aus i = some ()) := by
  refine ⟨?_,?_,?_⟩
  · intro bilder i hi
    cases hb : bilder i
    · simp [wahl, lauf, schritt, reaktion, hb]
    · rw [(reiz _ _ _ _).mpr ⟨hb,Or.inr hi⟩,(reiz _ _ _ _).mpr ⟨hb,Or.inl rfl⟩]
  · intro bilder i hi
    cases h : wahl (reaktion false) (limit,none) bilder frei aus i with
    | none => rfl
    | some k =>
      cases k
      have e := (reiz _ _ _ _).mp h
      simp [not_lt.mpr hi] at e
  · exact fun bilder i hi => (reiz _ _ _ _).mpr ⟨hi,Or.inl rfl⟩

end Erreichbarkeit
end Research.QuietIntervention
