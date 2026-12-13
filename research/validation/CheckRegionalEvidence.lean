import Mathlib

/-!
EFR4 · Funktionsbeitrag und Ersetzbarkeit.

S enthält den gemeinsamen Zustand von Gast, Aufnahmebedingungen, Kern,
Spuren und Motor. X bezeichnet die dem jeweiligen Bildweg verfügbare
Beobachtung, gegebenenfalls samt ihrer Vorgeschichte. P enthält alle
wirksamen Ausgänge des Bildwegs, einschließlich Hemmung. Der Bildweg
hat keinen weiteren Einfluss auf den Zustand. K bezeichnet eine Taste.
Eine Pause oder gesperrte Ausgabe ergibt none.

Für den deterministischen Vergleich müssen dieselben Anfangsbedingungen
gelten, einschließlich relevanter Uhren und Zufallszustände. Die Wertung
erhält die vollständige Folge von Bildern und ausgeführten Handlungen
sowie das Endbild. Sie ist kein Eingang der beiden Wege.
-/
namespace Research.RegionalEvidence

structure Versuch (S X P K : Type) where
  sichtbar : S → X
  motor : S → P → Option K
  hemmt : S → P → Bool
  weiter : S → P → Option K → S

abbrev Urteil (X K : Type) := List (X × Option K) → X → Prop

section Vergleich

variable {S X P K : Type} (f : Versuch S X P K) (start : S)

def zustand (weg : X → P) : ℕ → S
  | 0 => start
  | i+1 =>
    let s := zustand weg i
    let p := weg (f.sichtbar s)
    f.weiter s p (f.motor s p)

def bild (weg : X → P) (i : ℕ) := f.sichtbar (zustand f start weg i)

def wahl (weg : X → P) (i : ℕ) :=
  f.motor (zustand f start weg i) (weg (bild f start weg i))

def rueckmeldung (weg : X → P) (i : ℕ) :=
  (wahl f start weg i, f.hemmt (zustand f start weg i) (weg (bild f start weg i)))

def folge (weg : X → P) : ℕ → List (X × Option K)
  | 0 => []
  | i+1 => folge weg i ++ [(bild f start weg i,wahl f start weg i)]

def getroffen (weg : X → P) (n : ℕ) (wert : Urteil X K) :=
  wert (folge f start weg n) (bild f start weg n)

variable (regional direkt : X → P)

/-- Die Prüfung braucht nur die Beobachtungen aus dem ersten Verlauf.
Es genügt, dass auf ihnen beide Bildwege dieselben Signale liefern. -/
def deckung (n : ℕ) : Prop :=
  ∀ i < n, regional (bild f start regional i) = direkt (bild f start regional i)

theorem praefix (n : ℕ) (h : deckung f start regional direkt n) :
    zustand f start regional n = zustand f start direkt n ∧
    folge f start regional n = folge f start direkt n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨hs,hf⟩ := ih (fun j hj => h j (by omega))
    have hp := h i (by omega)
    unfold bild at hp
    rw [hs] at hp
    simp only [zustand,folge,wahl,bild,hp,hs,hf,and_self]

theorem gleiche_wertung (n : ℕ) (h : deckung f start regional direkt n)
    (wert : Urteil X K) :
    getroffen f start regional n wert ↔ getroffen f start direkt n wert := by
  obtain ⟨hs,hf⟩ := praefix f start regional direkt n h
  rw [getroffen,getroffen,bild,bild,hs,hf]

/-- Enges Maß in EFR4. Nur eine erfolgreiche Gastfolge zählt als
Vorlage. Die Gegenprobe muss alle ausgegebenen Tasten, Pausen und
Hemmungsbits reproduzieren. Das ist strenger als gleiche Endleistung. -/
def reproduziert (n : ℕ) (wert : Urteil X K) :=
  getroffen f start regional n wert ∧
    ∀ i < n, rueckmeldung f start regional i = rueckmeldung f start direkt i

theorem wiedergabe (n : ℕ) (h : deckung f start regional direkt n)
    (wert : Urteil X K) :
    reproduziert f start regional direkt n wert ↔ getroffen f start regional n wert := by
  refine ⟨And.left, fun gut => ⟨gut,?_⟩⟩
  intro i hi
  have hs := (praefix f start regional direkt i (fun j hj => h j (hj.trans hi))).1
  have hp := h i hi
  unfold bild at hp
  rw [hs] at hp
  simp only [rueckmeldung,wahl,bild,hs,hp]

/-- Auch eine erste Abweichung nach der Frage beendet die vollständige
Reproduktion. Über eine anschließende Korrektur im Gast sagt dies nichts. -/
theorem abbruch {i n : ℕ} (hi : i < n)
    (abweichung : rueckmeldung f start regional i ≠ rueckmeldung f start direkt i)
    (wert : Urteil X K) : ¬ reproduziert f start regional direkt n wert :=
  fun h => abweichung (h.2 i hi)

/-- Im ersten Fenster mit verschiedenem Vorschlag ist der vorangehende
Motorzustand noch identisch. Sofortige Abweichung ist genau durch den
Vergleich beider Antriebe in diesem einen Zustand prüfbar. -/
theorem sofort (n : ℕ) (h : deckung f start regional direkt n) :
    wahl f start regional n ≠ wahl f start direkt n ↔
      f.motor (zustand f start regional n) (regional (bild f start regional n)) ≠
        f.motor (zustand f start regional n) (direkt (bild f start regional n)) := by
  simp only [wahl,bild,(praefix f start regional direkt n h).1]

/-- Eine andere Wahl setzt mindestens einen abweichenden Vorschlag
spätestens im betreffenden Fenster voraus. Dessen Zeitpunkt kann
vor der ersten verschiedenen Taste liegen. -/
theorem ursprung (n : ℕ) (h : wahl f start regional n ≠ wahl f start direkt n) :
    ∃ i ≤ n, deckung f start regional direkt i ∧
      regional (bild f start regional i) ≠ direkt (bild f start regional i) := by
  classical
  have e : ∃ i ≤ n, regional (bild f start regional i) ≠ direkt (bild f start regional i) := by
    by_contra! gleich
    have vor : deckung f start regional direkt n := fun i hi => gleich i hi.le
    exact (sofort f start regional direkt n vor).mp h (congrArg _ (gleich n le_rfl))
  obtain ⟨le,verschieden⟩ := Nat.find_spec e
  refine ⟨Nat.find e,le,?_,verschieden⟩
  intro j hj
  exact not_not.mp fun hn => Nat.find_min e hj ⟨hj.le.trans le,hn⟩

/-- Die Aussage gilt für jede endliche Fallauswahl,
auch wenn ein Teil der Versuche bei beiden Varianten scheitert. -/
theorem treffer {I : Type} (faelle : Finset I) (beginn : I → S) (dauer : I → ℕ)
    (wertung : I → Urteil X K)
    (h : ∀ i ∈ faelle, deckung f (beginn i) regional direkt (dauer i)) :
    let zaehle := fun weg => by
      classical
      exact (faelle.filter fun i => getroffen f (beginn i) weg (dauer i) (wertung i)).card
    zaehle regional = zaehle direkt := by
  classical
  exact congrArg Finset.card (Finset.filter_congr fun i hi =>
    gleiche_wertung f (beginn i) regional direkt (dauer i) (h i hi) (wertung i))

end Vergleich

section Beispiel

/- Endliches Gegenbeispiel, keine Messdaten. Ein sichtbares Bit soll
nach einer Pause einmal ausgegeben werden. Alle sechs Kontakte übertragen
dasselbe sichtbare Signal an denselben Ausgang. Einer hat Stärke zwei,
die fünf übrigen Stärke eins. Jeder Schnitt trennt genau einen Kontakt.
Bei voller Besetzung gilt Stärke sieben, die Schwelle liegt bei sechs.
Der direkte Ersatz liest dasselbe Bild und nutzt denselben Motor. -/

abbrev Bild := Option Bool
abbrev Lage := Bild × Option Bool

def staerke (j : Fin 6) : ℕ := if j = 0 then 2 else 1

def gewicht (schnitt : Option (Fin 6)) : ℕ :=
  ∑ j : Fin 6, if schnitt = some j then 0 else staerke j

def gruppe (schnitt : Option (Fin 6)) (b : Bild) : Bild :=
  if 6 ≤ gewicht schnitt then b else none

def sensor (b : Bild) : Bild := b

/-- Der Motor gibt die vorher gespeicherte Anregung aus. Nach einer
Pause ist die Anzeige leer, nach einer Taste zeigt sie diese Taste. -/
def spaet : Versuch Lage Bild Bild Bool where
  sichtbar := Prod.fst
  motor := fun s _ => s.2
  hemmt := fun _ _ => false
  weiter := fun _ p k => (k,p)

def anfang (b : Bool) : Lage := (some b,none)

def korrekt (b : Bool) : Urteil Bild Bool :=
  fun spur ende => spur = [(some b,none),(none,some b)] ∧ ende = some b

theorem gewichte :
    gewicht none = 7 ∧ gewicht (some 0) = 5 ∧
    ∀ j : Fin 6, j ≠ 0 → gewicht (some j) = 6 := by
  norm_num [gewicht,Fin.sum_univ_succ,staerke]
  intro j
  fin_cases j <;> decide

theorem ersatz :
    gruppe none = sensor ∧ ∀ j : Fin 6, j ≠ 0 → gruppe (some j) = sensor := by
  constructor
  · funext b
    simp [gruppe,gewichte.1,sensor]
  · intro j hj
    funext b
    simp [gruppe,gewichte.2.2 j hj,sensor]

def erfolg (b : Bool) (weg : Bild → Bild) :=
  getroffen spaet (anfang b) weg 2 (korrekt b)

/-- Der gezielte Ausfall schadet. Sämtliche Kontrollschnitte erhalten
die vollständige richtige Folge. Die direkte Schaltung erreicht dennoch
für beide Bilder denselben Erfolg wie die unversehrte Gruppe. -/
theorem selektiv (b : Bool) :
    erfolg b (gruppe none) ∧ ¬ erfolg b (gruppe (some 0)) ∧
    (∀ j : Fin 6, j ≠ 0 → erfolg b (gruppe (some j))) ∧ erfolg b sensor := by
  have ja : erfolg b sensor := ⟨rfl,rfl⟩
  have aus : gruppe (some 0) = fun _ => none := by
    funext x
    simp [gruppe,gewichte.2.1]
  refine ⟨ersatz.1.symm ▸ ja,?_,?_,ja⟩
  · rw [aus]
    intro h
    have ende : none = some b := h.2
    contradiction
  · intro j hj
    rw [ersatz.2 j hj]
    exact ja

/-- Erste Vorschläge verschieden, erste physische Wahl und zweites
Bild gleich. Die nächsten Vorschläge sind sogar identisch. Die zweite
Wahl weicht durch den fortgeführten Motorzustand ab. -/
theorem spaetwirkung (b : Bool) :
    let s := anfang b
    let weg := gruppe (some 0)
    sensor (some b) ≠ weg (some b) ∧
    wahl spaet s sensor 0 = wahl spaet s weg 0 ∧
    bild spaet s sensor 1 = bild spaet s weg 1 ∧
    sensor (bild spaet s sensor 1) = weg (bild spaet s weg 1) ∧
    wahl spaet s sensor 1 ≠ wahl spaet s weg 1 := by
  simp [sensor,gruppe,gewichte.2.1,wahl,bild,zustand,spaet,anfang]

/-- Dieselbe Trennung für das enge Reproduktionsmaß. Die erste
Rückmeldung stimmt sogar beim gezielten Schnitt noch überein. -/
def kopie (b : Bool) (weg : Bild → Bild) :=
  reproduziert spaet (anfang b) (gruppe none) weg 2 (korrekt b)

theorem selektiver_verlust (b : Bool) :
    kopie b sensor ∧ (∀ j : Fin 6, j ≠ 0 → kopie b (gruppe (some j))) ∧
    rueckmeldung spaet (anfang b) (gruppe none) 0 =
      rueckmeldung spaet (anfang b) (gruppe (some 0)) 0 ∧
    ¬ kopie b (gruppe (some 0)) := by
  have treu : kopie b sensor := by
    unfold kopie
    rw [ersatz.1]
    exact (wiedergabe spaet (anfang b) sensor sensor 2
      (fun _ _ => rfl) (korrekt b)).mpr (selektiv b).2.2.2
  refine ⟨treu,?_,rfl,?_⟩
  · intro j hj
    rw [ersatz.2 j hj]
    exact treu
  · intro h
    have gleich := congrArg Prod.fst (h.2 1 (by decide))
    rw [ersatz.1] at gleich
    exact (spaetwirkung b).2.2.2.2 gleich

/-- Eine andere Steuerung kann denselben Signalunterschied bereits
im ersten Fenster anzeigen. Entsprechend folgt die zeitliche Lage
des Fehlers nicht allein aus dem Zeitpunkt der Unterbrechung. -/
def unmittelbar : Versuch Lage Bild Bild Bool :=
  {spaet with motor := fun _ p => p}

theorem sofortwirkung (b : Bool) :
    wahl unmittelbar (anfang b) (gruppe none) 0 ≠
      wahl unmittelbar (anfang b) (gruppe (some 0)) 0 := by
  simp [wahl,unmittelbar,spaet,anfang,gruppe,gewichte.1,gewichte.2.1,bild,zustand]

end Beispiel
end Research.RegionalEvidence
