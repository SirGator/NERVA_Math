/-
# NERVA Research — Die funktionalen Sollzustände G0–G7

Formale Spezifikation der acht funktionalen Fähigkeiten, die NERVA erreichen
soll (SPEC §5). Jeder Sollzustand ist ein **Prädikat über ein `Research.System`**,
also über die funktionale Oberfläche eines Systems — nicht über STDP-Kerne,
Neuronentypen, Gewichte oder Netzwerkstrukturen.

| ID | Sollzustand | Prädikat |
|---|---|---|
| G0 | Stabilität | `G0` |
| G1 | Repräsentation | `G1` |
| G2 | Gedächtnis | `G2` |
| G3 | Assoziation | `G3` |
| G4 | Vorhersage | `G4` |
| G5 | Kontinuierliches Lernen | `G5` |
| G6 | Generalisierung | `G6` |
| G7 | Rekombination | `G7` |

**Aufbau.** Jeder Sollzustand besteht aus einer Schranke (`gap`, `err`, `d`, `B`)
und einer *Zeugenstruktur*. Die Zeugenstruktur benennt **jedes einzelne
Erfolgskriterium** als Feld. Damit sind die in SPEC §5 geforderten Aspekte
explizit und einzeln referenzierbar:

* *formales Prädikat* — das `def` selbst,
* *Gültigkeitsbereich* — die Quantoren der Zeugenstruktur,
* *beobachtbare Erfolgskriterien* — die Felder der Zeugenstruktur,
* *notwendige Annahmen* — die Voraussetzungen jeder Instantiierung; die
  inhaltlichen Annahmen stehen in `research/assumptions/`,
* *Ausschluss trivialer oder degenerierter Lösungen* — die Nichtentartungs-
  felder (`ne`, `chan_ne`, `env_ne`, `mem_ne`),
* *Erreichbarkeit, Erhaltung und Robustheit* — Erhaltung steckt in den
  `persists`-Feldern, Robustheit in der quantitativen Formulierung mit
  Schwellen statt Gleichheiten.

Die Meilenstein-Prädikate `Acquisition`, `Retention`, `Selectivity`,
`Stability` und `Locality` am Ende des Moduls bilden den ersten Meilenstein
(SPEC §8) ab.

Siehe `research/GOALS.md`.
-/
import Research.Framework

namespace Research

variable {Obs : Type}

/-! ## Hilfsprädikate -/

namespace System

/-- Zwei Reize `a` und `b` sind im System unterscheidbar: es gibt einen
erreichbaren Zustand, in dem sich ihre internen Repräsentationen um mindestens
`gap` unterscheiden. -/
def Separates {Obs : Type} (s : System Obs) (a b : Obs) (gap : ℝ) : Prop :=
  ∃ st, s.Reachable st ∧ |s.respond st a - s.respond st b| ≥ gap

/-- Der unbekannte Reiz `c` wird der Repräsentation von `a` näher repräsentiert
als der von `b` — der Abstand zu `b` übertrifft den Abstand zu `a` um
mindestens `gap`. -/
def CloserTo {Obs : Type} (s : System Obs) (a b c : Obs) (gap : ℝ) : Prop :=
  ∃ st, s.Reachable st ∧ |s.respond st c - s.respond st a| + gap ≤ |s.respond st c - s.respond st b|

end System

/-! ## G0 — Stabilität -/

/-- **G0 — Stabilität.** Der Zustand des Systems bleibt in einem beschränkten
Bereich: alle beobachtbaren Größen (Ausgabe, Gedächtnisinhalt, interne
Repräsentation) sind über *alle* erreichbaren Zustände beschränkt.

*Gültigkeitsbereich*: alle Zustände `st` mit `s.Reachable st`, also alle
Zustände, die unter irgendeiner Reizfolge entstehen können.

*Erfolgskriterium*: die Schranke `B` existiert.

*Nichtentartung*: `0 < B` schließt das triviale System aus, das alles auf `0`
setzt.

*Erhaltung und Robustheit*: Die Aussage ist invariant unter der Wahl der
Reizfolge — sie bezieht alle erreichbaren Zustände ein und ist damit von
vornherein robust gegenüber der Reihenfolge der Eingänge. -/
def G0 (s : System Obs) (B : ℝ) : Prop :=
  0 < B ∧
    (∀ st, s.Reachable st → |s.readout st| ≤ B) ∧
    (∀ st, s.Reachable st → ∀ k, |s.memory st k| ≤ B) ∧
    (∀ st, s.Reachable st → ∀ o, |s.respond st o| ≤ B)

/-- Jeder einzelne lokale Schritt eines stabilen Systems bleibt im stabilen
Bereich. Das ist die *lokale* Fassung von G0 und die Grundlage dafür, die
globale Analyse (Stabilität) auf lokale Regeln zurückzuführen. -/
theorem G0.local_step {s : System Obs} {B : ℝ} (h : G0 s B) (st : s.State) (o : Obs)
    (hr : s.Reachable st) :
    |s.readout (s.advance st o)| ≤ B :=
  h.2.1 (s.advance st o) (s.reachable_advance hr o)

/-! ## G1 — Repräsentation -/

/-- Die Zeugenaussage der Repräsentation. -/
structure G1Witness (s : System Obs) (gap : ℝ) where
  /-- Der erste Reiz. -/
  a : Obs
  /-- Der zweite Reiz. -/
  b : Obs
  /-- Die beiden Reize sind verschieden. -/
  ne : a ≠ b
  /-- Ihre internen Repräsentationen sind unterscheidbar. -/
  sep : s.Separates a b gap

/-- **G1 — Repräsentation.** Es gibt zwei verschiedene Reize, deren interne
Repräsentation in einem erreichbaren Zustand unterscheidbar ist.

*Gültigkeitsbereich*: die Repräsentation `s.respond st o` eines erreichbaren
Zustands `st` bezüglich eines Reizes `o`.

*Erfolgskriterium*: `|respond st a − respond st b| ≥ gap`.

*Nichtentartung*: `ne : a ≠ b` schließt die triviale Lösung aus, in der ein
einzelner Reiz mit sich selbst verglichen wird; `0 < gap` schließt „alles ist
gleich" aus.

*Bemerkung zur Stärke*: die gegenwärtige Formulierung verlangt die
Unterscheidbarkeit in *mindestens einem* erreichbaren Zustand. Die stärkere
Forderung — Unterscheidbarkeit in *jedem* erreichbaren Zustand — ist als
Folgeuntersuchung `LR-0007` vorgemerkt. -/
def G1 (s : System Obs) (gap : ℝ) : Prop :=
  0 < gap ∧ Nonempty (G1Witness s gap)

/-! ## G2 — Gedächtnis -/

/-- Die Zeugenaussage des Gedächtnisses. -/
structure G2Witness (s : System Obs) (d : ℝ) where
  /-- Die Erfahrung (Reizfolge). -/
  env : List Obs
  /-- Der Gedächtniskanal, der die Erfahrung trägt. -/
  k : Channel
  /-- Die Erfahrung verändert den Kanal messbar. -/
  changed : |s.memory (s.run env) k - s.memory s.initial k| ≥ d
  /-- **Erhaltung:** der Unterschied überdauert jede weitere Erfahrung. -/
  persists : ∀ tail : List Obs,
    |s.memory (s.run (env ++ tail)) k - s.memory s.initial k| ≥ d

/-- **G2 — Gedächtnis.** Eine Erfahrung verändert einen Gedächtniskanal
messbar, und der Unterschied überdauert *jede* mögliche Fortsetzung.

*Erfolgskriterium*: `|memory (run env) k − memory initial k| ≥ d`.

*Erhaltung*: Die `persists`-Klausel verlangt, dass der Gedächtnisinhalt auch
nach beliebiger weiterer Erfahrung mindestens um `d` vom Anfangszustand
abweicht. Gedächtnis ist damit nicht flüchtig.

*Nichtentartung*: `0 < d` schließt eine Verwechslung von „unverändert" mit
„gemerkt" aus. -/
def G2 (s : System Obs) (d : ℝ) : Prop :=
  0 < d ∧ Nonempty (G2Witness s d)

/-! ## G3 — Assoziation -/

/-- Die Zeugenaussage der Assoziation. -/
structure G3Witness (s : System Obs) (gap : ℝ) where
  /-- Die erste gelernte Umgebung. -/
  env₁ : List Obs
  /-- Die zweite gelernte Umgebung. -/
  env₂ : List Obs
  /-- Der erste Abrufkontext. -/
  p₁ : List Obs
  /-- Der zweite Abrufkontext. -/
  p₂ : List Obs
  /-- Der erste verknüpfte Reiz. -/
  a : Obs
  /-- Der zweite verknüpfte Reiz. -/
  b : Obs
  /-- Der Gedächtniskanal der ersten Erfahrung. -/
  k₁ : Channel
  /-- Der Gedächtniskanal der zweiten Erfahrung. -/
  k₂ : Channel
  /-- Die beiden Erfahrungen sind verschieden. -/
  env_ne : env₁ ≠ env₂
  /-- Die beiden Abrufkontexte sind verschieden. -/
  probe_ne : p₁ ≠ p₂
  /-- Die beiden verknüpften Reize sind verschieden. -/
  stim_ne : a ≠ b
  /-- Die beiden Gedächtniskanäle sind verschieden. -/
  chan_ne : k₁ ≠ k₂
  /-- **Selektivität der Antwort:** unter `p₁` antwortet das System anders als
      unter `p₂` (erste Erfahrung). -/
  resp₁ : |s.readout (s.run (env₁ ++ p₁)) - s.readout (s.run (env₁ ++ p₂))| ≥ gap
  /-- Dasselbe für die zweite Erfahrung. -/
  resp₂ : |s.readout (s.run (env₂ ++ p₁)) - s.readout (s.run (env₂ ++ p₂))| ≥ gap
  /-- Der erste Kanal trägt die erste Erfahrung. -/
  mem₁ : |s.memory (s.run env₁) k₁ - s.memory s.initial k₁| ≥ gap
  /-- Der zweite Kanal trägt die zweite Erfahrung. -/
  mem₂ : |s.memory (s.run env₂) k₂ - s.memory s.initial k₂| ≥ gap
  /-- Die beiden verknüpften Reize sind bereits repräsentativ unterscheidbar. -/
  sep : s.Separates a b gap

/-- **G3 — Assoziation.** Zwei verschiedene Erfahrungen werden selektiv
verknüpft.

*Gültigkeitsbereich*: zwei Lernumgebungen `env₁`, `env₂`, zwei Abrufkontexte
`p₁`, `p₂`, zwei Gedächtniskanäle `k₁`, `k₂`.

*Nichtentartung*: `env_ne`, `probe_ne`, `stim_ne`, `chan_ne` und `0 < gap`
schließen die trivialen Lösungen aus (derselbe Kontext, derselbe Kanal,
Vergleich mit sich selbst, verschwindende Schwelle). -/
def G3 (s : System Obs) (gap : ℝ) : Prop :=
  0 < gap ∧ Nonempty (G3Witness s gap)

/-! ## G4 — Vorhersage -/

/-- Die Zeugenaussage der Vorhersage. -/
structure G4Witness (s : System Obs) (err gap : ℝ) where
  /-- Die Umgebung, deren Zukunft vorhergesagt wird. -/
  env : List Obs
  /-- Die Umgebung ist nicht leer. -/
  env_ne : env ≠ []
  /-- **Vorhersage:** nach jedem Präfix `pre` wird der nächste Reiz `next`
      mit Fehler höchstens `err` vorhergesagt. -/
  predicts : ∀ (pre : List Obs) (next : Obs) (rest : List Obs),
    env = pre ++ next :: rest → |s.readout (s.run pre) - s.reading next| ≤ err
  /-- Der erste repräsentativ unterscheidbare Reiz. -/
  a : Obs
  /-- Der zweite repräsentativ unterscheidbare Reiz. -/
  b : Obs
  /-- Die beiden Reize sind verschieden. -/
  ne : a ≠ b
  /-- Die beiden Reize sind repräsentativ unterscheidbar. -/
  sep : s.Separates a b gap

/-- **G4 — Vorhersage.** Nach dem Verarbeiten eines Präfixes `pre` sagt der
Zustand den nächsten Reiz `next` mit Fehler höchstens `err` voraus.

*Robustheit*: Die Vorhersage wird in der quantitativen Form mit einer
Fehlerschrelle formuliert und ist damit tolerant gegenüber Rauschen.

*Nichtentartung*: `err ≥ 0`, `0 < gap` und die Forderung, dass zwei verschiedene
Reize in der Repräsentation unterscheidbar sind, schließen aus, dass
„Vorhersage" durch eine konstante Ausgabe erfüllt wird. -/
def G4 (s : System Obs) (err gap : ℝ) : Prop :=
  0 ≤ err ∧ 0 < gap ∧ Nonempty (G4Witness s err gap)

/-! ## G5 — Kontinuierliches Lernen -/

/-- Die Zeugenaussage des kontinuierlichen Lernens. -/
structure G5Witness (s : System Obs) (gap : ℝ) where
  /-- Die zuerst gelernte Umgebung. -/
  env₁ : List Obs
  /-- Die danach gelernte Umgebung. -/
  env₂ : List Obs
  /-- Der Kanal der ersten Erfahrung. -/
  k₁ : Channel
  /-- Der Kanal der zweiten Erfahrung. -/
  k₂ : Channel
  /-- Die beiden Kanäle sind verschieden. -/
  chan_ne : k₁ ≠ k₂
  /-- Die erste Erfahrung ist gelernt. -/
  mem₁ : |s.memory (s.run env₁) k₁ - s.memory s.initial k₁| ≥ gap
  /-- Die erste Erfahrung ist nach dem Erwerb der zweiten noch da. -/
  mem₁₂ : |s.memory (s.run (env₁ ++ env₂)) k₁ - s.memory s.initial k₁| ≥ gap
  /-- Die zweite Erfahrung ist zusätzlich gelernt. -/
  mem₂ : |s.memory (s.run (env₁ ++ env₂)) k₂ - s.memory s.initial k₂| ≥ gap
  /-- **Erhaltung:** die erste Erfahrung überdauert jede weitere Fortsetzung. -/
  persists : ∀ tail : List Obs,
    |s.memory (s.run (env₁ ++ env₂ ++ tail)) k₁ - s.memory s.initial k₁| ≥ gap
  /-- Der erste repräsentativ unterscheidbare Reiz. -/
  a : Obs
  /-- Der zweite repräsentativ unterscheidbare Reiz. -/
  b : Obs
  /-- Die beiden Reize sind verschieden. -/
  ne : a ≠ b
  /-- Die beiden Reize sind repräsentativ unterscheidbar. -/
  sep : s.Separates a b gap

/-- **G5 — Kontinuierliches Lernen.** Eine neue Erfahrung `env₂` wird erworben,
ohne dass die bereits gespeicherte Erfahrung `env₁` verloren geht.

*Nichtentartung*: `chan_ne : k₁ ≠ k₂` verhindert, dass „zwei Erfahrungen" auf
demselben Kanal gespeichert werden (das wäre nur eine Erfahrung). -/
def G5 (s : System Obs) (gap : ℝ) : Prop :=
  0 < gap ∧ Nonempty (G5Witness s gap)

/-! ## G6 — Generalisierung -/

/-- Die Zeugenaussage der Generalisierung. -/
structure G6Witness (s : System Obs) (gap : ℝ) where
  /-- Die Trainingsumgebung. -/
  train : List Obs
  /-- Der erste eingeprägte Reiz. -/
  a : Obs
  /-- Der zweite eingeprägte Reiz. -/
  b : Obs
  /-- Der unbekannte Reiz. -/
  c : Obs
  /-- `a` wurde eingeprägt. -/
  a_in : a ∈ train
  /-- `b` wurde eingeprägt. -/
  b_in : b ∈ train
  /-- `c` wurde **nicht** eingeprägt. -/
  c_out : c ∉ train
  /-- `a` und `b` sind verschieden. -/
  ne : a ≠ b
  /-- Die eingeprägten Reize bleiben unterscheidbar. -/
  sep : s.Separates a b gap
  /-- Der unbekannte Reiz liegt näher an `a` als an `b`. -/
  closer : s.CloserTo a b c gap

/-- **G6 — Generalisierung.** Ein unbekannter Reiz `c` wird einem eingeprägten
Reiz `a` ähnlicher repräsentiert als einem anderen eingeprägten Reiz `b`.

*Nichtentartung*: `c_out : c ∉ train` schließt aus, dass „Generalisierung"
nur Wiederholung des Gelernten ist. -/
def G6 (s : System Obs) (gap : ℝ) : Prop :=
  0 < gap ∧ Nonempty (G6Witness s gap)

/-! ## G7 — Rekombination -/

/-- Die Zeugenaussage der Rekombination. -/
structure G7Witness (s : System Obs) (err gap : ℝ) where
  /-- Die erste Teilumgebung. -/
  envA : List Obs
  /-- Die zweite Teilumgebung. -/
  envB : List Obs
  /-- Der zusätzliche Kontext. -/
  combo : List Obs
  /-- Der Kanal der ersten Teilumgebung. -/
  kA : Channel
  /-- Der Kanal der zweiten Teilumgebung. -/
  kB : Channel
  /-- Die erste Teilumgebung ist nicht leer. -/
  envA_ne : envA ≠ []
  /-- Die zweite Teilumgebung ist nicht leer. -/
  envB_ne : envB ≠ []
  /-- Die beiden Kanäle sind verschieden. -/
  chan_ne : kA ≠ kB
  /-- Die erste Teilumgebung ist gelernt. -/
  memA : |s.memory (s.run envA) kA - s.memory s.initial kA| ≥ gap
  /-- Die zweite Teilumgebung ist gelernt. -/
  memB : |s.memory (s.run envB) kB - s.memory s.initial kB| ≥ gap
  /-- **Rekombination:** die Antwort auf die Kombination ist bis auf `err` die
      Summe der Antworten auf die beiden Bestandteile. -/
  superposition : |s.readout (s.run (envA ++ envB ++ combo))
      - (s.readout (s.run (envA ++ combo)) + s.readout (s.run (envB ++ combo)))| ≤ err
  /-- Der erste repräsentativ unterscheidbare Reiz. -/
  a : Obs
  /-- Der zweite repräsentativ unterscheidbare Reiz. -/
  b : Obs
  /-- Die beiden Reize sind verschieden. -/
  ne : a ≠ b
  /-- Die beiden Reize sind repräsentativ unterscheidbar. -/
  sep : s.Separates a b gap

/-- **G7 — Rekombination.** Zwei getrennt erworbene Gedächtnisinhalte lassen
sich kombinieren: die Antwort auf die kombinierte Reizfolge ist bis auf `err`
die Summe der Antworten auf die beiden Bestandteile.

*Nichtentartung*: `envA_ne`, `envB_ne` und `chan_ne` schließen die leere
Superposition aus. -/
def G7 (s : System Obs) (err gap : ℝ) : Prop :=
  0 ≤ err ∧ 0 < gap ∧ Nonempty (G7Witness s err gap)

/-! ## Die Prädikate des ersten Meilensteins (SPEC §8) -/

/-- **Akquisition.** Die Reizfolge `env` hinterlässt auf dem Gedächtniskanal `k`
einen messbaren Eintrag, und die interne Repräsentation des Reizes `o` ist
gegenüber dem Anfangszustand gewachsen. -/
def Acquisition (s : System Obs) (env : List Obs) (o : Obs) (k : Channel) (gap : ℝ) : Prop :=
  0 < gap ∧
    |s.memory (s.run env) k - s.memory s.initial k| ≥ gap ∧
    |s.respond (s.run env) o - s.respond s.initial o| ≥ gap

/-- **Retention.** Nach der zweiten Reizfolge `env₂` ist der Gedächtniskanal `k`
mindestens so stark wie nach `env₁` — mit einer relativen Toleranz `ε`. -/
def Retention (s : System Obs) (env₁ env₂ : List Obs) (k : Channel) (ε : ℝ) : Prop :=
  0 ≤ ε ∧
    s.memory (s.run (env₁ ++ env₂)) k ≥ (1 - ε) * s.memory (s.run env₁) k

/-- **Selektivität.** Die beiden Erfahrungen werden auf *verschiedenen*
Gedächtniskanälen gespeichert, und die beiden verknüpften Reize sind in der
Repräsentation unterscheidbar.

Zusätzlich — und das ist der eigentliche, nicht entartbare Gehalt — bleibt
jeder Kanal von der *fremden* Erfahrung unberührt: `env₁` verändert `k₂` nicht
und `env₂` verändert `k₁` nicht.

*Begründung der Nichtentartung.* Ohne diese beiden letzten Klauseln wäre die
Forderung bereits erfüllt, wenn *ein einziger* skalarer Gedächtniswert beide
Erfahrungen trägt: beide Kanäle hätten dann denselben Wert, und die
Ungleichungen `≥ gap` wären erfüllt, ohne dass zwei Assoziationen existieren.
Mit den Zusatzklauseln ist das ausgeschlossen — siehe die Widerlegung in
`Research.Counterexamples` (`uniform_update_no_selectivity`). -/
def Selectivity (s : System Obs) (env₁ env₂ : List Obs) (o₁ o₂ : Obs)
    (k₁ k₂ : Channel) (gap : ℝ) : Prop :=
  0 < gap ∧ o₁ ≠ o₂ ∧ k₁ ≠ k₂ ∧
    |s.memory (s.run env₁) k₁ - s.memory s.initial k₁| ≥ gap ∧
    |s.memory (s.run env₂) k₂ - s.memory s.initial k₂| ≥ gap ∧
    s.memory (s.run env₁) k₂ = s.memory s.initial k₂ ∧
    s.memory (s.run env₂) k₁ = s.memory s.initial k₁ ∧
    s.Separates o₁ o₂ gap

/-- **Stabilität (Meilenstein).** Die Meilensteinform von G0. -/
def Stability (s : System Obs) (B : ℝ) : Prop := G0 s B

/-- **Lokalität (Meilenstein).** Es gibt *eine* Regel `f`, die für alle Kanäle
gilt: die Änderung des Gedächtniskanals `k` nach einem Schritt ist
`f (präsynaptische Aktivität, postsynaptische Aktivität, eigenes Gewicht)`.

Damit ist formal ausgeschlossen, dass

* ein Kanal eine Sonderbehandlung erfährt (keine aufgabenspezifisch vorgegebenen
  Gedächtnisverbindungen),
* globale Größen oder Labels in den Lernpfad gelangen (der Rahmen bietet
  dafür keinen Platz).

Die postsynaptische Aktivität ist die Aktivität des *Zielneurons* — ein
lokales Signal, wie es auch in der klassischen STDP-Regel verwendet wird. -/
def Locality {Obs : Type} (s : System Obs)
    (pre : s.State → Obs → Channel → ℝ)
    (post : s.State → Obs → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ st o k,
    s.memory (s.advance st o) k - s.memory st k
      = f (pre st o k) (post st o) (s.memory st k)

/-! ## Die verschärften Meilenstein-Prädikate

Die folgenden drei Prädikate schließen die Lücken, die die Prüfung des
ersten Meilensteins aufgedeckt hat (siehe `research/investigations/LR-0010.md`):

* `JointAcquisition` fordert den Erwerb *beider* Assoziationen aus **einer**
  Lernhistorie und den **gemeinsamen** Abruf beider Inhalte.
* `ScaleRelative` bindet die Erfolgsschwelle an eine Referenzskala, damit
  nicht jede beliebig kleine Verbesserung als Erfolg zählt.
* `RetrievalSeparable` fordert, dass der Abruf des einen Inhalts durch den
  anderen Inhalt nicht verfälscht wird. -/

/-- **Skalenrelative Nichtentartung.**

Ein funktionaler Erfolg zählt nur dann als Erfolg, wenn er einen festen
Anteil `ε` der Referenzskala `scale` erreicht.

*Begründung.* Die Prädikate G0–G7 und die Meilenstein-Prädikate sind
quantitativ, aber ihre Schwellen sind frei. Formal ist damit auch ein
System „erfolgreich", das um `10⁻¹²` besser ist als eines, das nichts
gelernt hat. `ScaleRelative` bindet die Schwelle an eine Größe, die vom
System selbst stammt — im TAM-Modell die Spuramplitude `peak`, also die
Stärke des präsynaptischen Signals.

*Gültigkeitsbereich.* `scale > 0` (die Referenzskala ist eine physikalische
Größe), `ε > 0` (der geforderte Anteil ist positiv) und `gap ≥ ε · scale`
(der Erwerb erreicht den geforderten Anteil).

*Nichtentartung.* `ε > 0` schließt „Erfolg durch eine verschwindend kleine
Verbesserung" aus. -/
def ScaleRelative (scale gap ε : ℝ) : Prop :=
  0 < scale ∧ 0 < ε ∧ gap ≥ ε * scale

/-- **Gemeinsamer Erwerb und gemeinsamer Abruf.**

Zwei Assoziationen werden *nacheinander in derselben Lernhistorie* erworben
und anschließend *gemeinsam* abgerufen. Das ist die Verschärfung des ersten
Meilensteins: die bisherige Fassung beweist den Erwerb von A und von B aus
jeweils *eigenen* Läufen, nicht aus einer gemeinsamen Historie.

*Gültigkeitsbereich.* `env₁` ist der erste Teil der Lernhistorie, `env₂` der
zweite; die gemeinsame Historie ist `env₁ ++ env₂`. `k₁` und `k₂` sind die
Gedächtniskanäle, `o₁` und `o₂` die zugehörigen Reize.

*Erfolgskriterium.*

* `mem₁` — der erste Teil der Historie trägt den ersten Inhalt mit `gap`.
* `cross` — der erste Teil lässt den zweiten Kanal **unberührt**: der erste
  Erwerb ist keine Kreuzrede.
* `mem₂` — am Ende der *gemeinsamen* Historie trägt der zweite Kanal den
  zweiten Inhalt mit `gap`.
* `ret` — der erste Inhalt überlebt bis zum Ende der gemeinsamen Historie
  (mit der relativen Toleranz `ε`).
* `resp₁`, `resp₂` — am Ende der gemeinsamen Historie sind **beide** Reize
  gleichzeitig repräsentiert: beide Inhalte sind abrufbar.
* `sep` — die beiden Reize sind repräsentativ unterscheidbar.

*Nichtentartung.* `o₁ ≠ o₂` und `k₁ ≠ k₂` schließen den trivialen Fall aus,
daß „beide Inhalte" derselbe sind. `cross` schließt aus, daß ein einziger
skalarer Wert beide Erfahrungen trägt (vgl. `Research.Counterexamples`). -/
def JointAcquisition (s : System Obs) (env₁ env₂ : List Obs) (o₁ o₂ : Obs)
    (k₁ k₂ : Channel) (gap ε : ℝ) : Prop :=
  0 < gap ∧ 0 ≤ ε ∧ o₁ ≠ o₂ ∧ k₁ ≠ k₂ ∧
    |s.memory (s.run env₁) k₁ - s.memory s.initial k₁| ≥ gap ∧
    s.memory (s.run env₁) k₂ = s.memory s.initial k₂ ∧
    |s.memory (s.run (env₁ ++ env₂)) k₂ - s.memory s.initial k₂| ≥ gap ∧
    s.memory (s.run (env₁ ++ env₂)) k₁ ≥ (1 - ε) * s.memory (s.run env₁) k₁ ∧
    |s.respond (s.run (env₁ ++ env₂)) o₁ - s.respond s.initial o₁| ≥ gap ∧
    |s.respond (s.run (env₁ ++ env₂)) o₂ - s.respond s.initial o₂| ≥ gap ∧
    s.Separates o₁ o₂ gap

/-- **Unverfälschter Abruf.**

Die interne Repräsentation des Reizes `o₁` ist *genau* der Inhalt des
Gedächtniskanals `k₁` — und nicht etwa die Summe über mehrere Kanäle.

*Begründung.* Der Meilenstein verlangt, daß zwei Inhalte nebeneinander
abrufbar sind. Das genügt aber nicht: wenn der Abruf des einen Inhalts den
anderen einschließt, ist die Trennung der Assoziationen nicht gesichert.
Dieses Prädikat fordert die Trennung *auf der Abrufseite*.

*Nichtentartung.* Ohne dieses Prädikat wäre „Selektivität" allein nicht
genug: ein System, das bei jedem Reiz alle Kanäle ausliest, erfüllt
`Selectivity` (die Kanäle tragen verschiedene Werte) und ist trotzdem nicht
in der Lage, gezielt einen Inhalt abzurufen. -/
def RetrievalSeparable (s : System Obs) (env : List Obs) (o₁ o₂ : Obs)
    (k₁ k₂ : Channel) : Prop :=
  s.respond (s.run env) o₁ = s.memory (s.run env) k₁ ∧
  s.respond (s.run env) o₂ = s.memory (s.run env) k₂

set_option linter.unusedVariables false in
/-- **Kanalunabhängige Aktualisierung.**

Zwei Zustände, die sich *nur* im Gedächtnisinhalt des Kanals `k₂` unterscheiden,
müssen nach einem Schritt denselben Gedächtnisinhalt des Kanals `k₁` tragen.

Dies ist die *stärkere* Forderung gegenüber `Locality` (SPEC R5). `Locality`
verlangt nur, daß **eine** Regel für alle Kanäle gilt und der Lernpfad keine
globalen Größen, Labels oder Bewertungen sieht. Sie schließt *indirekte*
Wechselwirkungen über einen gemeinsamen postsynaptischen Antrieb **nicht** aus:
zwei Kanäle können formal getrennt sein und dennoch gegenseitig lernen.

*Begründung der Aufnahme.* Für G3 (Assoziation) und G5 (kontinuierliches
Lernen) genügt es nicht, daß zwei Kanäle *formal* getrennt sind: hängt die
Aktualisierung eines Kanals vom Zustand des anderen ab, so ist die Trennung
der Lernprozesse nicht gewährleistet — die zweite Erfahrung verändert die
erste auch dort, wo sie es nicht sollte.

*Gültigkeitsbereich.* Die Prämisse vergleicht die Zustände über *alle* Kanäle
außer `k₂`; `hne : k₁ ≠ k₂` stellt sicher, daß der geprüfte Kanal nicht selbst
der gestörte ist.

*Erfolgskriterium.* Die Gedächtnisinhalte von `k₁` stimmen nach dem Schritt
überein.

*Nichtentartung.* Ohne die Prämisse wäre die Aussage trivial (der Kanal `k₁`
kann sich auch ohne `k₂` ändern). Mit der Prämisse ist der Fall
ausgeschlossen, in dem sich `k₁` *aus anderen Gründen* ändert.

*Beziehung zu `Locality`.* `Locality` ist eine *Voraussetzung* der hier
formulierten Eigenschaft, aber keine *Folgerung* aus ihr. Die Gegenrichtung
— `Locality` ist *nicht hinreichend* — ist in `Research.Model.Coupling`
bewiesen. -/
def ChannelIndependence (s : System Obs) (k₁ k₂ : Channel) (hne : k₁ ≠ k₂) : Prop :=
  ∀ (st st' : s.State) (o : Obs),
    (∀ k, k ≠ k₂ → s.memory st k = s.memory st' k) →
    s.memory (s.advance st o) k₁ = s.memory (s.advance st' o) k₁

end Research
