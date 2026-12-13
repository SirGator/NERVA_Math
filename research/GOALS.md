# Funktionale Sollzustände G0–G20

Die Grundziele G0–G7 stehen in [Goals.lean](lean/Research/Goals.lean).
Die zusätzlichen Tests G8–G20 sind erste, eng abgegrenzte Spezifikationen.
Ein bestandener Test belegt jeweils die genannte Funktion im geprüften Modell.
Der gemeinsame Erwerb aller Fähigkeiten im laufenden NERVA-Netz ist offen.

[Gemeinsame Erreichbarkeit und Grenzen](investigations/LR-0061.md) ·
[Stärkere Repräsentation und Übertragung](investigations/LR-0007.md)

> **Leitprinzip.** Kein Sollzustand ist von konkreten STDP-Regeln,
> Neuronentypen, Gewichten oder Netzwerkstrukturen abhängig. Alle Prädikate
> sind formuliert über die funktionale Oberfläche `Research.System`
> (`lean/Research/Framework.lean`): Anfangszustand, elementarer Schritt,
> interne Repräsentation, Gedächtnisinhalt, abgegebene Größe. Konkrete
> Realisierungen sind *Instanzen* des Rahmens, nicht Voraussetzungen der
> Spezifikation.

## Übersicht

| ID | Fähigkeit | Kurzform | Lean-Prädikat | Status |
|---|---|---|---|---|
| G0 | Stabilität | beschränkte Dynamik | `G0 s B` | spezifiziert |
| G1 | Repräsentation | unterscheidbare Repräsentationen | `G1 s gap` | spezifiziert |
| G2 | Gedächtnis | persistente Zustandsänderung | `G2 s d` | spezifiziert |
| G3 | Assoziation | selektive Verknüpfung | `G3 s gap` | spezifiziert |
| G4 | Vorhersage | Antizipation | `G4 s err gap` | für vier kontextabhängige Folgen konstruiert |
| G5 | Kontinuierliches Lernen | Erwerb ohne Verlust | `G5 s gap` | spezifiziert |
| G6 | Generalisierung | Übertragung | `G6 s gap` | spezifiziert |
| G7 | Rekombination | Superposition | `G7 s err gap` | konstruiert für disjunkte und eindeutig abdeckbare überlappende Reize |
| G8 | Selektives Arbeitsgedächtnis | Schreiben, Leeren, Halten und Abruf an k unabhängig beschreibbaren Plätzen. | [`G8`](lean/Research/Cognitive/WorkingMemory.lean) | Referenzspeicher bewiesen |
| G9 | Lernstabilität bei korrigierbarem Wissen | Ein alter Eintrag bleibt erhalten, ein zweiter ist nach jeder Protokollgeschichte in beide Richtungen revidierbar. | [`G9`](lean/Research/Cognitive/Metaplasticity.lean) | Metaplastisches Paar bewiesen |
| G10 | Hierarchische Repräsentationen | Ein Grobcode trennt zwei Klassen invariant, ein Feincode trennt ihre Varianten. | [`G10`](lean/Research/Cognitive/Composition.lean) | über G11 konstruiert |
| G11 | Abstraktion und Konzeptbildung | Die zuerst fehlende Hierarchie entsteht nach Training und erhält beide Merkmale auch an der ausgelassenen Kombination. | [`G11`](lean/Research/Cognitive/Abstraction.lean) | Merkmalsmodell bewiesen |
| G12 | Kausaler Wissenserwerb | Eine feste Eingriffsfolge trennt direkte Wirkung und gemeinsame Ursache für beide verborgenen Ausgangswerte. | [`G12`](lean/Research/Cognitive/Causality.lean) | zwei Eingriffe genügen |
| G13 | Selektive Aufmerksamkeit | Der Kontext wählt eine von zwei Komponenten unabhängig vom jeweiligen Ablenker. | [`G13`](lean/Research/Cognitive/Attention.lean) | Kontextwechsel notwendig |
| G14 | Intrinsische Exploration | Ein lokal lernbarer Bereich erhält Vorrang vor Bekanntem und konstant hoher Abweichung. Nach Beherrschung sinkt sein Antrieb. | [`G14`](lean/Research/Cognitive/Curiosity.lean) | Fenstermodell bewiesen |
| G15 | Zielbildung | Nach zwei unterschiedlichen Erfahrungen entstehen aus Gleichstand gegensätzliche stabile Präferenzen. | [`G15`](lean/Research/Cognitive/GoalFormation.lean) | Zustandstrennung notwendig |
| G16 | Mehrstufige Handlungsplanung | Zwei Aktionen sind vorab ablesbar und werden in der geforderten Reihenfolge ausgeführt. | [`G16`](lean/Research/Cognitive/Planning.lean) | Zweischrittbeispiel bewiesen |
| G17 | Logische Rekombination | Zwei erworbene Beiträge werden bei allen vier ungesehenen Abfragen gemäß XOR kombiniert. | [`G17`](lean/Research/Cognitive/Composition.lean) | additive Grenze bewiesen |
| G18 | Selbstständige Fehlerkorrektur | Nach Beobachtung einer Wirkung liegt der Fehler innerhalb der Toleranz. Eine richtige Prognose bleibt richtig. | [`G18`](lean/Research/Cognitive/Metacognition.lean) | Antwortänderung notwendig |
| G19 | Erkennen eigener Wissenslücken | Eine interne Rückfrage trennt zutreffende und klar fehlerhafte Prognosen. | [`G19`](lean/Research/Cognitive/Metacognition.lean) | G1 notwendig |
| G20 | Funktionale Selbstorganisation | Aus Gleichstand entsteht für jede Präsentationsreihenfolge eine stabile eindeutige Zuordnung zu verschiedenen Ausgängen. | [`G20`](lean/Research/Cognitive/Metacognition.lean) | Asymmetrie notwendig |

## Der Rahmen `Research.System`

Vor der Einzelbetrachtung: alle Ziele teilen sich denselben Rahmen.

```lean
structure System (Obs : Type) where
  State   : Type
  initial : State
  advance : State → Obs → State     -- Schritt: Zustand + Reiz → Zustand
  reading : Obs → ℝ                 -- Messwert eines Reizes (Umwelt, nicht System)
  respond : State → Obs → ℝ         -- interne Repräsentation
  memory  : State → Channel → ℝ     -- Gedächtnisinhalt
  readout : State → ℝ               -- abgegebene Größe
```

`advance` erhält den Zustand und den Reiz. Die Signatur hat keinen
gesonderten Bewertungseingang. Welche Informationen die Reize und die
lokalen Größen tatsächlich enthalten, ist pro Modell zu prüfen.

`System.run` verarbeitet eine Reizfolge. `System.Reachable` umfasst alle
so erreichbaren Zustände. G1 genügt ein einzelner Trennzeuge. G0 umfasst
alle erreichbaren Zustände. Bei den übrigen Tests bestimmen die jeweiligen
Quantoren, welche Vorgeschichten und Fortsetzungen zählen.

## G0 — Stabilität

**Ziel.** Beschränkte, dauerhaft funktionsfähige Netzwerkdynamik.

**Formales Prädikat.**

```lean
def G0 (s : System Obs) (B : ℝ) : Prop :=
  0 < B ∧
    (∀ st, s.Reachable st → |s.readout st| ≤ B) ∧
    (∀ st, s.Reachable st → ∀ k, |s.memory st k| ≤ B) ∧
    (∀ st, s.Reachable st → ∀ o, |s.respond st o| ≤ B)
```

**Gültigkeitsbereich.** Alle erreichbaren Zustände `st` — also alle Zustände,
die unter *irgendeiner* Reizfolge entstehen können, unabhängig von deren
Länge und Reihenfolge.

**Beobachtbares Erfolgskriterium.** Es existiert eine Konstante `B > 0`, für
die Ausgabe, sämtliche Gedächtniskanäle und sämtlichen internen
Repräsentationen betragsmäßig höchstens `B` sind.

**Notwendige Annahmen.** `B > 0`. Die Schranke ist eine *Aussage über alle
Reizfolgen*; eine Konstruktion, die nur für eine vorgegebene Sequenz stabil
ist, erfüllt G0 nicht.

**Grenze des Kriteriums.** Das Nullsystem erfüllt G0 mit B = 1
(`rigid_is_stable`). Unbeschränktes Wachstum scheitert an G0
(`growing_not_G0`). Eine zusätzliche Funktionsprüfung ist erforderlich.

**Erreichbarkeit.** Bei gleichzeitig geforderter Stabilität müssen
die beobachtbaren Abstände in die Schranke passen
(`G0_G1_gap_le`, `G0_G2_gap_le`, `G0_G5_gap_le`).

**Erhaltung.** G0 ist per Konstruktion erhalten: `G0.local_step` zeigt, dass ein
stabiler Zustand stabil bleibt.

**Robustheit.** Die Aussage ist invariant unter der Wahl der Reizfolge; sie ist
damit von vornherein robust gegenüber der Reihenfolge der Eingänge.

**Bekannte Kopplungen.** G0 ∧ G1 ⇒ `gap ≤ 2·B`; G0 ∧ G2 ⇒ `d ≤ 2·B`;
G0 ∧ G5 ⇒ `gap ≤ 2·B`. Wer hohe Auflösung fordert, muss die Schranke anheben.

## G1 — Repräsentation

**Ziel.** Unterscheidbare interne Repräsentationen sensorischer Informationen.

**Formales Prädikat.**

```lean
structure G1Witness (s : System Obs) (gap : ℝ) where
  a   : Obs
  b   : Obs
  ne  : a ≠ b
  sep : s.Separates a b gap          -- ∃ st, Reachable st ∧ |respond st a − respond st b| ≥ gap

def G1 (s : System Obs) (gap : ℝ) : Prop :=
  0 < gap ∧ Nonempty (G1Witness s gap)
```

**Gültigkeitsbereich.** Die interne Repräsentation `respond st o` eines
*erreichbaren* Zustands `st` bezüglich des Reizes `o`.

**Beobachtbares Erfolgskriterium.** Zwei verschiedene Reize `a ≠ b` unterscheiden
sich in ihrer internen Repräsentation um mindestens `gap > 0` in einem
erreichbaren Zustand.

**Notwendige Annahmen.** `gap > 0`. `reading` ist Teil der *Umwelt*, nicht des
Systems: die Repräsentation ist ein Zustandsattribut, kein Reizattribut.

**Ausschluss trivialer oder degenerierter Lösungen.** `ne : a ≠ b` schließt den
Vergleich mit sich selbst aus; `0 < gap` schließt „alle Reize sind gleich" aus
(Widerlegung: `constant_response_no_G1`, `rigidSystem`). Die Trennschärfe ist
quantitativ, nicht bloß „verschieden": die Ziele G4, G5, G6, G7 verlangen
intern bereits eine *repräsentativ unterscheidbare* Reizpaarung (`sep`).

**Erreichbarkeit / Erhaltung / Robustheit.** G1 ist die Grundlage von G3–G7:
Assoziation, Vorhersage, Generalisierung und Rekombination verlangen jeweils
ausdrücklich `sep` als Feld ihrer Zeugenstruktur. Ein System ohne G1 kann diese
Ziele nicht erfüllen — formal in `Research.Dependencies` als
`G3_implies_G1`, `G4_implies_G1`, `G5_implies_G1`, `G6_implies_G1`,
`G7_implies_G1`.

**Zuverlässigkeit.** [GoalsStrong.lean](lean/Research/GoalsStrong.lean)
ergänzt zwei Varianten. `G1strong` verlangt dasselbe Paar in jedem erreichbaren
Zustand. `G1after` erlaubt ein festes Trainingspräfix und prüft dann sämtliche
Fortsetzungen. Ein Messfehler von höchstens ε je Antwort kostet höchstens 2ε
Trennabstand. `G6stable` prüft die Übertragung direkt am Trainingsende und nach
jedem weiteren Schritt. Die ursprünglichen Definitionen bleiben erhalten.

## G2 — Gedächtnis

**Ziel.** Persistente, erfahrungsabhängige Zustandsänderungen mit abrufbarer
Wirkung.

**Formales Prädikat.**

```lean
structure G2Witness (s : System Obs) (d : ℝ) where
  env     : List Obs
  k       : Channel
  changed : |s.memory (s.run env) k - s.memory s.initial k| ≥ d
  persists : ∀ tail : List Obs,
    |s.memory (s.run (env ++ tail)) k - s.memory s.initial k| ≥ d

def G2 (s : System Obs) (d : ℝ) : Prop :=
  0 < d ∧ Nonempty (G2Witness s d)
```

**Gültigkeitsbereich.** Der Gedächtnisinhalt `memory st k` des Kanals `k` über
alle Zustände, die nach der Erfahrung `env` und *jeder* Fortsetzung
`env ++ tail` entstehen.

**Beobachtbares Erfolgskriterium.** Eine Reizfolge verändert einen
Gedächtniskanal um mindestens `d > 0` gegenüber dem Anfangszustand — und der
Unterschied überdauert jede weitere Erfahrung.

**Notwendige Annahmen.** `d > 0`. Erreichbarkeit ist implizit gefordert:
`G2_requires_reachable_change` zeigt, dass G2 einen *erreichten* Zustand mit
Abweichung vom Anfang voraussetzt.

**Ausschluss trivialer oder degenerierter Lösungen.** `0 < d` schließt die
Verwechslung von „unverändert" mit „gemerkt" aus (Widerlegung:
`frozen_memory_no_G2`, `brittleSystem` — letzteres ändert sich zwar, verliert
die Änderung aber sofort wieder). Die `persists`-Klausel schließt das
flüchtige Gedächtnis aus.

**Erhaltung.** Die `persists`-Klausel ist die Erhaltungsbedingung: nicht nur
unmittelbar nach der Erfahrung, sondern nach *beliebiger* Fortsetzung bleibt
der Kanal um `d` vom Anfangszustand entfernt. Das ist bewusst stärker als
„unverändert nach der Erfahrung" — unverändert könnte auch Zufall sein.

> [LR-0011](investigations/LR-0011.md) zeigt den Verlust von A unter
> wiederholtem B. [LR-0061](investigations/LR-0061.md) zeigt zusätzlich,
> dass im TAM bei positiver Schwelle eine einheitliche Pause nach jeder
> Lerngeschichte alle Gewichte löscht. Erst dieser zweite Nachweis
> schließt sämtliche möglichen G2-Zeugen aus.

**Robustheit.** Der Betrag misst eine Mindestentfernung zum Start. Er
kann bei einer Umkehr des Vorzeichens erhalten bleiben.

**Abhängigkeit.** G5 (kontinuierliches Lernen) impliziert G2 mit derselben
Schwelle `gap` (`G5_implies_G2`).

## G3 — Assoziation

**Ziel.** Selektive Verknüpfung zusammenhängender Informationen.

**Formales Prädikat.** `G3Witness s gap` mit den Feldern:

| Feld | Bedeutung |
|---|---|
| `env₁ ≠ env₂` | zwei verschiedene Lernumgebungen |
| `p₁ ≠ p₂` | zwei verschiedene Abrufkontexte |
| `a ≠ b` | zwei verschiedene verknüpfte Reize |
| `k₁ ≠ k₂` | zwei verschiedene Gedächtniskanäle |
| `resp₁` | unter `p₁` antwortet das System anders als unter `p₂` (erste Erfahrung) |
| `resp₂` | dasselbe für die zweite Erfahrung |
| `mem₁`, `mem₂` | beide Kanäle tragen ihre Erfahrung |
| `sep` | die verknüpften Reize sind repräsentativ unterscheidbar |

**Gültigkeitsbereich.** Paare von (Lernumgebung, Abrufkontext, Kanal).

**Beobachtbares Erfolgskriterium.** Die Antwort des Systems unter zwei
verschiedenen Abrufkontexten unterscheidet sich um mindestens `gap` — und zwar
*getrennt* für beide Erfahrungen.

**Notwendige Annahmen.** `gap > 0`; zwei verschiedene Kanäle.

**Ausschluss trivialer oder degenerierter Lösungen.** Die Kombination aus
`env_ne`, `probe_ne`, `stim_ne`, `chan_ne` und `gap > 0` schließt die
trivialen Lösungen aus: derselbe Kontext, derselbe Kanal, Vergleich mit sich
selbst, verschwindende Schwelle. Die beiden Antwortvergleiche dürfen nach
beiden Lerngeschichten gleich ausfallen.

**Erreichbarkeit und Erhalt.** G3 impliziert G1 (`G3_implies_G1`).
`G3_implies_G2_exists` belegt eine messbare Änderung. Die Klauseln
`mem₁` und `mem₂` prüfen jeweils nur den Zustand unmittelbar nach der
zugehörigen Erfahrung. Das Gegenbeispiel aus [LR-0061](investigations/LR-0061.md)
zeigt, dass G2 scheitern kann.

## G4 — Vorhersage

**Ziel.** Antizipation zukünftiger sensorischer Zustände.

**Formales Prädikat.**

```lean
structure G4Witness (s : System Obs) (err gap : ℝ) where
  env : List Obs
  env_ne : env ≠ []
  predicts : ∀ pre next rest, env = pre ++ next :: rest →
    |s.readout (s.run pre) - s.reading next| ≤ err
  a, b : Obs
  ne  : a ≠ b
  sep : s.Separates a b gap
```

**Gültigkeitsbereich.** Jedes Präfix `pre` einer Umgebung `env`; der
vorherzusagende nächste Reiz `next` ist der Messwert `reading next` der
Umgebung.

**Beobachtbares Erfolgskriterium.** Der Zustand nach `pre` gibt den nächsten
Reiz mit absolutem Fehler höchstens `err` voraus.

**Notwendige Annahmen.** `err ≥ 0`; `gap > 0`; eine nichtleere Umgebung.

**Grenze des Kriteriums.** Die Trennung betrifft `respond`, die
Vorhersage dagegen `readout`. Eine konstante Ausgabe kann eine einzelne
passende Folge treffen. Ein belastbarer Versuch benötigt verschiedene
Fortsetzungen und entsprechend unterscheidbare Präfixe.

**Notwendige Bedingung an die Umwelt.** `G4_reading_bound` beschränkt bei
G0 und G4 die Messwerte der geprüften Folge auf `|reading next| ≤ B + err`.

**Robustheit.** Der Fehler ist eine Schranke, keine Gleichheit; Rauschen ist
zulässig.

**Erreichbarkeit.** [LR-0036](investigations/LR-0036.md) belegt
vier unterschiedliche Folgen im selben gelernten Modell mit
`G4 s 1 4` und exakter Vorhersage nach zwei Kontextreizen.
Ein ungezeigter Zeitversatz liefert zusätzlich `G6 s 4`.
Bei denselben vier Kontextfolgen bestätigt [LR-0037](investigations/LR-0037.md)
die native Vorhersage mit lokal gebildeten Afferenzen.

## G5 — Kontinuierliches Lernen

**Ziel.** Erwerb neuer Informationen bei Erhalt bestehender Informationen.

**Prüfprotokoll.** `G5Witness s gap` benennt zwei Eingabefolgen, zwei
verschiedene Kanäle und zwei unterscheidbare Reize. Gemessen wird jeweils
der Betrag der Abweichung vom Anfangswert mit positiver Marge `gap`.

| Prüfzeitpunkt | Kanal 1 | Kanal 2 |
|---|---|---|
| Nach `env₁` | mindestens `gap` | offen |
| Nach `env₁ ++ env₂` | mindestens `gap` | mindestens `gap` |
| Nach jeder weiteren Fortsetzung | mindestens `gap` | offen |

**Grenze des Kriteriums.** G5 verlangt zwei verschiedene Kanäle.
Der zweite muss am gemeinsamen Prüfpunkt verändert sein. Ob er vor der
zweiten Erfahrung noch leer war, ist damit offen. Für den ersten Kanal
bleibt der **Betrag** der Abweichung vom Anfang nach jeder Fortsetzung
mindestens gap. Das Vorzeichen kann wechseln. G9 prüft einen geschützten
positiven Inhalt und die Revision eines anderen Kanals gesondert.

[LR-0038](investigations/LR-0038.md) prüft in Rust den Erhalt
zweier unveränderter Kontextfolgen beim Umlernen zweier
anderer Folgen unter voller Kontaktquote.

**Abhängigkeiten.** G5 impliziert G2 (`G5_implies_G2`) und G1
(`G5_implies_G1`). Im TAM gilt G5 für eine positive Marge genau bei
Schwelle null (`Research.Tam.G5_iff_zero`).

## G6 — Generalisierung

**Ziel.** Übertragung gelernter Zusammenhänge auf unbekannte Eingaben.

**Formales Prädikat.**

```lean
structure G6Witness (s : System Obs) (gap : ℝ) where
  train : List Obs
  a, b, c : Obs
  a_in  : a ∈ train
  b_in  : b ∈ train
  c_out : c ∉ train
  ne     : a ≠ b
  sep    : s.Separates a b gap
  closer : s.CloserTo a b c gap
```

**Gültigkeitsbereich.** Die Trainingsumgebung `train` und ein Reiz `c`, der
*nicht* in ihr vorkommt.

**Beobachtbares Erfolgskriterium.** Der unbekannte Reiz `c` ist der
Repräsentation von `a` um mindestens `gap` näher als der von `b`:
`|respond c − respond a| + gap ≤ |respond c − respond b|`.

**Notwendige Annahmen.** `gap > 0`; `a ≠ b`; beide eingeprägten Reize müssen
tatsächlich in `train` vorkommen.

**Grenze des Kriteriums.** Bei positiver Marge ist ein Gleichstand
ausgeschlossen. `c` fehlt zwar in `train`, kann aber bereits in der
Vorgeschichte des Zustands für `CloserTo` aufgetreten sein. Auch der
Trennzeuge für G1 darf aus einer anderen Geschichte stammen.

**Verschärfung.** [G6stable](lean/Research/GoalsStrong.lean) verlangt die
Abstandsungleichung direkt nach `train` und nach jeder Fortsetzung. Die
Dreiecksungleichung sichert an denselben Zeitpunkten die Trennung von
`a` und `b`. So folgen G6 und G1after mit derselben Marge.

## G7 — Rekombination

**Ziel.** Bildung neuer Zusammenhänge aus bereits erworbenen Informationen.

**Formales Prädikat.**

```lean
structure G7Witness (s : System Obs) (err gap : ℝ) where
  envA, envB, combo : List Obs
  kA, kB : Channel
  envA_ne, envB_ne : envA ≠ [] ∧ envB ≠ []
  chan_ne : kA ≠ kB
  memA : |s.memory (s.run envA) kA - s.memory s.initial kA| ≥ gap
  memB : |s.memory (s.run envB) kB - s.memory s.initial kB| ≥ gap
  superposition : |s.readout (s.run (envA ++ envB ++ combo))
      - (s.readout (s.run (envA ++ combo)) + s.readout (s.run (envB ++ combo)))| ≤ err
  a, b : Obs
  ne  : a ≠ b
  sep : s.Separates a b gap
```

**Gültigkeitsbereich.** Paare von getrennt erworbenen Teilumgebungen und ein
zusätzlicher Kontext.

**Beobachtbares Erfolgskriterium.** Die Antwort auf die Kombination ist bis
auf `err` die **Summe** der Antworten auf die beiden Bestandteile.

**Notwendige Annahmen.** `err ≥ 0`; `gap > 0`.

**Grenze des Kriteriums.** Die Lernfolgen sind nicht leer und ändern
verschiedene Kanäle. `sep` belegt eine Reiztrennung. Eine konstante
Nullausgabe kann die Summengleichung dennoch erfüllen. G17 verlangt
positive und negative Antworten auf vier ungesehene Paarproben.

**Erreichbarkeit.** G7 impliziert G1 (`G7_implies_G1`).
Das reduzierte Modell aus [LR-0035](investigations/LR-0035.md) erfüllt
`G7 s 0 1` mit zwei separat erworbenen, disjunkten Reizen und einem
gemeinsamen Reiz, der in beiden Lernumgebungen fehlt.
[LR-0039](investigations/LR-0039.md) konstruiert `G7 s 0 1`
für zwei Reize mit gemeinsamer Quelle und eindeutiger
irredundanter Abdeckung.
[LR-0040](investigations/LR-0040.md) weist nach, dass frühere
Sinnesreize im selben gelernten Zustand zwischen verschiedenen
Zerlegungen derselben Nutzquellen unterscheiden können.
[LR-0041](investigations/LR-0041.md) verknüpft diesen Abruf
mit dem Erwerb einer neuen Stütze im selben laufenden System.
[LR-0042](investigations/LR-0042.md) zeigt den Erhalt dieses Abrufs
beim bestätigten Austausch einer Quelle in einem vollständig belegten Pool.

## G8–G20 im Versuch

Die folgenden Prüfbedingungen ergänzen die Erfolgskriterien der Übersicht.
Bei Tests mit positiver Marge ist diese vor der Prüfung festzulegen. G8 und
G14 benutzen diskrete Werte. Die Auswertung vergleicht Antworten desselben
Systems. Die Herkunft der Eingabesignale und der Ausschluss einer darin
versteckten externen Bewertung sind je Modell separat zu belegen.

**G8 · Selektives Arbeitsgedächtnis.** k ≥ 1, feste Kanäle und Reizarten, leerer Start, Codes −1, 0 und +1. Prüft die Kontrolle des Abrufs und die Unversehrtheit der anderen Plätze.

**G9 · Lernstabilität bei korrigierbarem Wissen.** Zwei Kanäle, positive Marge, je n gleichgerichtete Reize und beliebige Haltezeit. Die Korrekturrichtung wird an der Wirkung der Evidenz geprüft.

**G10 · Hierarchische Repräsentationen.** Zwei binäre Merkmale, getrennte Abfragen, positiver Mindestabstand. Vermeidet den Verlust aller Details bei der Klassenbildung.

**G11 · Abstraktion und Konzeptbildung.** Drei Ecken des Quadrats im Training, vierte Ecke in beiden Abfragen ungesehen. Verbindet Erwerb, Übertragung und Erhalt.

**G12 · Kausaler Wissenserwerb.** Binäres Modell mit konstantem C je Versuch und positiver Entscheidungsmarge. Isoliert den Informationsgewinn einer Intervention.

**G13 · Selektive Aufmerksamkeit.** Alle vier Eingabepaare und beide Kontextreize am selben Ausgangszustand. Prüft einen wirksamen Wechsel des Lesers.

**G14 · Intrinsische Exploration.** Vergleich lokaler Fensterwerte für drei Quellen nach beliebiger Vorgeschichte. Die Rangfolge ist ein Test für internen Antrieb, die Motorentscheidung bleibt offen.

**G15 · Zielbildung.** Beide Optionen fehlen in den Episoden, beliebig viele neutrale Warteschritte. Prüft einen intern ablesbaren Zielunterschied.

**G16 · Mehrstufige Handlungsplanung.** Zwei gegensätzliche Routen mit gleichen Auslösern und beliebiger Wartezeit. Prüft die minimale zeitliche Bindung eines Plans.

**G17 · Logische Rekombination.** Positive Marge um null, beide Teile im Training, mindestens eine Antwort anfangs null. Trennt exakte Addition von einer nichtadditiven Verknüpfung.

**G18 · Selbstständige Fehlerkorrektur.** Zwei verschiedene Reize und eine positive Lücke zur Fehlerschwelle. Prüft die Selektivität der Korrektur.

**G19 · Erkennen eigener Wissenslücken.** Beide Fälle im selben Zustand, Bereich und Fehlergrenzen vorgegeben. Prüft kalibrierte Unsicherheit vor der nächsten Beobachtung.

**G20 · Funktionale Selbstorganisation.** Mindestens zwei Eingänge und Ausgänge, beliebige Wiederholungen der Trainingsreize. Der Test legt die siegreiche Permutation nicht fest.

### Gemeinsame Erreichbarkeit

[JointReachability.lean](lean/Research/Integration/JointReachability.lean)
unterscheidet den gleichzeitigen Erfolg (`JointReachable`), seinen Erhalt
bei allen endlichen Fortsetzungen (`JointPersistent`) und den Erwerb zuvor
fehlender Fähigkeiten (`JointLearning`). Ein Test ist ein Prädikat am
aktuellen Zustand eines festen Systems. Auch Zwischenzeitpunkte zählen.

Die Konjunktion globaler Zielprädikate kann verschiedene Trainingsgeschichten
verwenden. Für einen gemeinsamen Versuch müssen die konkreten Proben,
Eingänge und Schwellen vorab feststehen. Statische Randbedingungen wie G0
werden separat geprüft. Bei G8 zählt die Fähigkeit zum Schreiben und Löschen,
bei G9 die Fähigkeit zur Korrektur. Ein bestimmter überschreibbarer Wert
muss dabei nicht für immer unverändert bleiben.

## Meilenstein-Prädikate (SPEC §8)

Der erste Meilenstein verwendet fünf Prädikate aus `Research.Goals`.
Der Erwerb wird für beide Lernfolgen einzeln geprüft.

| Prädikat | Bedeutung |
|---|---|
| `Acquisition s env o k gap` | die Reizfolge hinterlässt einen messbaren Eintrag **und** die interne Repräsentation wächst |
| `Retention s env₁ env₂ k ε` | nach `env₂` ist `k` mindestens so stark wie nach `env₁` (relative Toleranz `ε`) |
| `Selectivity s env₁ env₂ o₁ o₂ k₁ k₂ gap` | verschiedene Kanäle **und** keine Kreuzrede zwischen den Kanälen **und** unterscheidbare Reize |
| `Stability s B` | die Meilensteinform von G0 |
| `Locality s pre post f` | *eine* Regel für alle Kanäle: die Kanaländerung ist `f (prä, post, eigenes Gewicht)` |

Die `Selectivity`-Definition ist **verschärft** gegenüber einer naheliegenden
naiven Fassung: Sie verlangt zusätzlich

```lean
s.memory (s.run env₁) k₂ = s.memory s.initial k₂   -- env₁ stört k₂ nicht
s.memory (s.run env₂) k₁ = s.memory s.initial k₁   -- env₂ stört k₁ nicht
```

Ohne diese beiden Klauseln wäre die Forderung bereits erfüllt, wenn *ein
einziger* skalarer Gedächtniswert beide Erfahrungen trägt. Mit ihnen ist das
ausgeschlossen — die Widerlegung steht in `Research.Counterexamples`
(`uniform_update_no_selectivity`).

`Locality` ist formal zugespitzt: es existiert **eine** Funktion `f` für **alle**
Kanäle. Damit sind aufgabenspezifisch vorgegebene Gedächtnisverbindungen
(R5) und der Weg einer externen Evaluation in den Lernpfad (R8) ausgeschlossen.
Die postsynaptische Aktivität ist die Aktivität des *Zielneurons* — ein lokales
Signal wie in der klassischen STDP-Regel.

> **Präzisierung zu R5** (`LR-0012`). `Locality` garantiert **keine**
> Unabhängigkeit der Lernprozesse. Zwei Kanäle, die auf dasselbe postsynaptische
> Neuron synapsieren, beeinflussen sich über dessen Aktivität — das ist lokal
> und damit erlaubt, aber es ist *Kopplung*. Der Satz `locality_not_sufficient`
> beweist formal, dass ein System `Locality` erfüllen und
> `ChannelIndependence` dennoch verletzen kann. Für G3 und G5 ist daher eine
> **zusätzliche** Forderung nötig (siehe unten).

## Zusätzliche Forderungen (aus `LR-0010` bis `LR-0012`)

Die folgenden Prädikate sind aus den Beanstandungen der Prüfung entstanden.
Sie sind **keine** neuen Sollzustände, sondern Zusatzforderungen an die
Modellierung und an die Meilensteinformulierung.

| Prädikat | Bedeutung | Herkunft |
|---|---|---|
| `ScaleRelative scale gap ε` | der Erwerb erreicht einen festen Anteil `ε` der Referenzskala `scale` | `LR-0010` |
| `JointAcquisition s env₁ env₂ o₁ o₂ k₁ k₂ gap ε` | beide Assoziationen aus **einer** Lernhistorie, gemeinsamer Abruf, kanalreiner Abruf | `LR-0010` |
| `RetrievalSeparable s env o₁ o₂ k₁ k₂` | der Abruf von `o₁` ist *exakt* der Inhalt von `k₁` | `LR-0010` |
| `ChannelIndependence s k₁ k₂ hne` | die Aktualisierung von `k₁` hängt nicht vom Zustand von `k₂` ab | `LR-0012` |
| `NoDurableRetention s k env` | *negative* Form der `persists`-Klausel von G2 | `LR-0011` |

### `ScaleRelative` — die Schwellen sind nicht mehr frei

```lean
def ScaleRelative (scale gap ε : ℝ) : Prop :=
  0 < scale ∧ 0 < ε ∧ gap ≥ ε * scale
```

`gap`, `d` und `err` sind in G0–G7 frei wählbar; damit ist auch ein System
„erfolgreich", das um `10⁻¹²` besser ist als eines, das nichts gelernt hat.
`ScaleRelative` bindet die Schwelle an eine Größe, die vom System selbst
stammt — im TAM die Spuramplitude `peak`. `ε > 0` schließt den Erfolg durch
eine verschwindend kleine Verbesserung aus. Für die Meilensteinparameter ist
`ε = 1/2` erreichbar (`milestone_joint_concrete`).

### `ChannelIndependence` — die stärkere Forderung

```lean
def ChannelIndependence (s : System Obs) (k₁ k₂ : Channel) (hne : k₁ ≠ k₂) : Prop :=
  ∀ (st st' : s.State) (o : Obs),
    (∀ k, k ≠ k₂ → s.memory st k = s.memory st' k) →
    s.memory (s.advance st o) k₁ = s.memory (s.advance st' o) k₁
```

Zwei Zustände, die sich *nur* im Gedächtnisinhalt von `k₂` unterscheiden,
müssen nach einem Schritt denselben Inhalt von `k₁` tragen. Die Prämisse
verhindert, dass sich `k₁` aus anderen Gründen ändert.

Diese Forderung ist **nicht** aus `Locality` ableitbar, und sie ist im TAM
**verletzt** (`milestone_channel_dependent`). Ihre Erreichbarkeit ist offen —
sie ist das Gegenstand der offenen Punkte O-6.

### `NoDurableRetention` — die negative Form von G2s Erhaltung

```lean
def NoDurableRetention (s : System Obs) (k : Channel) (env : List Obs) : Prop :=
  ∀ d > 0, ∃ tail : List Obs,
    |s.memory (s.run (env ++ tail)) k - s.memory s.initial k| < d
```

Zu *jedem* positiven Schwellwert gibt es eine Fortsetzung, unter der der
Gedächtnisinhalt darunter fällt. Das ist die Negation der `persists`-Klausel
von G2 — und sie ist im TAM für `theta > 0` erfüllt
(`tam_no_durable_retention_A`).

## Abhängigkeiten zwischen den Zielen

Ein Pfeil bedeutet „impliziert“. [Dependencies.lean](lean/Research/Dependencies.lean)
speichert Paare in der Reihenfolge (Voraussetzung, Ziel).
[Die semantische Prüfung](lean/Research/Integration/CognitiveDependencies.lean)
beweist die Implikation für jede gespeicherte Kante und jeden Pfad
(`Research.edge_sound`, `Research.Depends.sound`). Die Schwelle bleibt gleich.
Das folgt zusätzlich zur Azyklizität.

```mermaid
graph LR
  G1["G1 · Repräsentation"]
  G2["G2 · Gedächtnis"]
  G3["G3 · Assoziation"]
  G4["G4 · Vorhersage"]
  G5["G5 · Kontinuierliches Lernen"]
  G6["G6 · Generalisierung"]
  G7["G7 · Rekombination"]
  G10["G10 · Hierarchie"]
  G11["G11 · Abstraktion"]
  G13["G13 · Aufmerksamkeit"]
  G15["G15 · Zielbildung"]
  G16["G16 · Planung"]
  G19["G19 · Wissenslücken"]
  G20["G20 · Selbstorganisation"]
  G3 --> G1
  G4 --> G1
  G5 --> G1
  G5 --> G2
  G6 --> G1
  G7 --> G1
  G10 --> G1
  G11 --> G10
  G11 --> G6
  G13 --> G1
  G15 --> G1
  G16 --> G1
  G19 --> G1
  G20 --> G1
```

**Bedingte Verbindung.** G8 mit zwei verschiedenen Plätzen erfüllt G9
mit einer Schreibwiederholung und Marge eins (`Research.G8.implies_G9`).
Im Graphen ohne Zusatzannahmen bleiben außerdem G0, G12, G14, G17 und G18 isoliert. Fehlende Pfeile
lassen die jeweilige Frage grundsätzlich offen.

**Gegenbeispiele.** Die früheren Kanten G2 ⇒ G1 und G3 ⇒ G2 entfallen.
Ein dauerhaft gesetztes Bit kann mit konstanten Antworten einhergehen.
Bei G3 genügt eine Änderung, die ein Leerschritt wieder löscht.
`G3_implies_G2_exists` belegt allein diese messbare Änderung. Auch G16 ⇒ G8
und G12 ⇒ G4 bei Vorhersagefehler null scheitern in den angegebenen
[Vergleichsmodellen](lean/Research/Integration/Counterexamples.lean).

## Notwendige Bedingungen im Überblick

Aus `Research.Necessary` (Untersuchung `LR-0004`):

| Satz | Aussage |
|---|---|
| `G0_G1_gap_le` | G0 ∧ G1 ⇒ `gap ≤ 2·B` |
| `G0_G2_gap_le` | G0 ∧ G2 ⇒ `d ≤ 2·B` |
| `G0_G5_gap_le` | G0 ∧ G5 ⇒ `gap ≤ 2·B` |
| `G0_local_update_bound` | G0 ⇒ ein lokaler Schritt ändert einen Kanal höchstens um `2·B` |
| `G0_local_readout_bound` | G0 ⇒ ein lokaler Schritt ändert die Ausgabe höchstens um `2·B` |
| `G4_reading_bound` | G0 ∧ G4 ⇒ `|reading next| ≤ B + err` |
| `G2_requires_reachable_change` | G2 ⇒ ein erreichter Zustand weicht vom Anfang ab |
| `Locality_no_cross_talk` | Lokalität ⇒ keine Kanalkreuzrede |
| `Locality_update_determined` | Lokalität ⇒ die Kanalaktualisierung ist vollständig bestimmt |
| `constant_response_no_G1` | konstante Antwort ⇒ kein G1 |
| `frozen_memory_no_G2` | eingefrorenes Gedächtnis ⇒ kein G2 |

Die beiden `G0_local_*`-Sätze sind die Rückführungsbrücke zwischen globaler
und lokaler Analyse: Stabilität ist global formuliert, impliziert aber eine
lokale Aussage über *jeden einzelnen* Schritt. Damit lässt sich Stabilität an
lokalen Regeln prüfen, ohne den globalen Zustandsraum zu enumerieren.

## Offene Punkte dieses Katalogs

| ID | Offener Punkt | Zuständige Untersuchung |
|---|---|---|
| O-1 | Erhalt der Trennung nach einer Einübungsphase im nativen Netz | [LR-0007](investigations/LR-0007.md) |
| O-2 | Quantitative Mindestwerte für `gap`, `d`, `err` — derzeit frei wählbar, ohne Bindung an eine physikalische Skala | `LR-0007` |
| O-3 | G4 ∧ G6 bei flexiblen Zeitabständen und neuen Reizfamilien | [LR-0036](investigations/LR-0036.md) |
| O-4 | Ob `Selectivity` ohne die `sep`-Klauseln (nur Kreuzrede-Ausschluss) bereits ausreicht | `LR-0006` |
| O-5 | Kontextabhängige Verallgemeinerung jenseits der geprüften vier Folgen und Wahl zwischen mehreren irredundanten Zerlegungen | `ROADMAP.md`, Meilenstein M2 |
| O-6 | Erreichbarkeit von `ChannelIndependence` — existiert überhaupt eine lokale Regel, die die Lernkanäle entkoppelt? | `LR-0012` (O-3), `ROADMAP.md` M3 |
| O-7 | Wie bleibt eine selbst erworbene Zuordnung bei Überlappung revidierbar? | `ROADMAP.md` M2 |
| O-8 | Welche gemischten Folgen ohne lange Pausen erzwingen Vergessen? | [LR-0061](investigations/LR-0061.md) |
