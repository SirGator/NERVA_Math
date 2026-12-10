# GOALS — Der Katalog der funktionalen Sollzustände G0–G7

Dieses Dokument ist die **vollständige Spezifikation** der acht funktionalen
Fähigkeiten, die NERVA erreichen soll. Jeder Sollzustand ist formal in
[`lean/Research/Goals.lean`](lean/Research/Goals.lean) definiert; dieses
Dokument beschreibt die *Bedeutung* der Definition, ihren Geltungsbereich,
die beobachtbaren Erfolgskriterien, die notwendigen Annahmen, den Ausschluss
degenerierter Lösungen sowie die Bedingungen für Erreichbarkeit, Erhaltung und
Robustheit.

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

Der Rahmen enthält **keinen** Platz für eine externe Bewertung: `advance` sieht
nur Zustand und Reiz. Damit sind die Rahmenbedingungen R1–R4, R6 und R8 des
[`SPEC.md`](SPEC.md) **strukturell** gesichert — eine Implementierung, die
Rückpropagation, eine globale Verlustfunktion, ein Belohnungssignal oder ein
Label bräuchte, lässt sich in diesem Rahmen überhaupt nicht ausdrücken. Das ist
der erste formal überprüfte Punkt des SPEC: nicht die Regeln, sondern der
Rahmen selbst zeigt die Einhaltung der Randbedingungen.

Eine Reizfolge wirkt über `System.run`; `System.Reachable` ist die Menge aller
unter irgendeiner Reizfolge erreichbaren Zustände. **Alle** Ziele quantifizieren
über `System.Reachable` — nicht nur über den Anfangszustand. Das ist der Grund, warum
die Ziele nicht durch einen einzelnen günstigen Moment erfüllt sind.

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

**Ausschluss trivialer oder degenerierter Lösungen.** `0 < B` schließt das
triviale Nullsystem aus. Die Forderung nach einer Schranke — statt z. B. „das
System bleibt endlich" — schließt das unbeschränkt wachsende System aus
(Widerlegung: `growingSystem` in `Research.Counterexamples`).

**Erreichbarkeit.** G0 ist eine Voraussetzung vieler anderer Ziele: repräsentierte
Distanzen, gemerkte Beträge und erworbene Maße müssen *in* die Schranke passen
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

**Bekannte Schwäche der gegenwärtigen Formulierung.** G1 verlangt
Unterscheidbarkeit in *mindestens einem* erreichbaren Zustand. Die stärkere
Forderung — Unterscheidbarkeit in *jedem* erreichbaren Zustand — ist als
Folgeuntersuchung `LR-0007` vorgemerkt und noch **nicht** bewiesen.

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

> **Befund aus `LR-0011`.** Diese Klausel ist im TAM-Modell für `theta > 0`
> **unerfüllbar**: die zuerst gelernte Assoziation fällt nach endlich vielen
> Schritten exakt auf Null (`abSeq_wA_zero`, `tam_no_durable_retention_A`).
> G2 verlangt also von einem lernenden System mehr als das TAM-Modell leisten
> kann — die Klausel ist damit *scharf*, nicht zu streng.

**Robustheit.** Die Formulierung ist quantitativ und damit tolerant gegenüber
Rauschen; sie fordert keine exakte Reproduktion.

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
selbst, verschwindende Schwelle. Die getrennten `resp₁`/`resp₂` verhindern
zusätzlich, dass eine einzige globale Antwort beide Erfahrungen „trägt".

**Erreichbarkeit.** G3 setzt G1 voraus (`sep` als Feld) und impliziert G1
(`G3_implies_G1`); es benötigt außerdem G2 für die Gedächtnisanteile
(`G3_implies_G2_exists`).

**Erhaltung / Robustheit.** Die `mem₁`/`mem₂`-Klauseln verlangen, dass die
Assoziation *über die Zeit* auf einem eigenen Kanal getragen wird.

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

**Ausschluss trivialer oder degenerierter Lösungen.** `err ≥ 0` macht einen
negativen Fehler unmöglich; die `sep`-Klausel schließt aus, dass „Vorhersage"
durch eine konstante Ausgabe erfüllt wird — eine konstante Ausgabe kann
höchstens *einen* Reizwert vorhersagen und ist dann mit `sep` unvereinbar
(`constant_response_no_G1`).

**Notwendige Bedingung an die Umwelt.** `G4_reading_bound`: Aus G0 und G4 folgt
`|reading next| ≤ B + err`. Vorhersage setzt also *beschränkte Reizmessungen*
voraus — eine Randbedingung an die Umgebung, nicht an das System.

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

**Formales Prädikat.** `G5Witness s gap` mit:

* `env₁`, `env₂` — zuerst und danach gelernt;
* `k₁ ≠ k₂` — verschiedene Kanäle;
* `mem₁` — die erste Erfahrung ist gelernt;
* `mem₁₂` — die erste Erfahrung ist **nach** dem Erwerb der zweiten noch da;
* `mem₂` — die zweite Erfahrung ist zusätzlich gelernt;
* `persists` — die erste Erfahrung überdauert jede weitere Fortsetzung;
* `sep` — repräsentativ unterscheidbare Reize.

**Gültigkeitsbereich.** Sequenzen von Lernumgebungen; der entscheidende
Punkt ist der *Zustand nach der zweiten* Umgebung.

**Beobachtbares Erfolgskriterium.** Nach `env₁ ++ env₂` gilt: Kanal `k₁` trägt
die erste Erfahrung **und** Kanal `k₂` die zweite — beides mit `gap`.

**Notwendige Annahmen.** `gap > 0`; `k₁ ≠ k₂`.

**Ausschluss trivialer oder degenerierter Lösungen.** `chan_ne` verhindert, dass
„zwei Erfahrungen" auf demselben Kanal gespeichert werden — das wäre nur eine
Erfahrung. Die `mem₁₂`/`persists`-Klauseln verhindern, dass die zweite
Erfahrung die erste überschreibt.

**Erhaltung.** `persists` ist die Erhaltungsklausel; sie ist quantitativ und
über alle Fortsetzungen formuliert.

[LR-0038](investigations/LR-0038.md) prüft in Rust den Erhalt
zweier unveränderter Kontextfolgen beim Umlernen zweier
anderer Folgen unter voller Kontaktquote.

**Abhängigkeiten.** G5 impliziert G2 (`G5_implies_G2`) und G1
(`G5_implies_G1`). G5 ist damit das stärkste der „Lern"-Ziele im Sinne der
Vorbedingungen: es trägt die Gedächtnis- und Repräsentationsanforderungen
in sich.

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

**Ausschluss trivialer oder degenerierter Lösungen.** `c_out : c ∉ train`
schließt aus, dass „Generalisierung" nur Wiederholung des Gelernten ist. Die
*relative* Formulierung von `System.CloserTo` schließt die triviale Lösung aus, in der
`c` von *beiden* Reizen gleich weit entfernt ist — das wäre keine
Übertragung, sondern Nichtwissen.

**Erreichbarkeit.** G6 setzt G1 voraus (`sep`) und impliziert G1
(`G6_implies_G1`).

**Robustheit.** Die Aussage ist quantitativ und verlangt eine *Mindest*
Überlegenheit von `a` gegenüber `b`.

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

**Ausschluss trivialer oder degenerierter Lösungen.** `envA_ne`, `envB_ne` und
`chan_ne` schließen die leere Superposition aus (etwa: Kombination zweier
leerer Umgebungen ist trivial die Summe leerer Beiträge). Die `sep`-Klausel
verlangt zusätzlich, dass die beteiligten Reize repräsentativ unterscheidbar
sind — sonst könnte die Superposition durch Zufall zustande kommen.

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

## Meilenstein-Prädikate (SPEC §8)

Der erste Meilenstein besteht aus sechs Prädikaten, die alle in
`Research.Goals` definiert sind:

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

Bewiesen in `Research.Dependencies` (Untersuchung `LR-0006`):

```text
G5 ⇒ G2      G5 ⇒ G1      G3 ⇒ G1      G3 ⇒ G2 (existenziell)
G4 ⇒ G1      G6 ⇒ G1      G7 ⇒ G1
```

`dependencyEdges` enthält diese acht Kanten; die Azyklizität ist formal
bewiesen. Ein *strikter* Rückschluss (etwa G1 ⇒ G2) wird **nicht** behauptet —
die Richtung ist durchweg von den reicheren Zielen zu den ärmeren.

| Abhängigkeit | Lean-Satz |
|---|---|
| G5 ⇒ G2 | `G5_implies_G2` |
| G5 ⇒ G1 | `G5_implies_G1` |
| G3 ⇒ G1 | `G3_implies_G1` |
| G3 ⇒ G2 | `G3_implies_G2_exists` |
| G4 ⇒ G1 | `G4_implies_G1` |
| G6 ⇒ G1 | `G6_implies_G1` |
| G7 ⇒ G1 | `G7_implies_G1` |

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
| O-1 | G1 in der stärkeren Form „unterscheidbar in *jedem* erreichbaren Zustand" | `LR-0007` |
| O-2 | Quantitative Mindestwerte für `gap`, `d`, `err` — derzeit frei wählbar, ohne Bindung an eine physikalische Skala | `LR-0007` |
| O-3 | G4 ∧ G6 bei flexiblen Zeitabständen und neuen Reizfamilien | [LR-0036](investigations/LR-0036.md) |
| O-4 | Ob `Selectivity` ohne die `sep`-Klauseln (nur Kreuzrede-Ausschluss) bereits ausreicht | `LR-0006` |
| O-5 | Kontextabhängige Verallgemeinerung jenseits der geprüften vier Folgen und Wahl zwischen mehreren irredundanten Zerlegungen | `ROADMAP.md`, Meilenstein M2 |
| O-6 | Erreichbarkeit von `ChannelIndependence` — existiert überhaupt eine lokale Regel, die die Lernkanäle entkoppelt? | `LR-0012` (O-3), `ROADMAP.md` M3 |
| O-7 | Die Zuordnung Reiz → Gedächtniskanal ist in allen bisherigen Modellen *vorgegeben*; wie sie entsteht, ist formal unberührt | `ROADMAP.md` M2 |
| O-8 | Gilt das unausweichliche Vergessen (`LR-0011`) auch bei gemischten Reizfolgen? | `LR-0011` (O-1) |
