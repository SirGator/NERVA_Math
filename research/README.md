# NERVA Research — mathematische Forschung am lokalen Lernen

Dieser Ordner ist der **eigenständige Forschungsbereich** von NERVA. Er
untersucht NERVA nicht als Programmierobjekt, sondern als mathematisches
System: Welche funktionalen Fähigkeiten besitzt ein Netzwerk, das
ausschließlich aus *lokalen* Regeln lernt? Welche Mechanismen sind dafür
notwendig, welche sind überflüssig, und wo liegen die prinzipiellen Grenzen?

Lean ist dabei nicht nur Werkzeug der Beweiskontrolle, sondern das
Forschungsinstrument: Definitionen, Notwendigkeitsaussagen, Unmöglichkeits-
nachweise und Existenzbeweise werden formal geführt und sind damit
maschinell nachprüfbar.

> **Maßgebliche Dokumente**
> * [`SPEC.md`](SPEC.md) — verbindliche Anforderungen und Rahmenbedingungen
> * [`GOALS.md`](GOALS.md) — der Katalog der funktionalen Sollzustände G0–G20
> * [`KNOWLEDGE_MAP.md`](KNOWLEDGE_MAP.md) — die mathematische Wissenskarte
> * [`STATUS.md`](STATUS.md) — der aktuelle Forschungsstand
> * [`ROADMAP.md`](ROADMAP.md) — priorisierte Aufgaben und Meilensteine

## Kontextabhängige Erfahrung

[LR-0090-H](investigations/LR-0090-H.md) untersucht gleiche
Aktionskopien bei verschiedenen Wirkungsursachen, gepaarte
Interventionen und robuste Zeitfenster für den beobachteten Effekt.
Das additive Paarmodell erklärt, wann eine gekreuzte Wirkung
die anfängliche Präferenz erhält und vertauschte Wirkungen die
erworbene Präferenzänderung umkehren.

[LR-0090-G](investigations/LR-0090-G.md) prüft, wann gleiche
lokale Beobachtungen Laufzeiten gleich halten und wie Schrittgrenzen
die Differenz über mehrere Beobachtungsfenster begrenzen.

[LR-0090-F](investigations/LR-0090-F.md) untersucht die Wirkung
von Laufzeit und Leckfaktor auf die Integration zweier Impulse.
Die Modelltests prüfen Störreserven beim Schwellenvergleich
und den Verlust positiver Zustandsunterschiede im Spike-Code.

[LR-0090-E](investigations/LR-0090-E.md) formalisiert den Übergang
von adressierten Signalen über beobachtete Codes zur robusten
Auslese und funktionalen Verwendung. Die
[Modelltests](validation/CheckCapacityAudit.lean) prüfen unter
anderem Duplikate und Verlust durch Zeitaggregation.

[LR-0090-C/D](investigations/LR-0090-C-D.md) untersucht
Gewichtsumverteilung bei konstantem Budget und die Auswahl
einer Antwort aus lokalem Kontext. Zwölf
[Modelltests](validation/CheckEnsembleContext.lean) prüfen
Konkurrenz, Stille und gezielte Pfadunterbrechung.

[LR-0090-B](investigations/LR-0090-B.md) untersucht lokale
Aktivitätsregulation. Die [Modelltests](validation/CheckRateControl.lean)
prüfen die Schrittbegrenzung, den Zugang schwacher Signale und den
Einfluss der absoluten Eingangsstärke auf die Absenkung der Schwelle.

[LR-0090-A](investigations/LR-0090-A.md) untersucht laterale Hemmung
bei veränderter Reichweite, Laufzeit und Stärke. Die fünf
Vergleichsmodelle trennen Rekrutierung, Ausfall schwacher Signale und
die Störreserve beim Abruf. [34 Modelltests](validation/CheckLateral.lean)
prüfen unter anderem die Erhaltung der Kontaktgrade und die
Entscheidungsgrenzen.

Die [Folgefragen zu LR-0090 bis LR-0093](ROADMAP.md#wahrnehmung-und-kontext)
verbinden die bisherigen Modellgrenzen mit den geplanten Versuchen
zu Hemmung, Aktivitätsregulation, Spezialisierung und Gedächtnis.

[LR-0089](investigations/LR-0089.md) prüft die Symmetrie zweier
gekoppelter Empfängerbänke, ein Gegenbeispiel zu festen Kontaktbudgets
und lokale Schwellenanpassung bei konkurrierenden Signalen.

[LR-0088](investigations/LR-0088.md) untersucht lokale Hintergrundspuren,
räumlichen Kontrast und die Grenzen einer gemeinsamen Ausleseschwelle.
Der Modellvergleich behandelt Raster und neue Debian-Aufnahmen getrennt.

[LR-0087](investigations/LR-0087.md) untersucht die Wahl einer
Handlung in verschiedenen Situationen. Die
[mathematische Zuordnung](validation/Conditioning.md) umfasst
Gedächtniszeiten, Ablauf und Unterbrechung von Schleifen, die
Helligkeitsgrenze tonischer Muster sowie Modelle zur sensorischen
und regionalen Dimensionierung.

## Erfahrungsabhängige Handlungsauswahl

Die [motorische Gegenhemmung in Baby-1](investigations/Baby1MotorRace.md)
hängt von beiden synaptischen Laufzeiten, dem Vorlauf des Motor-Spikes
und dem Abstand zum Rivalenquorum ab. Die Prüfung umfasst die
Schwelle für einzelne Ankünfte bei ruhender Hemmzelle.
Die [Analyse der Ankunftspakete](investigations/Baby1MotorInput.md)
bestimmt die Schwellreserve im passiven Modell und prüft, wann
gleiche Ladung bei veränderten Ankunftszeiten verschiedene Spikes ergibt.

[LR-0086](investigations/LR-0086.md) untersucht NDM-1 und Baby-0.
Die [82 Sätze und 34 Kleinsttests](validation/ActionChoice.md)
grenzen Effekte lokaler Erwartungen, motorischer Adaptation und
nachwirkender Hemmung ein. Die Größenstudie prüft einen gesonderten
Aufbau mit begrenzter Zahl innerer Kontakte.

## NDM-0 im fortgesetzten Lauf

[LR-0085](investigations/LR-0085.md) prüft, welche Aussagen sich aus
fünf Befunden am selben Verlauf ableiten lassen. Die
[18 Sätze und 14 Beispiele](validation/Integrated.md) behandeln
Fortsetzung, Zeitfenster, eigenen Erwerb und Erhalt sowie die
Paarung nach Netz- und Umgebungsstart.

## Lokale Stabilisierung und Exploration

[LR-0084](investigations/LR-0084.md) trennt ausgehende und eingehende
Gewichtsbudgets, begrenzte Schwellen und die Bedingungen für einen
erhaltenen Einzelbeitrag. Die [Referenzmodelle und Prüfungen](validation/LocalDynamics.md)
untersuchen außerdem Konsolidierung, dendritische Integration, Wiederkehr,
selektive Weiterleitung, Aktionskopien und Gewöhnung. Eine begrenzte
Gewichtssumme kann mit Stille, Pendeln oder Enthemmung einhergehen.

## Verdrahtung, Überlappung und Zeitfenster

[LR-0081](investigations/LR-0081.md) untersucht Eingangsgrade und
Kontaktbudgets. [LR-0082](investigations/LR-0082.md) trennt private
Eingangsstellen, gemeinsame Anteile und Gesamtdosis.
[LR-0083](investigations/LR-0083.md) vergleicht Zeitfenster und
die Fehlerfortpflanzung in verketteten Zuordnungen. Die
[84 formalen Aussagen und Parameterrechnungen](validation/LinkStudy.md)
grenzen Kontaktmöglichkeiten, Schwellen und Ausleseerfolge voneinander ab.

## Fortgesetzter Erwerb und gleichzeitiger Abruf

[LR-0080](investigations/LR-0080.md) verknüpft Erwerb, Robustheit und
Erhalt über vier Motive. Der [Messabgleich](validation/Ladder.md) prüft
46.080 Maskenzeilen. Die formalen Gegenbeispiele erklären, warum hohe
Einzelraten und richtige Endwerte allein den gemeinsamen Abruf oder
die korrekte Verkettung zweier Schritte offenlassen.

## Ortsfeste Entwicklung und Mustertrennung

[LR-0079](investigations/LR-0079.md) untersucht Wachstum an festen
Positionen und die Trennung ähnlicher Reize. Die verstärkte laterale
Hemmung verfehlte den vorgesehenen Trenngewinn. Ein späterer
Gewichtsschutz erhöhte die Trennung, ein verlässlicher Vorteil beim
gemeinsamen Erwerb blieb offen. Die [Modellgrenzen](validation/Regulation.md)
trennen Aktivität, Identitätserhalt und nutzbare Kapazität.

## Selektivität und Kontakttausch

[LR-0078](investigations/LR-0078.md) verfolgt den ersten Verlust
einer selektiven Antwort und ihre spätere Erholung. Bildung erhöht
in beiden Serien die Mitaktivierung. Abbau führt häufiger zu Stille.
Der geprüfte Tausch verfehlt das Erwerbskriterium.
[Die mathematischen Grenzen](validation/Selectivity.md) verbinden
Impulsstärken, zeitliche Summation und Erhalt derselben Zellkennungen.

## Räumliche Entwicklung mit begrenzten lokalen Ressourcen

[LR-0077](investigations/LR-0077.md) vergleicht lokale Kontakt- und
Zeitänderungen mit einer festen Schaltung. In beiden Serien verfehlte
die kombinierte Entwicklung das gemeinsame Erwerbskriterium. Eine
[bedingte Schranke](validation/AESM.md) erklärt, warum eine neue Zelle
mit einem einzigen schwachen Startkontakt dauerhaft stumm bleiben kann.

## Zeit, Neuerwerb und räumliche Allometrie

[LR-0075](investigations/LR-0075.md) prüft zeitliche Übertragung und
Erwerb getrennt. Der frühe Zugang im 512-Zellen-Gewebe blieb aus.
Im konstruierten Vier-Zellen-Versuch stimmten die aus Endgewichten
abgeleiteten Vorhersagen für 128 neue Entscheidungen mit den Messungen
überein. [Zeitmodell und Grenzen](validation/Temporal.md).

[LR-0076](investigations/LR-0076.md) verbindet Dichte, Laufzeiten,
Kontaktbudgets und die Lösbarkeit optionaler Regionsbeziehungen.
Die distale Übertragung zeigte sowohl Stille trotz Ankünften als auch
Deckeneffekte. [Allometrie und Grenzen](validation/Allometry.md).

## Neuronale Dimensionierung und regionale Abhängigkeit

[LR-0074](investigations/LR-0074.md) verbindet formale Kapazitätsgrenzen
mit einer vorher festgelegten Zeit- und Größenprognose. Der
[Abgleich](validation/Scaling.md) ordnet die Modellannahmen und die
Grenzen der Messung jedem Satz zu.

## Sensorische Auflösung und Rückkopplung

[LR-0073](investigations/LR-0073.md) untersucht die Rekonstruktion von
Bildfolgen, lokale Selektion, die Konsolidierung in Ruhe und den Transfer
auf neue Handlungsfolgen. Der [Abgleich](validation/Perception.md)
trennt die Wirkung räumlicher Vorstruktur von lernbarer Generalisierung.

## Entwicklung im räumlichen Gewebe

[LR-0072](investigations/LR-0072.md) untersucht stetige Zugangsanteile,
begrenzte Vorräte, gerichtete Rückwege und den Verlust einer frühen
Unterscheidung bei fortgesetzter Aktivierung. Der
[Abgleich](validation/Morphogenesis.md) verknüpft die vier Modelle mit
dem Wachstum um eine Schicht im Debian-Versuch.

## Lernbare Generalisierung

[LR-0071](investigations/LR-0071.md) verbindet Bedingungen für trennbare
Ansichten, den Erhalt einer Auswahlreserve und die Korrektur unerwarteter
Wirkungen mit der Debian-Prüfung. Die 13 Module enthalten 55 Sätze.
Die Messungen grenzen die Reichweite der Modellannahmen ein.

## Gemeinsamer Erwerb und Erhalt

[LR-0061](investigations/LR-0061.md) zeigt, wann sich endlich viele
Zustandstests im selben System dauerhaft verbinden lassen. Im
Zwei-Assoziations-Modell gelingt G5 genau bei Schwelle null. Dann
scheitert die in G9 verlangte Korrektur. Ein Paar getrennt adressierter
Kontakte mit vorübergehendem Schutz erfüllt beide Anforderungen.
[LR-0007](investigations/LR-0007.md) untersucht die Trennung nach
beliebigen Fortsetzungen. Die gemeinsame Realisierung von G0–G20
im nativen Netz bleibt offen.

## Die mathematische Wissenskarte

Der Forschungsbereich formalisiert zwei Dinge gleichzeitig: die Regeln, die
NERVA heute implementiert, und die Fähigkeiten, die NERVA erreichen soll. Beides
erzeugt Beweise — aber Beweise sind nicht Erkenntnisse. Aus hunderten
bewiesenen Sätzen lässt sich sonst nicht ablesen, was eine Grundregel ist, was
daraus folgt und was tatsächlich eine neue Erkenntnis über neuronale Systeme
darstellt.

[`KNOWLEDGE_MAP.md`](KNOWLEDGE_MAP.md) schafft diese Übersicht. Sie ordnet das
Wissen **nach Art und Gültigkeit der Aussage**, nicht nach Datei, und beantwortet
die fünf Fragen:

| Frage | Beantwortet durch |
|---|---|
| Was wissen wir? | die katalogisierten Aussagen mit ihrem Geltungsbereich |
| Woher wissen wir es? | der Lean-Verweis je Eintrag |
| Unter welchen Bedingungen gilt es? | Geltungsbereich und Annahmen je Eintrag |
| Was folgt daraus? | die Abhängigkeitsketten von Definition zu Mechanismus |
| Was fehlt dem System? | die Liste der offenen Ziele, Mechanismen und Hypothesen |

### Die sechs Ebenen

| # | Ebene | Frage | Lean |
|---|---|---|---|
| 1 | **Mathematische Grundlagen** | Was ist ein System, ein Zustand, ein Übergang, eine lokale Regel? | `Research.Framework` |
| 2 | **Funktionale Sollzustände** | Was bedeutet Gedächtnis, Lernen, Vorhersage, Generalisierung? | `Research.Goals` |
| 3 | **Allgemeine Systemgesetze** | Welche Eigenschaften folgen unabhängig von einer konkreten Implementierung? | `Research.Necessary`, `Research.Dependencies`, `Research.Counterexamples` |
| 4 | **Mathematische Systemmodelle** | Wie verhalten sich konkrete Kombinationen von Regeln? | `Research.Model.*` |
| 5 | **Forschungserkenntnisse** | Was ist möglich, was ist unmöglich, was ist notwendig? | F-1 … F-11 |
| 6 | **Neue Mechanismen** | Was müssen wir entwickeln, damit das System seine Ziele erreicht? | M-1 … M-11 |

### Die neun Kategorien

Jede Aussage trägt eine Kategorie: **DEF** Definition · **ASM** Annahme ·
**LAW** Allgemeines Gesetz · **NEC** Notwendige Bedingung · **SUF** Hinreichende
Bedingung · **IMP** Unmöglichkeitsnachweis · **HYP** Offene Hypothese ·
**MEC** Mechanismus · **LEM** Hilfssatz.

Ein Hilfssatz ist kein gleichwertiger Beitrag neben einer
Unmöglichkeitsaussage — er ist ihr Träger. Die [Wissenskarte](KNOWLEDGE_MAP.md) zählt
Hilfssätze je Modul und weist die Zahl der katalogisierten Sätze gesondert aus.

Die Versuche zur Symbolbedeutung beginnen mit den
[Informationsgrenzen bei Zeichen und Wirkungen](investigations/LR-0059.md)
und der [Prüfung selbst erzeugter Einzeltasten bei veränderter Belegung](investigations/LR-0060.md).

Die maschinenlesbare Fassung liegt in
[`knowledge/catalog.yaml`](knowledge/catalog.yaml) und ist die Quelle der
Wahrheit; `validation/check_catalog.py` prüft beide Fassungen gegeneinander und
gegen die Lean-Quellen. Der Auflistungsteil der Karte wird aus dem Katalog
erzeugt (`knowledge/render_map.py`) — die Karte kann deshalb nicht
veralten, ohne dass die Prüfung fehlschlägt.

## Beziehung zur Bibliotheksverifikation

Die vorhandene Verifikation in [`../src/NERVA/`](../src/NERVA/) bleibt unverändert und
unabhängig. Sie prüft die *implementierten Regeln* der Rust-Bibliothek. Der
Forschungsbereich prüft *funktionale Fähigkeiten* — und er ist ausdrücklich
nicht an eine konkrete Implementierung gebunden.

| | Bibliotheksverifikation (`../NERVA/`) | Forschungsbereich (`research/`) |
|---|---|---|
| Fragestellung | Ist die implementierte Regel richtig? | Welche Fähigkeiten sind möglich und notwendig? |
| Gegenstand | feste Regeln (STDP, Homöostase, Wettbewerb) | Sollzustände G0–G20, mechanismusunabhängig |
| Ergebnis | Sätze über die konkrete Regel | Notwendigkeits-, Unmöglichkeits- und Erreichbarkeitsaussagen |
| Unabhängigkeit | — | eigene Bibliothek `Research`, eigene Quelldateien |

Beide Bereiche teilen sich nur die Lean-Toolchain und Mathlib.

## Verzeichnisse

| Ordner | Inhalt |
|---|---|
| [`lean/`](lean/) | die Lean-Quellen des Forschungsbereichs (Bibliothek `Research`) |
| [`investigations/`](investigations/) | die Untersuchungsberichte `LR-0001` … |
| [`assumptions/`](assumptions/) | die mathematischen Annahmen A1–A9 |
| [`specifications/`](specifications/) | die formale Spezifikation der Sollzustände |
| [`requirements/`](requirements/) | die Anforderungen an die Forschungstätigkeit (F, B, P) |
| [`interactions/`](interactions/) | Wechselwirkungen zwischen Mechanismen |
| [`reachability/`](reachability/) | Erreichbarkeitsfragen |
| [`counterexamples/`](counterexamples/) | Gegenbeispiele zu widerlegten Hypothesen |
| [`mechanisms/`](mechanisms/) | Kandidaten für neue Mechanismen |
| [`experiments/`](experiments/) | geplante und ausgewertete Experimente |
| [`findings/`](findings/) | die Erkenntnisse F-1 bis F-11 |
| [`proofs/`](proofs/) | der Beweiskatalog (welcher Satz steht wo) |
| [`knowledge/`](knowledge/) | die maschinenlesbare Wissenskarte (`catalog.yaml`) |
| [`validation/`](validation/) | Abgleich Lean ↔ Rust sowie die automatisierten Prüfskripte `check_names.py`, `check_links.py` und `check_catalog.py` |
| [`archive/`](archive/) | abgeschlossene, nicht mehr weiterverfolgte Teile |

## Namenskonvention

Alle Module des Forschungsbereichs liegen im **einen** Lean-Namespace
`Research`; es gibt keine Unter-Namespaces je Modul. `Research.Necessary` ist
also der *Name des Moduls* (der Datei
`lean/Research/Necessary.lean`), **kein** Namespace — ein Satz daraus heißt
`Research.G0_local_update_bound`, nicht `Research.Necessary.G0_local_update_bound`.

Es gibt aber vier bewusst gesetzte Unter-Namespaces:

| Namespace | Zweck |
|---|---|
| `Research.System` | die Zugriffe auf das Rahmen-`System` (`Reachable`, `Separates`, `CloserTo`, `LocalRule`, …) |
| `Research.Tam` | das Zwei-Assoziations-Modell und die weiche Landung |
| `Research.NERVALink` | die Anknüpfung an die Bibliotheksverifikation |
| `Research.G0` | die Sätze, die unmittelbar zu G0 gehören (`G0.local_step`) |

Die ersten drei sind *thematische* Unter-Namespaces; `Research.G0` entsteht
dadurch, dass in `Research/Goals.lean` ein Satz unmittelbar unter dem Namen
des Sollzustands notiert wird.

Zitate in diesem Bereich verwenden daher die tatsächlichen Lean-Namen:

| Schreibweise | Bedeutung |
|---|---|
| `Research.G0_local_update_bound` | vollständiger Lean-Name — im Beweiskatalog und in den Untersuchungsberichten verwendet |
| `Research.Necessary` | das Modul (die Datei), in dem die Deklaration steht |
| `G0_local_update_bound` | Kurzform im Fließtext, unter `open Research` eindeutig |

Die Namen der produktiven Bibliothek liegen entsprechend im Namespace `NERVA`.
Die Bibliotheksdokumente (`docs/LEAN.md`, `docs/bericht/`, `docs/fixes/`)
zitieren sie *modulqualifiziert*, also `NERVA.Learning.STDP.expectedUpdate_eq`. Das ist
kein Lean-Name, sondern eine Lesekonvention: `expectedUpdate_eq` ist die
Deklaration aus dem Modul `src/NERVA/Learning/STDP.lean`; der tatsächliche Lean-Name lautet
`NERVA.expectedUpdate_eq`. Dieselbe Regel gilt für `NERVA.Learning.WeightUpdate.softUpdate`
(→ `NERVA.softUpdate`), `NERVA.Learning.Homeostasis.smoothGate` (→
`NERVA.smoothGate`) und `NERVA.Learning.Competition.effectiveBudget` (→
`NERVA.effectiveBudget`).

### Konvention für Codezitate

Die Lean-Ausschnitte in den Untersuchungsberichten (`investigations/`),
Erkenntnissen (`findings/`) und Spezifikationen sind **Übersichten, nicht
wortgetreue Transkripte** der Quelldateien. Damit die Berichte lesbar bleiben,
gilt:

* Der Beweiskörper wird durch `…` ersetzt.
* Implizite Binder (`{Obs : Type}`) und implizite Typparameter
  (`{p : Params}`) werden weggelassen, wenn sie im Kontext bereits feststehen.
* Binder werden zuweilen gruppiert (`(st target : s.State)` statt
  `(st : s.State) (target : s.State)`).
* `def` und `abbrev` werden nicht unterschieden, sofern nur die Signatur
  wiedergegeben wird.

Die **verbindliche** Fassung jeder Definition und jedes Satzes steht in den
Modulen unter `research/lean/`. Bei Abweichung gilt das Lean-Modul — nicht
der Bericht. Alle in den Berichten genannten Namen lassen sich mit
`#check` auflösen (siehe `validation/README.md`).

## Die Lean-Module

| Modul | Inhalt | Zustand |
|---|---|---|
| `Research.Framework` | der mechanismusunabhängige Rahmen: `System`, `run`, `System.Reachable`, `System.LocalRule` | abgeschlossen |
| `Research.GoalsStrong` | G1 ab dem Start oder nach Training, stabiles G6 | geprüft |
| `Research.Cognitive.*` | Prüfprotokolle G8–G20 und Modellfälle | teilweise realisiert |
| `Research.Scaling.*` | Kapazitäts-, Reichweiten- und Ausdrucksgrenzen | geprüft |
| `Research.Temporal.*` | Zeitliche Integration, Paarung und neuerworbene Fälle | geprüft |
| `Research.Allometry.*` | Räumliche Skalierung und optionale Regionsbeziehungen | geprüft |
| `Research.Conditioning.*` | NDM-2, Kontextlernen, Schleifen und regionale Grenzen | geprüft |
| `Research.ActionChoice.*` | NDM-1 und Baby-0, lokale Handlungsauswahl und Größenkontrollen | geprüft |
| `Research.Integrated.*` | NDM-0, gemeinsame Befunde und Kontrollpaare | geprüft |
| `Research.LocalDynamics.*` | Lokale Gewichtsbudgets, Aktivitätsregulation und Exploration | geprüft |
| `Research.LinkStudy.*` | Grad, private Träger, Zeitfenster und Verkettung | geprüft |
| `Research.Ladder.*` | Robuster Erwerb, fortgesetzte Träger und verkettete Zuordnungen | geprüft |
| `Research.Regulation.*` | Ortsfeste Entwicklung, Mustertrennung, Zeit und lokale Budgets | geprüft |
| `Research.Selectivity.*` | Lokale Konkurrenz, Erhalt im Verlauf, Eingriffe und zeitliche Summation | geprüft |
| `Research.AESM.*` | Lokale Ressourcen, Umbau, Laufzeiten und Gedächtnisschutz | geprüft |
| `Research.Integration.*` | Gemeinsamer Erwerb, Regelvergleich und Abhängigkeitskarte | Kriterien geprüft |
| `Research.Goals` | die Sollzustände G0–G7 und die Meilenstein-Prädikate | abgeschlossen |
| `Research.Dependencies` | bewiesene Abhängigkeiten zwischen den Sollzuständen | abgeschlossen |
| `Research.Necessary` | notwendige Bedingungen und Unmöglichkeitsaussagen | abgeschlossen |
| `Research.Counterexamples` | Gegenbeispiele: starre, brüchige, wachsende, gleichförmige Systeme | abgeschlossen |
| `Research.Model.TwoAssociation` | das Zwei-Assoziations-Modell und der erste Meilenstein | abgeschlossen |
| `Research.Model.SoftLanding` | Übertragung des Meilensteins auf die weiche Landung der Bibliothek | abgeschlossen |
| `Research.Model.Sequential` | vollständiger sequenzieller A/B-Nachweis und maßstabsrelative Nichtentartung | abgeschlossen |
| `Research.Model.Horizon` | Erhaltungshorizont, zwangsläufiges Vergessen, keine dauerhafte Speicherung | abgeschlossen |
| `Research.Model.Coupling` | Kanalkopplung über postsynaptische Aktivität; Lokalität impliziert keine Kanalunabhängigkeit | abgeschlossen |
| `Research.Model.RecruitedRecombination` | G7-Zeuge für disjunkte Stützen und Gegenbeispiel mit überlappender Stütze | abgeschlossen |
| `Research.Model.RecruitedContextPrediction` | Konstruktiver G4-Zeuge und G4 ∧ G6 bei zeitlichem Transfer | abgeschlossen |
| `Research.Model.RecruitedForecastGrowth` | Quellzeitindex und Kontaktbudget der lokal bestätigten Formation | abgeschlossen |
| `Research.Model.RecruitedForecastReplacement` | Erhalt der lokalen Quote beim strukturellen Umlernen | abgeschlossen |
| `Research.Model.RecruitedUniqueCover` | Eindeutigkeit der irredundanten Abdeckung und G7 mit gemeinsamer Quelle | abgeschlossen |
| `Research.Model.RecruitedContextualCover` | Kontextabhängige Wahl zweier Rekombinationen derselben Eingabe | abgeschlossen |
| `Research.Model.RecruitedContinualCover` | Rekombination und Erwerb im selben laufenden System | abgeschlossen |
| `Research.Model.RecruitedSaturatedCover` | Selektives Umlernen bei voller Belegung | abgeschlossen |
| `Research.Model.RecruitedPoolScaling` | Gemeinsame Stornierung und Replikation unabhängiger Pools | abgeschlossen |
| `Research.Model.RecruitedLearnedRelay` | Gelernte Relaislaufzeiten für die Rekombination | abgeschlossen |
| `Research.Model.RecruitedExclusiveRelay` | Schutz und bestätigte Umleitung gelernter Relaisbindungen | abgeschlossen |
| `Research.Model.RecruitedRelayExchange` | Kontaktbudget bei bestätigten Tauschzyklen | abgeschlossen |
| `Research.Model.RecruitedRelayCycle` | Ganz-oder-gar-nicht-Bedingung für volle Relaiszyklen und unabhängige Domänenbuchung | abgeschlossen |
| `Research.Model.RecruitedRelayFeedback` | Lokale Markerschwelle, Evidenzfenster und gerichtete Rückkopplung zwischen Relaisdomänen | abgeschlossen |
| `Research.Model.RecruitedPrefixFeedback` | Leckspur des Rohpräfixes, Zeitversatz und striktes Lernfenster | abgeschlossen |
| `Research.Model.RecruitedAmbiguousFeedback` | Gewichtserhalt unter widersprüchlichen Zielbeobachtungen | abgeschlossen |
| `Research.Model.RecruitedSharedSlotCycle` | Kapazitätsgrenze und Widerruf bei überlappenden Relaiszyklen | abgeschlossen |
| `Research.Model.RecruitedRankedSlotCycle` | Lokale Evidenz, Fensterabschluss und Auswahl kapazitätsgültiger Teilzyklen | abgeschlossen |
| `Research.Model.PaddleBall` | Schlägergrenzen, Spiegelung, Kausalität des Kontakts und Zeitgrenze der ersten Angabe | abgeschlossen |
| `Research.Model.PaddlePlasticity` | Bedingte Einzeleffekte, Zerlegung der Gesamtdifferenz und Vorzeichenwechsel | abgeschlossen |
| `Research.Model.PaddleForecast` | Mehrdeutiges Einzelbild, Abfangstellungen und zeitlicher Vorlauf | abgeschlossen |
| `Research.Model.PaddleMotor` | Aktionswirkung, vertauschte Steuerung, lokale Bestätigung und Depressionsgrenze | abgeschlossen |
| `Research.Model.PaddleTracking` | Bildtoleranz, geometrischer Abstand und Richtungswechsel | abgeschlossen |
| `Research.Model.PaddleIntercept` | Vorlauf, Fangbreite und native Leitungszeiten | abgeschlossen |
| `Research.Model.PaddleRally` | Begrenzter und gespiegelter Rückschlag, Zeitgrenze der nächsten Kontaktebene | abgeschlossen |
| `Research.NERVALink` | die Anknüpfung an die vorhandene Bibliotheksverifikation | abgeschlossen |

Kein Modul enthält `sorry` oder `admit`; es gibt keine zusätzlichen Axiome.

## Ausführen

```bash
cd NERVA_lean
lake update          # einmalig: Toolchain und Mathlib holen
lake build Research  # den Forschungsbereich übersetzen und prüfen
./check.sh           # die vollständige Prüfung (siehe unten)
```

Voraussetzung ist die Lean-Toolchain `leanprover/lean4:v4.36.0`
(Mathlib `v4.36.0`). Der Build arbeitet offline, sobald `lake update` einmal
ausgeführt wurde.

### Was `./check.sh` prüft

| # | Prüfung | Werkzeug |
|---|---|---|
| 1 | Alle formalen Module übersetzen | `lake build` |
| 2 | Die Bibliotheksverifikation ist unbeschädigt | `lake build NERVA` |
| 3 | Der Forschungsbereich ist übersetzt | `lake build Research` |
| 4 | Kein `sorry`, kein `admit` | `grep` über `NERVA/` und `research/lean/` |
| 5 | Keine zusätzlich deklarierten Axiome | `grep` über dieselben Bäume |
| 6 | Jeder zitierte Lean-Name ist auflösbar | `research/validation/check_names.py` |
| 7 | Jeder interne Dokumentverweis zeigt auf eine existierende Datei | `research/validation/check_links.py` |
| 8 | Die Wissenskarte stimmt mit dem Katalog und den Lean-Quellen überein | `research/validation/check_catalog.py` |

Die Prüfungen 6 und 7 sichern die *Verknüpfung* von Beweisen und Erkenntnissen
(SPEC §9): Ein Zitat, das auf keinen Lean-Satz zeigt, wäre ein toter Verweis.
Beide Skripte lassen sich auch einzeln laufen:

```bash
python3 research/validation/check_names.py
python3 research/validation/check_links.py
python3 research/validation/check_catalog.py
```

Nachvollziehen einzelner Sätze:

```bash
lake env lean
# in der REPL:
#check Research.Tam.milestone_two_association
#check Research.Tam.soft_milestone
#print axioms Research.Tam.soft_milestone
```

## Der erste Meilenstein

`SPEC.md` §8 nennt als ersten Meilenstein ein lokal lernendes System, das
zwei unabhängige Assoziationen nacheinander erwerben und anschließend
gemeinsam abrufen kann:

```text
Acquisition(A) AND Acquisition(B) AND Retention(A after B)
AND Selectivity AND Stability AND Locality
```

Er ist bewiesen in

* `Research.Tam.milestone_two_association` — für alle zulässigen Parameter
  mit der Zusatzannahme `rho · peak ≥ theta`,
* `Research.Tam.milestone_concrete` — für ein konkret angegebenes Parameterset,
* `Research.Tam.soft_milestone` — für die **weiche Landung**, also die Regel,
  die die produktive Bibliothek tatsächlich verwendet.

Die Formalisierung, die Annahmen und die Grenzen der Übertragbarkeit sind in
[`investigations/LR-0005.md`](investigations/LR-0005.md) und
[`investigations/LR-0008.md`](investigations/LR-0008.md) dokumentiert.

### Die verschärfte Fassung

Die Prüfung des Meilensteins hat gezeigt, dass die obige Formulierung drei
Lücken lässt. Sie sind in `LR-0010` bis `LR-0012` geschlossen worden:

| Lücke | verschärfte Fassung | Lean-Satz |
|---|---|---|
| Der Erwerb von B wurde getrennt vom Anfangszustand bewiesen | `JointAcquisition` — beide Assoziationen aus **einer** Lernhistorie, gemeinsamer Abruf | `Research.Tam.milestone_joint` |
| Erfolgsschwellen waren frei wählbar | `ScaleRelative` — die Schwelle ist relativ zu einer Referenzskala | `Research.Tam.milestone_joint_retrieval_separable` |
| „Erhalten über einen Schritt" wurde als „dauerhaft gespeichert" gelesen | `NoDurableRetention` — der Gegenbeweis | `Research.Tam.tam_no_durable_retention_A` |
| Getrennte Kanäle wurden für unabhängige Lernprozesse gehalten | `ChannelIndependence` — die stärkere Forderung | `Research.Tam.locality_not_sufficient` |

Die beiden letzten Punkte sind **negative** Ergebnisse: sie sagen, was das
Modell *nicht* leistet. Beide sind in [`STATUS.md`](STATUS.md) §4 als
Engpässe geführt — das TAM-Modell speichert nicht dauerhaft, und seine
Lernkanäle sind gekoppelt.

## Lesehinweis zur Methodik

Ein gescheiterter Beweisversuch ist **kein** Widerlegungsbeweis. Er wird in
den Untersuchungsberichten unter „Fehlgeschlagene Ansätze“ festgehalten und
als offene Frage weitergegeben, nicht als Ergebnis interpretiert. Umgekehrt
gelten alle Sätze ausschließlich unter den im jeweiligen Bericht genannten
Annahmen. Die gewünschte Systemeigenschaft wird an keiner Stelle als
Annahme vorausgesetzt.
