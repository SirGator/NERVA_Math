# SPEC — Verbindliche Anforderungen an den Forschungsbereich

Dieses Dokument ist verbindlich. Jede Untersuchung im Bereich `research/`
muss sich an ihm messen lassen lassen. Abweichungen sind in
[`STATUS.md`](STATUS.md) zu begründen.

## 1. Zweck

Der Forschungsbereich untersucht NERVA als mathematisches System. Lean dient
dabei der Herleitung *notwendiger* Eigenschaften, der Untersuchung von
Mechanismeninteraktionen und der Entwicklung *neuer* mathematischer Mechanismen
— nicht nur der Verifikation bestehender Regeln.

Die Forschung ist **bidirektional**:

* **rückwärts**: vom funktionalen Sollzustand zur notwendigen Bedingung, dann
  zur hinreichenden Bedingung, dann zum erforderlichen lokalen Mechanismus;
* **vorwärts**: von der formalisierten Regel zum Zustandsübergang, dann zur
  Wechselwirkung, dann zur emergenten Systemeigenschaft.

Beide Richtungen werden abgeglichen; Abweichungen zwischen Soll- und
Istzustand erzeugen Hypothesen, Gegenbeispiele und neue Mechanismen.

## 2. Rahmenbedingungen (unveränderlich)

Diese Bedingungen sind *nicht* verhandelbar. Jede untersuchte Regel und jeder
vorgeschlagene Mechanismus muss sie einhalten. Eine Verletzung invalidiert
die Untersuchung.

| ID | Bedingung |
|---|---|
| R1 | Keine Rückpropagation. |
| R2 | Keine globale Verlustfunktion. |
| R3 | Keine externen Belohnungssignale. |
| R4 | Keine Trainingslabels innerhalb der Lernmechanismen. |
| R5 | Keine aufgabenspezifisch vorgegebenen Gedächtnisverbindungen. |
| R6 | Ausschließlich lokal verfügbare Informationen für neuronale Lernentscheidungen. |
| R7 | Kontinuierliche synaptische und strukturelle Anpassungsfähigkeit. |
| R8 | Keine direkte Rückführung der externen Evaluation in das neuronale System. |

Zu R6 und R8: Globale mathematische Analysen und externe Messungen sind
ausdrücklich erlaubt. Sie dürfen jedoch **nicht** als globale Steuerung in das
neuronale System übernommen werden. Im Lean-Rahmen
(`Research.System`) ist das strukturell gesichert: die Signatur von `advance`
hat keinen Platz für eine externe Bewertung, und `Locality` verlangt, dass
die Änderung eines Gedächtniskanals allein aus drei lokalen Größen
bestimmt wird.

Bestehende neuronale Regeln sind nicht unveränderlich. Sie dürfen angepasst,
ersetzt oder entfernt werden, sofern R1–R8 erhalten bleiben.

## 3. Die funktionalen Sollzustände

Der [Zielkatalog](GOALS.md) enthält die Grundziele G0–G7 und erste
Prüfprotokolle für G8–G20. Die [Modulzuordnung](specifications/README.md)
verweist auf die jeweiligen Definitionen. Der gemeinsame Erwerb wird
gesondert an einem System und einer Geschichte geprüft.

Die acht Grundziele sind wie folgt festgelegt.

| ID | Fähigkeit | Kurzform |
|---|---|---|
| G0 | Stabilität | beschränkte, dauerhaft funktionsfähige Dynamik |
| G1 | Repräsentation | unterscheidbare interne Repräsentationen |
| G2 | Gedächtnis | persistente, erfahrungsabhängige Zustandsänderungen |
| G3 | Assoziation | selektive Verknüpfung zusammenhängender Informationen |
| G4 | Vorhersage | Antizipation zukünftiger sensorischer Zustände |
| G5 | Kontinuierliches Lernen | Erwerb ohne Verlust bestehender Information |
| G6 | Generalisierung | Übertragung auf unbekannte Eingaben |
| G7 | Rekombination | Bildung neuer Zusammenhänge aus erworbenen Informationen |

Für jeden Sollzustand sind definiert: formales Prädikat, Gültigkeitsbereich,
beobachtbares Erfolgskriterium, notwendige Annahmen, Ausschluss trivialer
oder degenerierter Lösungen sowie Bedingungen für Erreichbarkeit, Erhaltung
und Robustheit.

Die Sollzustände dürfen **nicht** von konkreten STDP-Regeln, Neuronentypen,
Gewichten oder Netzwerkstrukturen abhängen, sofern dies nicht mathematisch
notwendig ist. Deshalb ist die Spezifikation in `Research.Goals` über dem
mechanismusunabhängigen Rahmen `Research.System` formuliert.

## 4. Formale Anforderungen an Untersuchungen

Für jede relevante Systemeigenschaft sind, soweit möglich, zu untersuchen:

Erreichbarkeit · Notwendigkeit · hinreichende Bedingungen · Stabilität ·
Konvergenz · Persistenz · Robustheit · Mechanismeninteraktionen ·
Unmöglichkeitsnachweise · Existenz konstruktiver Lösungen.

Drei Regeln gelten ohne Ausnahme:

1. Ein **gescheiterter Beweisversuch** ist keine Widerlegung. Er wird als
   offener Punkt dokumentiert.
2. Ein **erfolgreicher Beweis** gilt nur unter den tatsächlich verwendeten
   Annahmen. Diese stehen im Beweiskopf und im Untersuchungsbericht.
3. Die gewünschte Systemeigenschaft wird **nicht** als Annahme
   vorausgesetzt — weder unmittelbar noch indirekt.

## 5. Nachweispflichten

* Alle als abgeschlossen gekennzeichneten Beweise sind von Lean geprüft.
* Kein `sorry`, kein `admit` in abgeschlossenen Modulen.
* Keine unbegründeten zusätzlichen Axiome (`#print axioms` zeigt ausschließlich
  `propext`, `Classical.choice`, `Quot.sound`).
* Offene Beweisziele sind ausdrücklich als offen gekennzeichnet und von den
  abgeschlossenen Beweisen getrennt.
* Jede Untersuchung erhält eine ID (`LR-####`) und einen Bericht in
  [`investigations/`](investigations/) mit den in §6 geforderten Angaben.
* Die Zugehörigkeit zu einem Sollzustand G0–G20 wird bei jeder Untersuchung
  angegeben.
* Jede mathematische Aussage ist in der **Wissenskarte**
  ([`KNOWLEDGE_MAP.md`](KNOWLEDGE_MAP.md), Quelle der Wahrheit:
  [`knowledge/catalog.yaml`](knowledge/catalog.yaml)) verzeichnet — mit ihrer
  Art, ihrem Geltungsbereich, ihren Annahmen, ihren Abhängigkeiten und ihrer
  Bedeutung für NERVA. Aussagen, die nur Träger einer anderen Aussage sind,
  sind als Hilfssätze gekennzeichnet und nicht als eigene Erkenntnisse geführt.
* Die Einhaltung dieser Nachweispflichten ist **automatisiert** überprüfbar:
  `NERVA_lean/check.sh` prüft die Übersetzung aller Module, die Abwesenheit
  von `sorry`/`admit`, die Abwesenheit zusätzlicher Axiome, die
  **Auflösbarkeit jedes zitierten Lean-Namens**, die Gültigkeit jedes
  internen Dokumentverweises und die Übereinstimmung der Wissenskarte mit dem
  Katalog und mit den Lean-Quellen (Satzzahlen je Modul). Ein Verweis, der auf
  keinen Lean-Satz zeigt, ist ein toter Verweis und lässt die Prüfung
  scheitern.

## 6. Untersuchungsbericht

Jede begonnene oder abgeschlossene Untersuchung dokumentiert mindestens:

Forschungsfrage · Motivation · Bezug zu G0–G7 · Ausgangsdefinitionen ·
Annahmen und Einschränkungen · Hypothesen · mathematische Herleitung ·
Lean-Definitionen und Beweise · Gegenbeispiele · Ergebnisse ·
fehlgeschlagene Ansätze · Bedeutung für NERVA · offene Fragestellungen ·
empfohlene nächste Schritte · referenzierte Quellcodeversionen.

**Negative Ergebnisse werden genauso dokumentiert wie positive.**

## 7. Verhältnis zu Lean und Rust

Lean ist die mathematische Forschungs- und Verifikationsebene. Eine in Lean
bewiesene Eigenschaft gilt zunächst **ausschließlich** für das formalisierte
Modell. Vor einer Übertragung auf die Rust-Implementierung ist zu prüfen:

* ob die mathematischen Definitionen der Implementierung entsprechen,
* ob die notwendigen Annahmen in NERVA erfüllt sind,
* ob numerische Abweichungen (`f32` gegenüber `ℝ`) relevant sind,
* ob Wechselwirkungen mit anderen Mechanismen berücksichtigt sind,
* ob die erwartete funktionale Wirkung experimentell nachweisbar ist.

Eine mathematische Verbesserung ist **nicht** automatisch eine funktionale
Verbesserung. Änderungen an der produktiven Rust-Bibliothek erfolgen daher
nicht aufgrund eines isolierten mathematischen Beweises allein. Der Abgleich
ist in [`validation/`](validation/) dokumentiert.

## 8. Forschungseffizienz

Vor jeder neuen Definition oder jedem neuen Beweis sind vorhandene
Ergebnisse und Mathlib-Theoreme zu prüfen. Der erste Ort für diese Prüfung ist
die Wissenskarte ([`KNOWLEDGE_MAP.md`](KNOWLEDGE_MAP.md)): sie listet alle
bereits bekannten Aussagen mit ihrem Geltungsbereich, ihren Abhängigkeiten und
ihrem Status, sodass sich ein neuer Beweis gegen das vorhandene Wissen
einordnen lässt. Zu vermeiden sind:

* redundante Beweise ohne zusätzlichen Erkenntnisgewinn,
* Wiederholung abgeschlossener Untersuchungen,
* unbegründete Parameteroptimierung,
* umfangreiche Implementierungen ohne konkrete Forschungsfrage,
* ausschließlich lokale Invarianten ohne Bezug zu den Sollzuständen,
* Anpassung von Erfolgskriterien an bereits beobachtete Ergebnisse.

Die **Anzahl** bewiesener Sätze ist kein primäres Erfolgskriterium. Gemessen
wird an den neuen Aussagen über Fähigkeiten, Grenzen und notwendige
Mechanismen.
