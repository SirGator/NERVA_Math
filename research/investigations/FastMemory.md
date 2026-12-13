# Schneller synaptischer Speicher und lokale Vorhersage

Das [Lean-Modul](../lean/Research/Model/FastMemory.lean) trennt drei
Fragen. Welche Änderung entsteht an einer einzelnen Synapse? Was lässt
sich nach vielen Änderungen abrufen? Welche Häufigkeiten braucht ein
System bei mehrdeutigen Fortsetzungen?

## Einzelne Verknüpfungen

Bei binären Eingängen ist die Zahl der gleichzeitig aktiven Kanäle
das Quadrat der euklidischen Norm. Teilt man den Fehler jedes
Ausgangs durch diese Zahl, erreicht seine Potenzialsumme unmittelbar
nach einer einzelnen Korrektur den gewünschten Wert. Die Wirkung
auf einen anderen Abruf ist proportional zur Zahl der geteilten Kanäle.
Das liefern `overwrite`, `interference` und `untouched`.

Wenn zwei nichtleere Eingänge abwechselnd korrigiert werden und der
zweite anfangs korrekt ist, wird der Fehler des ersten nach einer
Runde mit dem Produkt der beiden Überschneidungsanteile multipliziert.
Bei 59 von jeweils 80 aktiven Kanälen sind das 3481/6400.
`alternating` gilt für genau zwei Muster und feste Zielwerte.
`explicit_interference` zeigt, dass selbst eine gelungene Korrektur
ein zuvor korrektes Muster stören kann.

`collision` ist unabhängig von der Anzahl nachgeschalteter Zellen.
Bei gleicher interner Darstellung und gleichem Zustand kann ein
deterministischer Leser keine unterschiedlichen Zielausgaben erzeugen.
Das erklärt den Verlust der eigenen Schriftformen bei bloßer
Ortskodierung. Die Grenze der linearen Summation ohne konstanten
Eingang und eine konstruktive Erweiterung durch Koinzidenz stehen in
`superposition_limit`, `pair_gate` und `pair_expressivity`.

## Mehrteilige Antworten

`feedback_exact` behandelt beliebig viele Demonstrationen, auch
widersprüchliche. Ein einzelner aktiver Kanal bindet Zustand und
Operation. Die Auslese ist durch einen eindeutigen positiven Gewinner
definiert. Nach Rückführung berechnet sie dieselbe vollständige
Folge wie eine Tabelle, in der die letzte Demonstration pro Schlüssel
gilt. Unbekannte Schlüssel beenden beide Folgen an derselben Stelle.
Die Aussage setzt die Aufteilung in getrennte Schlüssel voraus.
Die Erkennung der Rollen im Lesetest und die Suche nach passenden
Operationen sind eigenständige empirische Fragen.

## Text mit mehreren möglichen Fortsetzungen

Bei wiederholt verschiedenen Zielen entspricht die Schrittweite
1/(n+1) dem Aktualisieren von Häufigkeiten (`count_update`).
`smoothed_distribution` zeigt die Normierung und positive
Wahrscheinlichkeit unbekannter Zeichen bei positiver Grundverteilung
und positivem Restanteil. `local_gain` vergleicht zwei positive
Glättungsfaktoren bei festen Teilvorhersagen für ein einzelnes
beobachtetes Zeichen. Er enthält keine Garantie für künftige Beispiele.

`allocation_exact` zeigt, dass die Schaltung vom längsten Kontext aus
Anteile auf Synapsen verteilen kann und dieselbe Summe erhält wie
die rekursive Mischung vom kürzesten Kontext aus.
`continuation_bijection` ordnet jeder Fundstelle eines Kontextes mit
Folgezeichen genau eine Fundstelle im umgekehrten Text zu. Das
Folgezeichen steht dort unmittelbar vor dem umgekehrten Kontext.
Auch überlappende Fundstellen bleiben getrennt.

## Geltungsbereich und Nachprüfung

Die arithmetischen Aussagen verwenden rationale Zahlen, keine
Geräterundung, Sättigung oder spontane Aktivität. `replay_margin` und
`winner_survives` geben hinreichende Schranken für Störungen.
Der Index, die Auswertung von Bildern, die Wahl einer Operation
und die Implementierung in Rust sind separat zu testen. Das
Begleitexperiment steht in NERVA_Modell unter
`research/fast_memory/README.md`. Eine Einordnung enthält die
[mathematische Wissenskarte](../KNOWLEDGE_MAP.md).

```bash
lake env lean -DwarningAsError=true research/lean/Research/Model/FastMemory.lean
./check.sh
```
