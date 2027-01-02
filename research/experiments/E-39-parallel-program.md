# E-39 · Lernen im Verbund

[Lean](../lean/Research/LocalDynamics/ParallelProgram.lean) ·
[Versuchsplan](program/Protocol.md) ·
[Gemeinsamer Start](program/run.py) ·
[Neuron und Gewebe](../../../NERVA/examples/research_program.rs) ·
[Debian](program/Sensory.md) ·
[Token](program/Tokens.md)

**Wichtigster Befund der ersten Runde.** Wechselt die Zuordnung im
ersten Gewebe, kann ein unverändert zuständiges zweites Gewebe seine
Zuordnung vorübergehend verlieren. Das blieb beim getrennten Lernen
unerkannt. In 36 gepaarten Kontrollfällen verhinderte eine lokale
Lernfreigabe diesen Verlust. Die Freigabe setzte voraus, dass die
frühe Meldung des ersten Gewebes zur späteren Sensorantwort passte.
Die Zuverlässigkeit dieser späten Antwort bleibt eine Annahme.

## Fragestellungen und Abhängigkeiten

| Bereich | Parallel geprüfte Fragen | Prüfgröße |
|---|---|---|
| A · Grundlagen | Welche Einstellungen sind äquivalent? Wie hängen Erholung und zufällige Bestätigung zusammen? | Lean-Projektion, Schwellenübertritt, Gegenbeispiele |
| B · Neuron und Synapse | Schützen Konsolidierung und schaltbare Verbindungen vor Ausfall und Fehlmessung? Was kosten sie beim Umlernen? | Treffer, Epochen, geänderte und aktive Kontakte |
| C · Gewebe und Regionen | Gelingt Weiterleitung? Was geschieht, wenn beide Ebenen gleichzeitig lernen und nur eine ihre Aufgabe ändert? | getrennte und verkettete Entscheidungen, Erholung |
| D · Sensory | Was bewirkt eine fehlende Messung? Hilft die aktive Wahl schwieriger Reize? | gemeinsame Treffer zweier Gewebe in Debian, Verlauf bis zur Umkehr |
| E · Token | Lassen sich gleich häufige Präfixe unterscheiden? Bleibt die Zuordnung bei Umkehr und ungesehenen Füllern nutzbar? | strenge Erstwahl, gemeinsame Zuordnung, Vergleich mit Neutraltraining |

Der Starter führt A, D und E unabhängig aus. B und C benötigen die
[ausführbare Projektion](program/Plan.lean) aus A. Innerhalb der
Suche laufen Einzelzellenverbünde, Gewebe und Regionen parallel.
Die Bestätigung benötigt nur die Auswahl der Einstellungen. Der
Ausfall eines unabhängigen Bereichs wird in `summary.json` protokolliert.
Der Gesamtprozess meldet dann einen Fehler und erhält die Ergebnisse
der übrigen Bereiche.

## A · Mathematische Vorauswahl und Grenzen

Die Funktionszuordnung ist für das Verkleinern der Suche maßgeblich.
Konsolidierung beeinflusst D und F, Abschaltung E und F. Die
Schwellen 2 und 4 stehen für kurze und längere Folgen wiederholter
Evidenz. Bei inaktiven Mechanismen spielt die Schwelle keine Rolle.

| Modell | Lernregel | Wirksame Einstellungen je Aufbau und Seed |
|---|---|---:|
| A | Native Paar-STDP mit dem zeitlich nächsten Partner | 1 |
| B | Dieselbe STDP mit lokaler Ratenkorrektur | 1 |
| C | Intrinsischer Evidenzkontakt | 1 |
| D | C mit Konsolidierung | 2 |
| E | C mit reversibler Abschaltung und Reaktivierung | 2 |
| F | C mit Konsolidierung und reversibler Strukturplastizität | 4 |

In `Research.LocalDynamics.ParallelProgram` beweisen
`same_canonical_iff`, `same_dynamics` und `program_counts` die
Projektion und deren Wirkung unter der Voraussetzung, dass der
Zustandsübergang nur die wirksamen Parameter verwendet. Die
Ereignisimplementierung prüft alle 24 Anfragen zusätzlich auf Seed
97 gegen die jeweilige Repräsentantin. Der Beweis über diskrete
Übergänge ist keine Verifikation des Rust-Kerns.

* 6 Modelle × 2 Schwellen × 2 Schwellen × 5 Aufbauten × 10 Seeds
  ergeben 1.200 Anfragen. 650 davon sind Wiederholungen durch
  unbenutzte Parameter. 550 unterscheidbare Konfigurationen bleiben.
* 11 Varianten × 5 Aufbauten × 3 Seeds ergeben 165 Auswahlläufe.
  6 ausgewählte Varianten × 5 Aufbauten × 7 getrennte Seeds ergeben
  210 Bestätigungsläufe. Die übrigen 175 Varianten wurden auf den
  Bestätigungsseeds nicht berechnet. Die konkreten Achsen und Seeds
  sind Festlegungen dieser ersten Runde.
* Die 24 technischen Kontrollen, 72 nachträglichen Kopplungsläufe und
  324 Läufe zur Lernfreigabe liegen außerhalb dieses Suchraums.
  Jeder Haupteintrag enthält zusätzlich einen zeitlich angeglichenen
  Nullarm. Diese Zahlen sind keine unabhängigen Stichprobengrößen.

### Die Frage aus E-38

Ein offener Kontakt in C besitzt einen ganzzahligen Wert z zwischen
−4 und 4. Bei einer eindeutigen eigenen Antwort steigt er um eins,
bei einer eindeutigen Gegenantwort sinkt er um eins. Beide Schritte
enden an der jeweiligen Grenze. Bei keiner oder doppelter Antwort
bleibt z gleich. Die Leitstärke beträgt

    w = (3 + max(−2, min(2, z))) / 4.

Bei Reizschwelle 1 genügt z ≥ 1. Die beiden äußeren Zustände jeder
Seite erlauben so eine Änderung der gespeicherten Evidenz ohne
weitere Veränderung der Übertragung. Die Wahl der Grenzen prüft
eine endliche Alternative zum unbeschränkten Saldo von
[E-38](E-38-probe-switch.md).

`stable`, `strength_bounds`, `no_loss`, `five_suffice` und
`five_necessary_from_floor` belegen Schranken, Neutralität bei
fehlenden Hinweisen und genau fünf nötige Treffer ab z = −4.
Der Preis dieser endlichen Erholung ist durch `survivor_count`
und `eventual_crossing` konkret. Unter unabhängigen, gleich
wahrscheinlichen eigenen und gegensätzlichen Antworten bleiben nach
n Fünferblöcken höchstens (31/32)ⁿ der Verläufe an allen Blockgrenzen
unter der Schwelle. Ein zufälliger Schwellenübertritt tritt im
Grenzwert mit Wahrscheinlichkeit eins auf. Das betrifft den einzelnen
ungeschützten Kontakt. Die Wahrscheinlichkeit einer dauerhaften
falschen Netzentscheidung ist damit nicht bestimmt.

`unavailable_alias` gibt eine weitere Grenze an. Eine fehlende
Beobachtungsmöglichkeit und eine verfügbare Messung mit ausbleibender
Antwort können denselben Sensorwert liefern. Um beide zu unterscheiden,
braucht der Kontakt zusätzliche Information über die Beobachtung.
Die hier getestete Regel lässt beide Fälle neutral.

## B · Vergleich an denselben Ereignissen

Eine Einheit hat zwei Hinweis-, zwei Prognose-, zwei Sensor-, zwei
Motor- und zwei hemmende Zellen. Vier Kontakte von den Hinweis- zu
den Prognosezellen beginnen je nach Seed bei 0,50 oder 0,75.
Die lokale Zuordnung ist entweder gleich oder vertauscht. Ein Seed
legt Gewichte, Zuordnungen, Reihenfolge und Hintergrundimpulse vorab
fest. Der Vergleich prüft die übereinstimmenden Startbedingungen.
Alle Modelle sehen dieselben äußeren Reize. Ihre internen Spikes
dürfen sich unterscheiden.

| Zeit in µs relativ zum Hinweis | Funktion |
|---:|---|
| −4 | bei einem Viertel der möglichen Hintergrundziehungen ein unabhängiger Sensorreiz |
| 0 | Hinweis |
| 2 | frühe Prognose |
| 4 | frühe Motorentscheidung und schwache Spur des Hinweises |
| 6 | Sensorantwort, außer bei Ausfall und eingefrorener Prüfung |
| 7 und 9 | Eingang der eigenen und der alternativen Sensorspur an den Prognosezellen |
| 16 | Auslesespike zur lokalen Aktualisierung |

Bei zwei konkurrierenden Prognosen unterdrückt die gegenseitige
Hemmung beide Motorantworten. Eine Entscheidung zählt nur bei genau
einem richtigen Motorimpuls im vorgesehenen Fenster. Das Ereignisprotokoll
unterscheidet fehlende und doppelte Prognosen. Alle Zellen haben
Schwelle 1, Membranzeitkonstante 1 µs und Rücksetzung auf null.
Die Slots von 80 µs trennen die Ereignisketten. Die 1,25 starken
Hauptleitungen überschreiten die Schwelle, Spuren von 0,0625 bleiben
darunter. Die Hemmung um 0,75 senkt den konkurrierenden Antrieb
unter die Schwelle.

A und B verwenden `PairStdp` mit symmetrischen Amplituden 0,25,
Zeitkonstanten 12 µs, Fenster 8 µs und Gewichten zwischen 0,25 und
1,25. Das Fenster umfasst die Sensorantwort, der Auslesespike nach
16 µs liegt außerhalb. B schätzt Raten über 640 µs, also acht Slots.
Dies sind feste Referenzparameter. Ein eigener früher Spike kann
eine zeitgleiche positive STDP-Paarung bilden. C bis F nutzen
zusätzlich die Bedeutung der beiden sensorischen Zeitspuren und
das separate Lesefenster. Diese asymmetrische Vorinformation
beschränkt den Vergleich auf diesen Schaltkreis.

D und F aktualisieren z erst ab der geforderten Anzahl gleicher
Vorzeichen in Folge. Eine Gegenbeobachtung beginnt eine neue Folge.
Fehlende oder doppelte Antworten ändern auch diesen Zähler nicht.
E und F deaktivieren die Übertragungsleitung bei wiederholter
Gegenevidenz und z ≤ 0. Die schwache Hinweisspur bleibt erhalten.
Bei z ≥ 1 wird die Leitung wieder eingeschaltet. Das ist reversible
Nutzung vorhandener Kontakte. Neue anatomische Ziele entstehen
hierbei nicht.

### Ergebnis auf sieben getrennten Bestätigungsseeds

Pro Modell gab es 35 Kombinationen aus Aufbau und Seed. Jede Epoche
zeigt beide Hinweise jeder Einheit einmal. Nach acht Erwerbsepochen
folgen vier ohne Sensorrückmeldung, ein falscher Hinweis je Zuordnung,
zwei reguläre Epochen und zwölf Epochen mit Umkehr in den geraden
Einheiten. Bei jeder Prüfung sind die Gewichte eingefroren.
Die [Auswahlkriterien](program/Protocol.md) blieben unverändert.
Alle verwendeten Schwellen wurden mit 2 ausgewählt. Bei punktgleichen
Varianten ist dies nur die festgelegte Reihenfolge.

| Modell | Erwerb ab Epoche, Mittel | Nach Ausfall | Nach Einzelstörung | Umkehr ab Epoche | Treffer am Ende der Umkehr | Eindeutige Wahl im Nullarm |
|---|---:|---:|---:|---:|---:|---:|
| A | 5,17 | 100 % | 100 % | – | 0 % | 49,35 % |
| B | 5,20 | 100 % | 100 % | – | 0 % | 51,43 % |
| C | 2 | 100 % | 100 % | 5 | 100 % | 0 % |
| D | 3 | 100 % | 100 % | 6 | 100 % | 0 % |
| E | 2 | 100 % | 100 % | 5 | 100 % | 0 % |
| F | 3 | 100 % | 100 % | 6 | 100 % | 0 % |

Der Strich bedeutet, dass keiner der 35 Läufe die geforderten 90 %
bis zum Ende der Umkehr dauerhaft erreichte. Bei A und B blieben
an den geänderten Stellen am Ende beide Prognosen aktiv. Bei allen
Modellen blieben die unveränderten Zuordnungen korrekt. Im Nullarm
alternierte das Ziel je Kontext gleich häufig über acht Epochen.
Eine eindeutige Wahl ist dort eine Festlegung bei fehlender stabiler
Zuordnung. Dieser Arm ist von der mathematischen Zufallsfolge in A
zu unterscheiden.

Beim Ausfall änderten A und B die Gewichte an durchschnittlich
5,12 % bzw. 100 % der Kontakte. Die Testantworten blieben erhalten.
Bei C bis F änderte sich kein Kontakt. E und F deaktivierten nach
dem Erwerb die Hälfte der Prognosekontakte und reaktivierten
während der Umkehr zuvor abgeschaltete Leitungen. In diesen
Aufgaben war kein zusätzlicher funktionaler Nutzen der Abschaltung
gegenüber C bzw. D messbar. Ebenso wenig zeigte die Einzelstörung
einen Vorteil der Konsolidierung. In der anschließenden Ruhephase
von 1.024 µs trat kein Spike auf. Das ist ein kurzer Stabilitätstest.

## C · Was erst im Zusammenspiel sichtbar wurde

Bei vier getrennten Einheiten blieb die Übertragung aus. In den
Ringen mit 40, 120 und 240 Zellen erreichten alle Modelle nach
getrenntem Lernen 100 % richtige verkettete Antworten. Ein
Motorimpuls kommt nach 16 µs mit Stärke 0,625 an der zugehörigen
Hinweiszelle des Nachbarn an. Ein gleichzeitiger Impuls von 0,5
an beide Hinweiszellen öffnet das Empfangsfenster ohne Vorgabe
der Seite. Die verkettete Antwort wird 24 µs nach dem ersten
Hinweis gemessen. Erst bei der Prüfung der Verkettung wird dieses
Fenster im Hauptversuch geöffnet.

### Gemeinsames Lernen ab dem ersten Besuch

Im zusätzlichen Versuch mit drei neuen Seeds, sechs Modellen und
vier Aufbauten erhielt die zweite Ebene nur noch über das erste
Gewebe einen informativen Hinweis. Beide Ebenen erhalten beim
Lernen ihre jeweilige Sensorantwort. Nach zwölf Epochen änderte
sich allein die Aufgabe der ersten Ebene. Jedes Gewebe wurde
zusätzlich getrennt mit eingefrorenen Gewichten geprüft.

Die verblüffende Folge war ein vorübergehender Verlust **aller**
lokalen Treffer im unveränderten Empfänger bei C bis F. Der Sender
übermittelte zunächst seine gelernte alte Antwort. Dem Empfänger
begegnete diese zusammen mit der neuen Sensorantwort. Er konnte
die Ursache des Widerspruchs nicht zuordnen. Am Ende erreichten
C bis F wieder 100 % verkettete Treffer. Bei A und B blieb die
erste Ebene schon für sich bei 0 % Umkehrtreffern.

### Nachträgliche Intervention mit vollständig gepaarten Eingaben

Bei C bis F ergänzten wir je empfangender Prognosezelle zwei
schwache Leitungen von den vorherigen Motoren. Nur wenn derselbe
Motor zuerst die Prognose und fünf Mikrosekunden später die
Sensorantwort meldet, wird das lokale Lernen im Empfänger
freigegeben. Die zusätzliche Leitung wirkt auch im Kontrollarm,
dort ohne Lernfreigabe. Die Zahl der eintreffenden Hinweise und
die Leistung des Senders stimmen paarweise überein.

| Intervention bei geänderter erster Ebene | Empfänger bleibt durchgehend korrekt | Erste wieder korrekte Kette bei C/E | Bei D/F |
|---|---:|---:|---:|
| Kopien ohne Lernfreigabe | 0/36 | Epoche 6 | Epoche 8 |
| Kopien mit Lernfreigabe | 36/36 | Epoche 5 | Epoche 6 |

Die 36 Kombinationen bestehen aus vier Modellen, drei Ringgrößen
und drei neuen Seeds. Es sind gepaarte Varianten, keine 36 unabhängig
erlernten Welten. Bei Änderung der Aufgabe des Empfängers selbst
gelang die Anpassung mit und ohne Freigabe. Bei der exakten
Abfrage des Spuralters von 6 µs verhinderte eine Verspätung von
1 µs bereits den Erwerb. Eine Auswertung bei einem Alter von 5 bis
7 µs erhielt den Schutz bei allen drei getesteten Kopielaufzeiten
20, 21 und 22 µs. Der Abstand der beiden Motorimpulse blieb fest.

In Lean zeigt `Cascade.accepted_target` die richtige Zuordnung
unter einer vertrauenswürdigen späten Antwort.
`Cascade.false_report` liefert die Grenze bei übereinstimmenden
falschen Meldungen. Erste und späte Antwort müssen unterscheidbar
bleiben. Die Schaltung kann die Herkunft einer perfekt gekoppelten
falschen Antwort weiterhin nicht erkennen.

## D und E · Unabhängige Messungen

* **[Sensory](program/Sensory.md)** führte einen früheren
  E-14-Stand in einem isolierten Debian-13-Live-Gast fort. Fünf
  Arme erhielten je 19.968 Präsentationen. Beim bekannten
  Sensorausfall blieben mit ausgesetztem Update 10/10 gemeinsame
  Aufgaben erhalten, mit Zahlenwert null 1/10. Die adaptive
  Reizauswahl erreichte bei der getesteten Messauflösung keinen
  Vorsprung. Der Gast wurde heruntergefahren. Es war ein numerischer
  Gewebeversuch. Die optische H275-Messung stammt aus dem Archiv.
* **[Token](program/Tokens.md)** prüfte gewöhnliches und
  kontrastives Lernen am direkten Modell mit 128 Zellen.
  Auf dem zweiten Feld mit unbekannten Füllern erreichten beide
  Verfahren bei der strengen Einzelentscheidung über beide
  Präfixe und beide Zielrichtungen 0/192 Fälle. Die gemeinsame
  Zuordnungsdiagnose erreichte 39 bzw. 50 von 192, nach der Umkehr
  28 bzw. 27. Die Übertragung des Hintergrundabzugs allein ergab
  keine verlässliche Kontextwahl.

## Reichweite und nächste parallele Fragen

Die fünf Bereiche teilen Planung, Ergebnisverwaltung und
Kontrollprinzipien. D und E verwenden eigene etablierte Modelle.
Die Leistungswerte gelten für die jeweils beschriebene Aufgabe.
Modell F ist die Integration der drei hier gemessenen plastischen
Mechanismen. Die Rhythmen aus E-38, adaptive Zeitkonstanten,
Neuromodulation und freies Wachstum sind noch keine gemeinsam
validierte Gesamtarchitektur.

| Bereich | Nächste eigenständig prüfbare Frage |
|---|---|
| A | Wie häufig überschreitet der begrenzte Kontakt mit Konsolidierung und abhängigen Fehlern fälschlich die Schwelle? |
| B | Kann die Freigabe eine lokale Zeitkonstante aus dem gemessenen Abstand ableiten, und wann beeinflusst eine dritte modulierende Größe die Erholung? |
| C | Bleibt der Schutz bei verschiedenen Laufzeiten pro Impuls und unzuverlässiger später Meldung erhalten? |
| D | Lässt sich die Verfügbarkeit einer Beobachtung im visuellen Desktoplauf aus eigenen Signalen erkennen? |
| E | Kann eine lokal gelernte Freigabe die Einzelwahl auch bei unbekannten Füllern verbessern? |

Die [Bedienung](program/README.md) beschreibt den gemeinsamen
Start und die getrennte Wiederholung der Bereiche.
