# E-15 · Lokale Evidenz im nativen Ereigniskern

[Stufe 6](E-14-debian-continuity.md) ·
[Rust-Versuch](../../../NERVA/examples/intrinsic_evidence.rs)

## Schnittstelle und Versuch

Der native Rust-Kern zeichnet auf Anforderung drei Dinge auf:
signierte Ankünfte je Kontakt, Eingänge aus der lokalen
Umgebung des Kerns und Summen an der Integrationsgrenze.
Mit diesen Daten lässt sich die Referenz aus E-14 auf eine
andere Weise gewinnen. Im Messtakt bleibt der Rückweg
wirksam. Für den verzögerten Referenzwert wird nur die
Summe der als extern markierten Eingänge an derselben Zelle
und zur selben Mikrosekunde verwendet. Diese Markierung ist
Information des Eingangsprotokolls. Die Regel schließt ihre
Bedeutung nicht aus der Potenzialspur.

Die Evidenz benötigt eine wirksame Ankunft des untersuchten
Kontakts, eine Integration beim Cue und eine spätere
Integration mit mindestens einem externen Eingang. Ein
fehlender externer Eingang überspringt die Aktualisierung.
Bei einer beobachteten externen Summe null bleibt die
Messung verwertbar. Refraktäre Integrationen werden
ausgeschlossen. Der Prädiktor ist wie in E-10 der
unmittelbare Eingangszuwachs, also die Summe aus dem
Integrationsereignis. Ein möglicher Reset ändert diese
Aufzeichnung nicht.

Die drei Zellen sind A, Ziel B und Relais C. A feuert bei
Mikrosekunde 1. A→B ist der untersuchte Kontakt. B und C
feuern nacheinander. Der Rücklauf C→B erreicht B bei
Mikrosekunde 4. Jeder Kontakt überträgt mit einer
Mikrosekunde Verzögerung. Die erregende Rücklaufamplitude
beträgt 1/4. Die Schwelle von B liegt bei 1/4. Wir nutzen
das unveränderte native Ereignissystem und lesen die
Evidenz nach Ende des Messfensters aus.

## Vorab festgelegte Kriterien

- Bei Gewichtsgröße 5/16 am Kontakt A→B und verzögertem
  externem Eingang 1/4 muss die unkorrigierte Evidenz
  positiv sein. Mit extern markierter Referenz muss sie
  negativ sein und dieselbe Größe wie bei physisch
  unterbrochenem Rückweg haben.
- Eine Wiederholung ersetzt den Rücklauf durch einen
  gleich großen externen Eingang. Die Summen am Ziel
  müssen mit dem ursprünglichen Versuch übereinstimmen.
  Die markierten Eingänge müssen die Fälle unterscheiden.
- Bei reinem Rücklauf ohne externes Ereignis muss die
  markierte Evidenz aussetzen. Zwei externe Beiträge,
  die sich zu null addieren, müssen dagegen zu negativer
  Evidenz führen. Bei einer refraktären Zielzelle muss die
  Evidenz auch mit externem Eingang aussetzen.
- Im plastischen Versuch steuert die E-9-Aktualisierung
  nach jeder Präsentation die Kontaktstärke der nächsten
  nativen Präsentation. Ein Versuch mit echter externer
  Referenz 1/2 soll mit intaktem Rückweg denselben
  Gewichtsverlauf wie ein Versuch mit getrenntem Rückweg
  erzeugen. Das normierte Gewicht soll bis auf 0,001
  bei 1/2 liegen. Mit der Gesamtsumme des Folgetakts als
  Referenz soll es bis auf 0,001 bei 5/6 liegen.
  Alle Arme verwenden 1024 Präsentationen, Lernrate
  1/4 und dasselbe Startgewicht 1/4. Jede Präsentation
  beginnt mit denselben Membran- und Zeitbedingungen.

## Messung

Die native Rust-Binärdatei lief lokal und in einem isolierten
Debian-13-Gast. Beide Gastläufe gaben identische Messwerte
aus. Die bestehenden 24 Laufzeittests und acht Tests der
archivierten Prüflogik bestanden.

[Lean](../lean/Research/LocalDynamics/TaggedEvidence.lean)
beweist die Gleichheit der markierten Referenz mit dem Wert
nach Trennung des Rücklaufs, sofern die übrigen Eingänge
und die Refraktärbedingung in der betreffenden Integration
gleich bleiben. Die Ereignismarkierung löst den Gleichstand
der Eingangssummen bei verschiedenem Ursprung auf.
`absent_external` und `cancelled_external_weakens` trennen
eine fehlende Probe von einer vorliegenden Probe mit Summe null.

Bei gleichen Eingangssummen ergab der Gesamtwert die
Evidenz +0,1171875. Mit der als extern markierten Referenz
betrug sie −0,0390625, genau wie nach physischem Trennen
des Rückwegs. In der Kontrollkopie mit einem externen
Ersatz für den Rücklauf war dieselbe positive Evidenz
berechtigt: Beide Beiträge waren dort externe Ereignisse.
Bei fehlender Referenz und bei Refraktärzeit blieb das
Gewicht unverändert. Zwei externe Ankünfte, die sich
aufhoben, ergaben −0,1953125. Der Audit-Schalter änderte
weder das beobachtete Netz noch den nächsten Ereignistermin.

| Referenz | Rückweg im Versuch | Endgewicht |
| --- | --- | ---: |
| Externe Ankünfte aus dem Ereignisstrom | aktiv | 0,500000 |
| Gesamtsumme am Ziel | physisch getrennt | 0,500000 |
| Gesamtsumme am Ziel | aktiv | 0,833333 |

In den ersten beiden Armen war das Gewicht in jeder der
1024 Präsentationen exakt gleich. Die erwarteten Endpunkte
folgen aus der E-9-Regel. Bei genau einer aktiven Synapse ist
ihre Evidenz null, wenn ihr Beitrag der Referenz entspricht.
Die beiden Referenzen in der Tabelle liefern 1/2 bzw. 3/4.
Mit `c = 1/8 + 3w/4` entsprechen sie `w = 1/2` bzw. `5/6`.

## Bezug zum Debian-Beobachter

Der Versuch verwendet `Simulation::set_dynamics_auditing`
und vorhandene `ObservationEvent`-Varianten. Die native
Simulation läuft während einer Präsentation ohne Anpassung.
Das Versuchsprogramm wendet den Gewichtsschritt an der
Präsentationsgrenze an. Innerhalb eines fortlaufenden
Beobachterprozesses gibt es in diesem Versuch keine neue
Lern-Schnittstelle.

Die [native Kontaktdiagnose](../../../NERVA_Modell/research/observatory/INTRINSIC_CONTRIBUTION.md)
nutzt denselben Ereignistyp für signierte Ankünfte und
die Spannung vor der Integration. Ihre 768 archivierten
Blockaden messen Impulsabweichungen, während E-15 ein
verzögertes Referenzsignal prüft. Das
[H275-Protokoll](../../../NERVA_Modell/research/intrinsic/DEBIAN-ENTWICKLUNG.md)
liefert auf der bestehenden Schnittstelle regionale Summen
und Motorankünfte. Ihm fehlen die Einzelkontaktankünfte und
die markierten Eingänge am jeweiligen Ziel zur Messzeit.
Der gepackte H275-Checkpoint enthält den Zustand nach der
Integration. Ein Reset im gespeicherten Zustand lässt
das Potenzial vor dem Reset nicht wiederherstellen.
Der native E-15-Versuch auf drei Zellen ist daher ein
getrennter Versuch im Debian-Gast. Ein Online-Anschluss
an die optische H-Linie und die Auswahl geeigneter
Referenzereignisse für tiefe Kernzellen bleiben offen.
Auch ein extern markiertes Signal kann im geschlossenen
Desktop-Kreislauf eine Folge einer früheren eigenen
Handlung sein. Die Markierung trennt Eingangswege am
beobachteten Ziel, keine beliebigen kausalen Vorgeschichten.

## Reproduktion

Vom gemeinsamen Projektordner aus.

```bash
cargo run --offline --manifest-path NERVA/Cargo.toml --example intrinsic_evidence
python3 -B NERVA_Math/research/experiments/run_debian_continuity.py --native-evidence NERVA/target/debug/examples/intrinsic_evidence --output /tmp/nerva-e15
```
