# E-29 · Fehlertoleranz beim Lernen der Laufzeit

[Lean zur Fehlergrenze](../lean/Research/LocalDynamics/DelayTolerance.lean) ·
[Lean zum Grenzfall](../lean/Research/LocalDynamics/DelayBoundary.lean) ·
[E-28](E-28-decaying-trace.md) ·
[Versuchscode](../../../NERVA_Modell/research/intrinsic/delay_tolerance.py) ·
[Tests](../../../NERVA_Modell/research/intrinsic/test_delay_tolerance.py)

## Frage und Herleitung

Wie viele fehlerhafte oder fehlende Sensorreferenzen verträgt die
Laufzeitbestimmung? Wir behalten das Drei-Bit-Register aus E-28 und
den bereits gelernten räumlichen Prädiktor aus E-26. In jedem Takt
gibt es drei Vorhersagen für den Sensorwert, je eine aus dem eigenen
Impuls vor einem, zwei oder drei Takten.

Für jede Laufzeit k zählen wir die Abweichungen Lₖ von der korrigierten
Referenz. Für jedes Paar k, j zählen wir außerdem, wie oft sich beide
Vorhersagen unterscheiden. Dₖⱼ bezeichnet diese Zahl auf allen Takten,
Vₖⱼ die Zahl auf den gültigen Takten. Die Lernregel verwendet nur L und
V. Bei m fehlenden Messungen gilt

```text
Dₖⱼ ≤ Vₖⱼ + m        Vₖⱼ ≤ Lₖ + Lⱼ.
```

Jede fehlende Messung verdeckt höchstens einen Unterschied pro Paar.
Bei jeder gültigen Messung mit verschiedenen Vorhersagen liegt mindestens
eine davon falsch. Wir schlagen k nur bei beiden beobachteten Klassen
und `2 Lₖ < Vₖⱼ` für alle anderen j vor. Damit ist `Lₖ < Lⱼ`.
Die tatsächliche Laufzeit und die Zahl der absichtlich eingefügten
Fehler sind der Lernregel unbekannt.

Für einen während der Serie konstanten, korrekt abbildbaren Zusammenhang
mit wahrer Laufzeit k sind f = Lₖ falsche **gültige** Referenzen.
Die Bedingung `2 f + m < minⱼ≠ₖ Dₖⱼ` reicht für die Abstandsprüfung.
Im balancierten E-28-Versuch kommen die acht Impulstripel in 128
Messtakten jeweils 16-mal vor. Jedes Paar unterscheidet sich 64-mal.
Da beide Klassen je 64-mal vorkommen und höchstens 63 Werte betroffen
sind, bleiben unter dieser Bedingung auch beide Klassen sichtbar.

## Versuchsaufbau und vorab festgelegte Kriterien

Der Simulator kehrt bei einem Fehler gezielt den binären Außenreiz
im analogen Messwert um. Die additive Eigenrückwirkung und der
Messfehler von ±1/16 bleiben erhalten. Eine Lücke liefert keine
Messung. Bei ihr laufen die Impulsbits weiter, alle sechs Zähler
bleiben unverändert. Drei aufeinanderfolgende Serien müssen denselben
Vorschlag liefern. Eine offene Entscheidung beendet die kurze
Bestätigung und erhält die gespeicherte Laufzeit.

1. Wir prüfen alle sechs geordneten Paare aus wahrer und konkurrierender
   Laufzeit. Fehler und Lücken liegen gezielt an Stellen, an denen
   der Konkurrent anders vorhersagt. Für alle ganzzahligen Kombinationen
   mit `2 f + m < 64` soll die wahre Laufzeit gewählt werden. Bei
   `2 f + m = 64` soll diese Anordnung einen Gleichstand erzwingen.
2. Wir messen 31, 32 und 33 gezielte Fehler. Nach 33 kann der falsche
   Kandidat die Prüfung bestehen. Zusätzlich sollen 31 Fehler und
   zwei Lücken die Wahl offenlassen, wenn die Lücken Unterschiede
   verdecken. Liegen beide Lücken bei identischen Vorhersagen aller
   Kandidaten, soll die wahre Laufzeit weiterhin erkennbar sein.
3. Wir wiederholen die E-28-Laufzeiten (2, 3), (3, 1) und (2, 3)
   für gerade und gekreuzte Weiterleitung. Pro Ausgabe und Serie
   verwenden wir in diesen Phasen jeweils (f, m) = (31, 0), (24, 15)
   und (0, 63). Die Übernahme soll jeweils in der dritten Serie
   erfolgen. Mit festgehaltenen Vorhersagen sollen in jeder Phase
   768/768 unbeschädigte Prüfmuster gelingen. Die strenge Regel aus
   E-28 erhält dieselben gestörten Messungen.
4. Bei gleichbleibender Laufzeit 3 verfälschen wir während eines
   von fünf 64er-Blöcken die Referenzen so, dass sie zu Laufzeit 1
   passen. Ein zweiter Arm wechselt tatsächlich von 1 zu 3. Wir
   erwarten gleiche Messungen in beiden Armen und einen Vorschlag
   für 3. Die Laufzeitwahl allein kann diese Ursachen dann nicht trennen.

## Formale Aussagen

Im Modul `DelayTolerance` gelten die Aussagen für beliebige endliche
Messreihen. Alle Kandidaten sehen pro Takt dieselbe optionale Referenz.

- `difference_le_observed_add_missing` und `observed_difference_le_losses`
  beweisen die beiden Zählschranken. `certified_strict_minimizer` und
  `certified_unique` sichern das eindeutige Minimum der beobachteten Fehler.
- `certify_of_error_and_missing_budget` liefert die hinreichende Bedingung
  für beliebige Abstände. `certify_at_most_31_errors_one_missing` behandelt
  den Grenzfall unmittelbar unter 64.
- `predicted_class_le_observed_add_loss_missing` beschränkt den Verlust
  einer Klasse durch falsche und fehlende Werte. Der gemeinsame Satz
  `certified_and_both_classes_of_64` garantiert bei mindestens 64
  Vorhersagen jeder Klasse, mindestens 64 Unterschieden zu jedem Rivalen
  und `2 f + m < 64` auch die Klassenbedingung der Implementierung.

Das Modul `DelayBoundary` betrachtet die acht Dreierfolgen mit je 16
einzeln unterscheidbaren Kopien. `sample_count`, `true_count` und
`distinct_delays_distance` liefern die Werte 128, 64 und 64.
`unique_with_at_most_31_errors` gilt für jede Platzierung der Fehler.
Bei 32 Fehlern kann das logische UND zweier Vorhersagereihen die gemeinsame
Referenz bilden. `common_has_32_errors` und `no_uniform_32_error_decoder`
zeigen, dass dann kein Verfahren aus diesen Daten stets die richtige
Laufzeit nennen kann. `erased_views_equal` und `exactly_64_erasures`
belegen die Mehrdeutigkeit beim Ausfall aller 64 Unterschiede.
Die Übereinstimmung der simulierten Impulsfolgen mit der angenommenen
Verteilung wird im Python-Test geprüft.

## Ergebnisse

### Fehler und Lücken

Bei jedem der sechs geordneten Paare wählte die Regel in allen 1.056
Fällen unter der Grenze die wahre Laufzeit. In den jeweils 33 gezielten
Grenzfällen hatten die beiden Laufzeiten gleich viele Fehler. Insgesamt
ergaben sich **6.336 richtige Entscheidungen und 198 offene Gleichstände**.
Der Simulator prüfte je Zahlenpaar (f, m) und Laufzeitpaar eine gezielte
Platzierung auf Ausgabe 0 bei gerader Weiterleitung. Er kehrte zuerst
Einsen in Nullen um und löschte anschließend weitere Unterschiede.
Die Aussage über beliebige Platzierungen unter der Grenze folgt aus Lean.

Die folgende Gegenprobe hat die wahre Laufzeit 3 und den Konkurrenten 1.
Zu Beginn jeder Tabellenzeile ist der Speicher leer. Die drei Serien
laufen ohne Zurücksetzen hintereinander. Die Fehlerzahlen und Abstände
sind in allen drei Serien gleich.

| f | m | Ort der Lücken | V₁₃ | L₁ | L₃ | Gespeichert nach drei Serien |
|---:|---:|---|---:|---:|---:|---|
| 31 | 0 | – | 64 | 33 | 31 | 3 |
| 32 | 0 | – | 64 | 32 | 32 | offen |
| 33 | 0 | – | 64 | 31 | 33 | **falsch 1** |
| 31 | 1 | Unterschiede | 63 | 32 | 31 | 3 |
| 31 | 2 | Unterschiede | 62 | 31 | 31 | offen |
| 31 | 2 | alle stimmen überein | 64 | 33 | 31 | 3 |
| 0 | 64 | Unterschiede | 0 | 0 | 0 | offen |

Die Position der Lücken entscheidet mit. Die Regel kann oberhalb der
garantierten Grenze noch richtig liegen. Umgekehrt lässt sie manche
eindeutigen Minima offen. Bei 32 umgekehrten Werten an Stellen, an denen
alle drei Kandidaten übereinstimmen, sind die Fehlerzahlen (96, 96, 32).
Laufzeit 3 hat die wenigsten Fehler, erreicht mit `2 × 32 = 64` aber
keinen positiven Abstand zur Entscheidungsgrenze.

Ein einzelner balancierter 64er-Block hat nur 32 Unterschiede pro Paar.
Dort ergaben 15, 16 und 17 gezielte Fehler jeweils 3, offen und falsch 1.
Weitere 256 ruhige Takte ließen in der Probe mit 31 Fehlern und einer
Lücke alle sechs Zähler unverändert. Eine periodische Folge der Länge
zwei machte die Laufzeiten 1 und 3 auch bei fehlerfreien Messungen
ununterscheidbar.

### Lernen, Umlernen und Rückkehr

Jede Serie enthält zwei Blöcke mit je vier Vorlauftakten und 64
Messungen. Die Hintergrundwerte sind 0 und je nach Serie 5/4, 19/16
oder 21/16. In der ersten Phase ist der gezielte Konkurrent 1, danach
die zuvor gespeicherte Laufzeit. Beide Ausgaben durchlaufen alle drei
Phasen ohne Zurücksetzen des Speichers.

| Laufzeiten | f je Serie und Ausgabe | m | Kleinster Wert von Vₖⱼ − 2 Lₖ für die wahre Laufzeit | Gerade | Gekreuzt |
|---|---:|---:|---:|---:|---:|
| (2, 3) | 31 | 0 | 2 | 768/768 | 768/768 |
| (3, 1) | 24 | 15 | 1 | 768/768 | 768/768 |
| (2, 3) | 0 | 63 | 1 | 768/768 | 768/768 |

Alle zwölf Übernahmen erfolgten in der dritten Serie. Die strenge
E-28-Regel erhielt parallel dieselben Werte. Sie lieferte in keiner
der 36 Einzelserien einen Vorschlag und blieb ohne gespeicherte Laufzeit.
Damit fehlt ihr eine zeitlich zugeordnete Vorhersage für diesen Test.

Die Treffer zählen gemeinsame Vorhersagen beider eingefrorener Ausgaben
auf der umgekehrten Reizfolge mit zwölf Kombinationen aus Hintergrund
und Eingangsstörungen aus E-27. Während der Prüfung wurden keine
zusätzlichen Referenzen umgekehrt oder gelöscht. Der kleinste Abstand
zur Feuerschwelle betrug 1/4. Die Treffer belegen die gelernte Zuordnung.
Fehlerhafte Einzelmessungen werden dabei nicht rekonstruiert.

### Was die Bestätigung übersieht

Im ersten Arm galt die Laufzeitfolge (1, 3, 3, 3, 3). Im zweiten galt
stets 3, wobei der Simulator im ersten Block alle 32 Unterschiede zu 1
umkehrte. **Sämtliche Impulse und analogen Messwerte waren paarweise
identisch**, einschließlich der Vorlauftakte. In beiden Armen ergaben
sich pro Serie 320 gültige Messungen, die Fehlerzahlen (128, 160, 32)
und die Paarabstände (160, 160, 160). Beide lernten 3.

Damit kann auch ein Verfahren mit der vollständigen lokalen Messreihe
diese beiden Ursachen nicht sicher unterscheiden. Eine Auswertung
einzelner Blöcke könnte den Widerspruch erkennen und die Übernahme
aufschieben. Zur Zuordnung der Ursache braucht es zusätzliche Information
oder eine begründete Annahme über die zeitliche Verteilung der Fehler.

## Aufwand und Grenzen

Pro Ausgabe reichen für höchstens 128 Messungen je Serie sechs Zähler
mit je acht Bit. Zusammen mit Impulsregister (3), Anlauf (2), gültiger
Anzahl (8), Klassenmaske (2), Vorschlag (2), Bestätigungszähler (2)
und gespeicherter Laufzeit (2) ergeben sich **69 veränderliche Bits**
gegenüber 24 beim strengen Register in E-28. Das geerbte Feld
`possible` bleibt in E-29 konstant. Diese Rechnung beschreibt eine
mögliche Codierung ohne Python-Objektkosten, Kalibrierung, räumlichen
Prädiktor und Versuchsprotokoll. Die längeren Gegenproben verwenden
größere Ganzzahlen. Nur der Simulator hält ganze Serien vor.

Das Ergebnis gilt für den kalibrierten binären Sensor, einen passenden
räumlichen Prädiktor und eine innerhalb der Serie feste Laufzeit aus
{1, 2, 3}. Die drei Bestätigungen schützen vor einzelnen widersprüchlichen
Serien. Wiederkehrende gerichtete Fehler können eine falsche Laufzeit
festigen. Vor einer Übertragung in rückgekoppelte Gewebe bleibt zu
prüfen, wann lokale Widersprüche die Konsolidierung unterbrechen sollen.
STDP und die Debian-Referenzen bleiben unverändert.

## Reproduktion

In `NERVA_Math` kompiliert `lake build +Research.LocalDynamics` beide
Module. Aufruf aus `NERVA_Modell/research` mit einem freien Ausgabepfad.

```bash
python3 -B -m unittest -v intrinsic.test_delay_tolerance intrinsic.test_decaying_trace
python3 -B -m intrinsic.delay_tolerance /tmp/nerva-e29.json
```
