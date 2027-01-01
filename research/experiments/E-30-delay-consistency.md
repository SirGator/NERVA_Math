# E-30 · Zeitliche Konsistenz vor der Konsolidierung

[Lean zur Blockregel](../lean/Research/LocalDynamics/DelayConsistency.lean) ·
[Lean zur Speicherung](../lean/Research/LocalDynamics/DelayWitness.lean) ·
[Lean zur Mehrdeutigkeit](../lean/Research/LocalDynamics/DelayAlias.lean) ·
[E-29](E-29-delay-tolerance.md) ·
[Versuchscode](../../../NERVA_Modell/research/intrinsic/delay_consistency.py) ·
[Tests](../../../NERVA_Modell/research/intrinsic/test_delay_consistency.py)

## Fragestellung und Herleitung

E-29 erkannte bei fünf gleich großen Blöcken die häufigere Laufzeit,
auch wenn ein ganzer Block einen anderen Zusammenhang zeigte. Kann die
Synapse die Übernahme bei solchen Widersprüchen aussetzen und danach
aus neuer Evidenz umlernen?

Wir zerlegen eine Serie an vorab festgelegten Zeitpunkten. In Block b
bezeichnet Lᵦₖ die Zahl der Fehler des Kandidaten k und Vᵦₖⱼ die Zahl
der Unterschiede zwischen k und j auf gültigen Messungen. Die lokale
Reserve gegenüber j ist

```text
Rᵦ(k,j) = Vᵦₖⱼ − 2 Lᵦₖ.
```

E-29 verlangt für jeden Konkurrenten j eine positive Summe dieser
Reserven über die Serie. E-30 prüft für jedes j ≠ k

1. In jedem Block gilt Rᵦ(k,j) ≥ 0.
2. Es gibt mindestens einen Block mit Rᵦ(k,j) > 0.

Der strikte Vergleich darf für verschiedene Gegner in verschiedenen
Blöcken gelingen. Die Summe ist dann positiv. Umgekehrt müssen bei
positiver Summe und ausschließlich nichtnegativen Reserven beide
Bedingungen gelten. Ein leerer Block liefert überall null.
Wie in E-29 müssen über die ganze Serie beide Sensorklassen sichtbar
sein. Erst drei aufeinanderfolgende Serien mit demselben Vorschlag
ändern den gespeicherten Wert. Eine offene Serie unterbricht die
Bestätigung und erhält die gespeicherte Laufzeit.

Aus Vᵦₖⱼ ≤ Lᵦₖ + Lᵦⱼ folgt, dass ein Block mit Lᵦⱼ < Lᵦₖ die Übernahme
von k ausschließt. Die Bedingung ist konservativer als ein Vergleich
der Fehlerzahlen allein. Auch gemeinsame Fehler können die Reserve
negativ machen. Eine negative Reserve beweist keinen Wechsel der Quelle.

## Versuchsaufbau und vorab festgelegte Kriterien

Wir übernehmen den kalibrierten Sensor, den eingefrorenen räumlichen
Prädiktor und das Drei-Bit-Register aus E-29. Die 64 Messtakte eines
Blocks entsprechen einem vollständigen E-27-Zyklus. Nur die Auswertung
kennt die Ursache einer Störung. Die Blockgrenzen hängen weder von der
Zahl gültiger Messungen noch vom wahren Wechselzeitpunkt ab. E-29
erhält als Kontrolle dieselben Impulse und analogen Messungen.

1. **Gleiche Summen, andere Verteilung.** Beim E-29-Wechsel (1, 3, 3, 3, 3)
   sowie bei der lokal identischen Verfälschung von 32 Messungen im ersten
   Block soll E-30 die Übernahme aussetzen. Verteilen wir dieselben 32
   Fehler phasengleich über die fünf Blöcke, sollen die Summen von E-29
   unverändert bleiben und beide Regeln 3 lernen.
2. **Preis der Zurückhaltung.** Für jedes der sechs geordneten
   Laufzeitpaare werden in zwei Blöcken je 0 bis 32 Werte gezielt zum
   Konkurrenten umgekehrt. Bei f₁ + f₂ < 32 erwarten wir von E-29 die
   wahre Laufzeit, bei Gleichheit keine Wahl, darüber den Rivalen.
   E-30 soll nur bei f₁, f₂ ≤ 16 und mindestens einem strikten < die
   wahre Laufzeit vorschlagen. Für den Rivalen gilt die symmetrische
   Bedingung mit ≥ und >. Wir zählen auch zurückgestellte richtige
   Entscheidungen. Je Fehlerzahl prüfen wir eine feste Platzierung.
3. **Komposition und Erholung.** Zwei einzeln mehrdeutige Blöcke sollen
   gemeinsam einen Kandidaten bestimmen können. Nach zwei bestätigenden
   Serien und einem Widerspruch soll der alte Wert bis zur dritten
   frischen Bestätigung erhalten bleiben. Wir wiederholen zudem alle
   drei E-29-Phasen, beide Leitungswege und den eingefrorenen Test mit
   je 768 gemeinsamen Vorhersagen. Die Fehler und Lücken werden mit
   exakt dem E-29-Verfahren auf die beiden Blöcke verteilt.
4. **Lage der Blockgrenzen.** In einem kontinuierlichen Strom von fünf
   Zyklen verschieben wir eine 64 Takte lange abweichende Phase um
   alle 64 möglichen Startpositionen ab dem zweiten Zyklus. Für jedes
   geordnete Paar bleiben die 32 Unterschiede innerhalb dieser Phase
   erhalten. E-30 sollte die häufigere Laufzeit genau dann durchlassen,
   wenn sich die 32 Unterschiede als 16 und 16 aufteilen. Wir prüfen
   zusätzlich, wie oft eine um einen halben Zyklus versetzte zweite
   Auswertung solche Fälle bemerkt. Diese Zusatzmessung dient der
   Diagnose und fließt nicht in die Entscheidung der Grundregel ein.
5. **Mehrdeutige Quelle.** In einem periodischen Block A stimmen die
   Kandidaten 1 und 3 überein. Im zweiten Block B wählen wir die gültigen
   Messzeiten so, dass dort 1 und 2 übereinstimmen. Wir vergleichen die
   physischen Laufzeiten (1, 1) und (3, 2). Bei gleichen Beobachtungen
   soll die Regel in beiden Fällen 1 wählen. Ein zusätzlicher gemeinsamer
   Fehler in A soll die Bestätigung in E-30 blockieren.

### Nachträgliche Ursachenprüfung

Im ersten Lauf blieb der Wechsel zu (3, 1) aus. Deshalb halten wir für
eine getrennte Zusatzprobe die Summen f = 24 und m = 15 fest und prüfen
alle Aufteilungen auf die zwei Blöcke für jedes der sechs geordneten
Laufzeitpaare. Fehler und Lücken liegen weiterhin an Unterschieden zum
Rivalen. Je Block gibt es 32 solche Stellen. Die beiden Werte
`2 fᵦ + mᵦ` summieren sich auf 63. Damit beide höchstens 32 betragen,
müssen sie 31 und 32 sein. Genau dann erwarten wir eine Entscheidung
von E-30 für die wahre Laufzeit. E-29 sollte sie durchgehend wählen.
Die ursprüngliche Störfolge bleibt im Hauptversuch erhalten.

## Formale Aussagen und Speicher

- `DelayConsistency.locally_certified_iff` beweist die Äquivalenz zum
  E-29-Zertifikat mit der zusätzlichen schwachen Blockbedingung.
  `locally_certified_unique` sichert die Eindeutigkeit. Der Satz
  `local_loss_vetoes_certificate` begründet das Veto bei einem lokal
  besseren Rivalen. Nach `locally_certified_of_budgets` genügt für jeden
  Gegner `2 fᵦ + mᵦ ≤ Dᵦₖⱼ` in jedem Block mit strikter Ungleichung in
  mindestens einem Block. D zählt die Unterschiede vor den Ausfällen.
  Die Sichtbarkeit beider Klassen wird zusätzlich geprüft.
- `DelayWitness.weak_precludes_other_strict` zeigt, warum wir die Richtung
  eines strikten Vergleichs vergessen dürfen. Wenn k das Paar übersteht,
  kann der strikte Vergleich nur für k gesprochen haben.
  `compressed_iff_locally_certified` beweist die Gleichwertigkeit der
  gespeicherten Bits mit der Blockregel bei vollständiger Gegnerliste.
  `weak_across_append` und `pair_witness_append` begründen das Zusammenführen
  der Kandidaten durch UND und der strikten Vergleiche durch ODER.
- `DelayAlias.equal_observations`, `each_block_alone_uncertified`,
  `changing_never_one` und `changing_certifies_one` belegen an zwei
  gültigen Messungen je Block, dass eine zusammengefasste Wahl eindeutig
  sein kann, obwohl die gewählte Laufzeit physisch nie vorkam.

Die drei Kandidaten und drei ungeordneten Paare benötigen zwischen
den Blöcken jeweils eine Drei-Bit-Maske. Die sechs laufenden Zähler
brauchen bei maximal 64 Messungen pro Block je sieben Bit. Gegenüber
E-29 spart dies genau die sechs Bit für die Masken ein. Mit Register
(3), Anlauf (2), gültiger Anzahl (8), Klassenmaske (2) und dreiteiliger
Bestätigung samt Speicher (6) reichen bei maximal 128 Messungen pro
Serie weiterhin **69 veränderliche Bits je Ausgabe**. Die fünfteiligen
Serien mit 320 Messungen brauchen ein weiteres Bit für die gültige
Anzahl. Diese Codierung setzt vorgegebene Blockgrenzen voraus. Sie
enthält keine zusätzliche versetzte Auswertung. Das Versuchsprotokoll
führt getrennte Kopien der Zähler. Der Lerner selbst erhält pro Takt
einen Impuls und eine optionale analoge Messung.

## Ergebnisse

### Zeitliche Verteilung und Schutz des Speichers

| Versuch über fünf Blöcke | Fehler der Laufzeit 3 pro Block | E-29 nach drei Serien | E-30 nach drei Serien |
|---|---|---|---|
| Tatsächlicher Wechsel von 1 auf 3 | 32, 0, 0, 0, 0 | 3 | offen |
| Laufzeit 3 mit verfälschtem ersten Block | 32, 0, 0, 0, 0 | 3 | offen |
| Laufzeit 3 mit verteilten Fehlern | 7, 7, 6, 6, 6 | 3 | 3 |

Die ersten beiden Arme erzeugten bei identischen Impulsen dieselben
analogen Werte. In allen drei Armen zählte E-29 die Fehler (128, 160, 32)
und die Paarabstände (160, 160, 160). E-30 trennt die zeitlichen
Verteilungen. Die Ursache des Widerspruchs bleibt offen.

Im Erholungsversuch lernten beide Verfahren zunächst 1. Nach zwei
Serien für 3 folgte die gemischte Serie aus der ersten Tabellenzeile.
E-29 übernahm sofort 3. E-30 behielt 1 und übernahm 3 erst nach drei
weiteren durchgehend passenden Serien. Die Unterbrechung setzte nur
die kurze Bestätigung zurück.

### Richtige und falsche Entscheidungen

In den 6 × 33² = 6.534 Zweiblockversuchen mit gezielten Fehlern ergab
sich folgende Zuordnung. Gezählt sind Vorschläge nach einer Serie.

| Entscheidung E-29 | E-30 richtig | E-30 offen | E-30 falsch |
|---|---:|---:|---:|
| Richtig | 1.728 | 1.440 | 0 |
| Offen | 0 | 198 | 0 |
| Falsch | 0 | 1.440 | 1.728 |

E-30 verhinderte 1.440 falsche Entscheidungen und stellte ebenso viele
richtige zurück. Die Hälfte der getroffenen Entscheidungen blieb in
diesem symmetrisch aufgebauten Versuch falsch. Die Verteilung der
gezielten Fehler ist ein Belastungstest. Aus diesen Anteilen lässt sich
keine Fehlerwahrscheinlichkeit in einem Gewebe ableiten.

### Umlernen unter den Störungen von E-29

Die beiden Wege ergaben dieselben Trefferzahlen. Jede Tabellenzelle
zählt die gemeinsamen Vorhersagen beider eingefrorener Ausgaben auf
der umgekehrten Reizfolge mit den zwölf E-27-Eingangsstörungen.
Alle 36 Berichte der parallel laufenden E-29-Regel stimmen mit dem
vorherigen Versuch überein.

| Physisch | (f, m) pro Ausgabe und Serie | E-29 je Weg | E-30 je Weg | Gespeichert in E-30 |
|---|---|---:|---:|---|
| (2, 3) | (31, 0) | 768/768 | 768/768 | (2, 3) |
| (3, 1) | (24, 15) | 768/768 | **192/768** | (2, 3) |
| (2, 3) | (0, 63) | 768/768 | 768/768 | (2, 3) |

**Der Wechsel misslang.** In der mittleren Phase verteilen sich die
Störungen zum alten Rivalen auf (16, 7) und (8, 8). Die zugehörigen
Reserven für die neue Laufzeit sind 25 − 32 = −7 und 24 − 16 = 8.
E-29 akzeptiert die Summe +1. E-30 verwirft den Vorschlag wegen −7.
Die Treffer in der letzten Phase erklären sich durch den unverändert
gespeicherten Wert. Sie belegen kein erneutes Umlernen.

Die Zusatzprobe ergab je geordnetem Paar 344 zulässige Aufteilungen
der 24 Fehler und 15 Lücken auf die beiden Blöcke. E-29 wählte in allen
344 die wahre Laufzeit, E-30 nur in **16 von 344**. Das waren genau die
Aufteilungen mit den Werten 31 und 32 in beliebiger Reihenfolge.

### Einfluss der Blockgrenzen

In 378 von 384 Fällen verhinderte E-30 die Übernahme der häufigeren
Laufzeit bei einer eingeschobenen abweichenden Phase. Bei den übrigen
sechs verteilten sich die 32 Unterschiede gleichmäßig auf zwei
Blöcke. Der Versatz innerhalb des zweiten Zyklus betrug für das Paar
1 und 2 jeweils 34 Takte, für 1 und 3 jeweils 36 und für 2 und 3
jeweils 35. Die beiden Richtungen ergaben dieselben Werte.

Die um 32 Takte versetzte Auswertung übersah zehn Fälle. Keiner davon
gehörte zu den sechs Fällen der ersten Auswertung. Beide Einteilungen
zusammen hätten somit alle 384 geprüften Wechsel bemerkt. Diese
Beobachtung gilt für die verwendete Folge und Phasendauer. Das
folgende Gegenbeispiel bleibt auch bei neuen Blockgrenzen bestehen.

### Eine gelernte Laufzeit, die nie vorkam

Die Bitfolgen sind vom jüngsten zum ältesten Impuls geordnet. In A
erzeugt eine Zweierperiode die Historien 010 und 101. In B verwenden
wir eine Viererperiode und lassen den Sensor aus, wenn die letzten
beiden Impulse verschieden waren. Übrig bleiben 001 und 110.

| Block | Gültige Messungen | Fehler für 1, 2, 3 | Passende Laufzeiten |
|---|---:|---|---|
| A | 64 | 0, 64, 0 | 1 und 3 |
| B | 32 | 0, 0, 32 | 1 und 2 |

Das einzige gemeinsame Mitglied ist 1. Die konstante Laufzeit (1, 1)
und der Wechsel (3, 2) erzeugten einschließlich der Lücken exakt
dieselben lokalen Impulse und analogen Messungen. Beide Regeln
speicherten in beiden Fällen 1. Im zweiten Fall war **kein einziger
Block** durch diese Laufzeit erzeugt worden. Die Eindeutigkeit gilt
innerhalb der Annahme einer konstanten Laufzeit.

Im konstanten Arm genügte ein einziger umgekehrter Wert in A, um
die Übernahme durch E-30 zu verhindern. Der Abstand zwischen 1 und 3
ist dort null. Beide machen nun einen Fehler. Die Reserve ist −2.
E-29 konnte weiterhin 1 bestimmen.

## Entscheidung und Reproduktion

Wir behalten E-29 als Vergleich und verwenden das Blockveto vorerst
zur Diagnose. Ein allgemeiner Einsatz wäre angesichts des ausgefallenen
Umlernens verfrüht. Der nächste kleine Versuch sollte prüfen, ob eine
zusätzliche gültige Beobachtung an einer gezielt unterscheidenden
Impulsfolge die Mehrdeutigkeit auflöst. Das setzt voraus, dass die
Quelle während dieser Prüfung stabil bleibt. STDP, der Ereigniskern
und die Debian-Referenzen bleiben unverändert.

In `NERVA_Math` kompiliert `lake build +Research.LocalDynamics` die drei
Module. Aufruf aus `NERVA_Modell/research` mit einem freien Ausgabepfad.

```bash
python3 -B -m unittest -v intrinsic.test_delay_consistency intrinsic.test_delay_tolerance
python3 -B -m intrinsic.delay_consistency /tmp/nerva-e30.json
```
