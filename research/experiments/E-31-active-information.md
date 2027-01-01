# E-31 · Aktive Informationsgewinnung durch Prüfimpulse

[Paarvergleich](../lean/Research/LocalDynamics/ActiveDisagreement.lean) ·
[Prüfwege](../lean/Research/LocalDynamics/ActiveProbe.lean) ·
[Auswahl](../lean/Research/LocalDynamics/ActivePolicy.lean) ·
[Antrieb](../lean/Research/LocalDynamics/ProbeDrive.lean) ·
[Messkontrast](../lean/Research/LocalDynamics/ProbeContrast.lean) ·
[E-30](E-30-delay-consistency.md) ·
[Versuchscode](../../../NERVA_Modell/research/intrinsic/active_information.py) ·
[Tests](../../../NERVA_Modell/research/intrinsic/test_active_information.py)

## Frage und Modellannahme

Kann eine lokale Lernregel aus ihren verbleibenden Hypothesen selbst
ableiten, wann und wo sich ein zusätzlicher Impuls lohnt? In E-30
reichte weiteres passives Beobachten der gleichen Reizfolgen für die
Unterscheidung zweier Welten nicht aus.

Für diesen kleinen Versuch erhält der Lerner zwei einzeln steuerbare
Ausgänge A und B und einen Sensor. Ein Impuls kann über die Umwelt eine
zusätzliche Einheit am Sensor nach einem, zwei oder drei Takten bewirken.
Es gibt höchstens einen solchen Weg. Die siebte Hypothese lautet
„kein wirksamer Weg“. Diese Eingriffsmöglichkeit wird im Simulator ausdrücklich
angenommen. In E-26 bis E-30 bewirkte der eigene Ausgang lediglich das
bekannte lokale Echo. Ein solches Echo allein begründet keinen externen Weg.

## Herleitung

Für eine Kandidatenmenge C mit n Elementen und eine Aktion a sei pₐ(h)
die unter h erwartete Antwort an den lesbaren Zeitstellen. Ruhe ergibt
überall null. Ein Impuls liefert beim passenden Ausgang genau an der
passenden Zeitstelle eine Eins. Die Unsicherheit messen wir als Zahl
offener Hypothesenpaare U(C) = n(n−1)/2. Für jede mögliche Antwort y
bleibt die Menge Cᵧ der dazu passenden Hypothesen übrig.

```text
G(C,a) = U(C) − Σᵧ U(Cᵧ).
```

G zählt die Paare, die verschiedene Antworten vorhersagen. Bei gleicher
Gewichtung aller Kandidaten ist 2G/n die mittlere Zahl ausgeschlossener
Kandidaten für n > 0. Die Regel benötigt dafür keine Wahrscheinlichkeiten.
Für dieses Modell reicht es, die q noch möglichen Wege zu zählen, die
ein Impuls an einer lesbaren Stelle treffen könnte. Jeder davon liefert
eine eigene Antwort. Die übrigen n−q sagen dieselbe Nullfolge voraus.
Somit gilt `G = q(2n−q−1)/2`.

Die Regel wählt die Aktion mit dem größten positiven G, bei Gleichstand
zuerst A. Ohne positiven Gewinn bleibt sie ruhig. Ein einzelner Kandidat,
mehrere derzeit untrennbare Kandidaten und eine leere Menge nach einem
Widerspruch sind drei verschiedene Zustände. Fehlende Werte schließen
keinen Weg aus. Die Auswahl erhält weder den wahren Weg noch eine Belohnung.

## Messung

Für jeden Prüfimpuls vergleichen wir einen Ruhedurchgang und einen
Impulsdurchgang mit gleichem Hintergrund bᵢ am jeweiligen Zeitpunkt i.
Pro Durchgang betrachten wir die drei Folgetakte. Zwischen Prüfungen
überlagern sich keine Impulsantworten.

```text
z⁰ᵢ = bᵢ + e⁰ᵢ
z¹ᵢ = bᵢ + sᵢ + λ · 1[i=1] + e¹ᵢ
```

sᵢ ist die unbekannte externe Antwort. Der Lerner sieht nur die
Messwerte und die eigene Aktion. Die Differenz hebt bᵢ auf. Die
E-26-Kalibrierung begrenzt das Echo λ. Der Fehler der Differenz ist
höchstens 2ε bei Einzelfehlern bis ε = 1/16. Daher klassifizieren wir
das ganze verbleibende Intervall gegen 1/2. Mit beiden Kalibrierungen
gilt `high − low + 4ε = 7/16 < 1/2`.

## Vorab festgelegte Prüfungen

1. **Auswahl.** Für alle 127 nichtleeren Teilmengen und alle 64
   Verfügbarkeitsmuster der sechs Ausgangs- und Zeitkombinationen
   muss die schnelle Rechnung dem direkten Paarvergleich entsprechen.
   Bei vollständiger Sicht soll jeder enthaltene wahre Kandidat in
   höchstens zwei Impulsen eindeutig werden. Bei fehlenden Werten
   darf die Wahrheit unter den Modellannahmen nie ausgeschlossen werden.
2. **Analoge Messung.** Alle sieben Welten, beide Echo-Kalibrierungen
   und alle 64 Kombinationen der Fehlergrenzen für drei Messpaare
   sollen den richtigen Weg oder die Abwesenheit eines Wegs ergeben.
   Wir vergleichen Ruhe, zwei feste Impulse, alle vier gleich gewichteten
   Aktionsfolgen der Länge zwei und die selbst beendete Prüfung.
3. **Gezieltes Nachprüfen.** Nach je einem Impuls auf A und B fehlt
   genau eine der sechs Zeitstellen. Die übrigen Antworten sind null.
   Für jede Lücke ist entweder der fehlende Weg oder kein Weg wahr.
   Ein weiterer Impuls soll alle zwölf Fälle klären. Bei weiterhin
   unlesbarer Stelle soll die Regel ohne Entscheidung ruhen.
4. **Rückbezug auf E-30.** Wir lesen die möglichen Laufzeiten aus den
   beiden passiven Blöcken getrennt aus. Pro Block bleiben beide
   Ausgänge zu jeder passenden Laufzeit und der unwirksame Weg möglich.
   Für die aktive Prüfung nehmen wir an, dass der Kontext wiederholbar
   ist und ein vorhandener Wirkweg die aktuelle passive Laufzeit hat.
   Wir prüfen die Folgen (1, 1) und (3, 2) bei beiden Ausgangszuordnungen
   sowie das Fehlen eines Wirkwegs. Die Antworten sollen die beiden
   Folgen bei vorhandener Kopplung unterscheiden.
5. **Gegenproben.** Ohne externen Weg prüfen wir den Einfluss eines
   unberücksichtigten Echos. Ein Hintergrundsprung um eins zwischen
   Ruhe und Impuls soll einen echten Effekt vortäuschen können. Eine
   widersprüchliche Doppelantwort soll die Modellannahme verwerfen.

Die Versuche prüfen kurzfristige Identifikation. Sie ändern weder
Gewichte noch die bestätigte Langzeiterinnerung aus E-30.

## Ergebnisse

### Wann entsteht Antrieb?

Bei sieben Hypothesen sind 21 Paare offen. Jeder Ausgang trennt anfangs
15 Paare. Wirkt der erste Impuls über den getesteten Weg, bestimmt die
Position der Eins die Laufzeit. Bei drei Nullen bleiben vier Hypothesen
übrig. Der bereits geprüfte Ausgang trennt jetzt kein Paar mehr. Der
andere trennt alle sechs übrigen Paare. Auch drei weitere Nullen liefern
Information. Sie lassen nur „kein wirksamer Weg“ übrig.

Nach der ersten Messreihe haben wir die Auswahl vereinfacht. Für zwei
Ausgänge mit x und y sichtbaren Kandidaten gilt x + y ≤ n, da jeder Weg
genau einem Ausgang gehört. Bei y > x folgt

```text
2 G(y) − 2 G(x) = (y − x)(2 n − 1 − x − y) > 0    für n ≥ 2.
```

Jeder mögliche Weg mit lesbarer Antwort liefert seinem Ausgang eine
Einheit Antrieb. Bei mindestens zwei Kandidaten und mindestens einer
Einheit Antrieb feuert genau ein Ausgang mit maximalem Antrieb. Das
gemeinsame Signal „mehr als ein Kandidat“ verhindert Selbstanregung
nach einer eindeutigen Wahl. Der Gleichstand bei positivem Antrieb
wird fest zugunsten von A aufgelöst. Die vollständige Paarrechnung
dient im Code nur zur Nachprüfung und Protokollierung.

Die Auswahl stimmte in allen **8.128 Kombinationen** aus Startmenge
und Sichtbarkeit mit direktem Paarzählen überein. Für jede Kombination
prüften wir alle in ihr möglichen wahren Wege. In 14.475 der 28.672
Fälle war die Zuordnung eindeutig. Bei 14.197 blieb Mehrdeutigkeit.
Immer blieb genau die Teilmenge übrig, die sich mit sämtlichen verfügbaren
Messungen vereinbaren ließ. Diese Zählung enthält auch anfangs eindeutige
Mengen. Ein Ausfall wurde nie als gemessene Null eingesetzt.

### Analoge Prüfung und Aufwand

Der Hintergrund in den drei Folgetakten war (3/4, −1/4, 5/4).
Die beiden Echo-Kopplungen 3/4 und 7/8 stammen aus E-26.
Alle Angaben zählen eindeutig richtige Zuordnungen. Eine offene
Entscheidung zählt nicht als Treffer.

| Vorgehen | Eindeutig richtig | Prüfimpulse insgesamt |
|---|---:|---:|
| Nur Ruhe | 0/896 | 0 |
| Zweimal A | 384/896 | 1.792 |
| Zweimal B | 384/896 | 1.792 |
| A und dann B | 896/896 | 1.792 |
| B und dann A | 896/896 | 1.792 |
| Aktive Auswahl mit Abbruch | 896/896 | 1.408 |

Gleiches Gewicht für AA, AB, BA und BB ergibt 2.560 eindeutige
Entscheidungen in 3.584 Fällen. Die aktive Auswahl sparte gegenüber
den beiden vollständigen festen Folgen 384 Impulse (21,4 %).
Bei voller Sicht und allen sieben Startkandidaten ergibt eine feste
Reihenfolge A, B **mit demselben frühen Abbruch** dieselbe Leistung.
Die Einsparung in dieser Probe erklärt sich vollständig durch den
Abbruch. Ein Prüfimpuls erfordert zusätzlich den gepaarten Ruhedurchgang.
Die Zählung ist keine Messung des Energieverbrauchs.

### Gezielte Wiederholung

Fehlte beispielsweise die Messung für B nach zwei Takten, blieben
nach den ersten beiden Prüfungen die Kandidaten „B nach zwei Takten“
und „kein Weg“. Solange der zweite Takt gesperrt war, brachten beide
Ausgänge null Gewinn. Nach Freigabe trennte nur B die beiden Kandidaten.

Für jede der sechs möglichen Lücken prüften wir beide verbleibenden
Welten. Die Regel wartete bei weiter gesperrter Stelle in allen zwölf
Fällen. Nach Freigabe klärte sie **12/12** Fälle mit einem weiteren
Impuls. Ein vorab festgelegter Ausgang erreichte jeweils **6/12**.
Die erste Verfügbarkeit und das spätere Öffnen der Messstelle gibt
der Simulator vor. Der Lerner wählt, ob und wo er einen Impuls sendet.

### Was E-30 jetzt unterscheiden kann

Die passiven Impuls- und Messfolgen der beiden Welten blieben identisch.
Im ersten Block passten die Laufzeiten 1 und 3, im zweiten 1 und 2.
Wir hielten diese beiden Mengen getrennt. Für jede der drei E-28-
Hintergrundstufen, beide physischen Folgen und beide Ausgangszuordnungen
bestimmte die aktive Prüfung die korrekte Folge. Damit gelangen **12/12**
Zweiblockversuche mit einem Wirkweg. In den sechs Kontrollen ohne
Wirkweg ergab sich pro Block „kein Weg“. Der passive Zeitverlauf ließ
sich in diesen Kontrollen durch den Eingriff nicht bestimmen.

Die Zusatzbeobachtungen stammen aus simulierten Wiederholungen des
jeweiligen Kontexts. Sie erlauben keine rückwirkende Rekonstruktion
einer bereits vergangenen, unwiederholbaren Situation.

### Grenzen der kausalen Interpretation

| Gegenprobe | Ergebnis |
|---|---|
| Kein Wirkweg, Echo bei A ignoriert | Fälschlich A nach einem Takt |
| Dieselben Sensorbedingungen mit Echo-Korrektur | Kein Wirkweg |
| Kein Wirkweg, Hintergrund steigt im zweiten Takt um eins | Fälschlich A nach zwei Takten |
| Zwei positive Antwortzeiten bei einem Impuls | Leere Kandidatenmenge, Widerspruch |

Der Hintergrundsprung und ein echter Weg liefern exakt dieselben
Messwertpaare. Eine zusätzliche Wiederholung bei demselben systematischen
Fehler kann die beiden Erklärungen nicht trennen. Auch ein zweiter
unbekannter Wirkweg, eine falsche Anfangsmenge oder ein Wechsel der
Laufzeit während des Versuchs verletzen die Voraussetzungen. Eine
leere Menge deckt nur einen Teil solcher Modellfehler auf.

## Formale Aussagen

- `ActiveDisagreement.gain_eq_sum_card_sub` verbindet die Zahl
  getrennter **geordneter** Paare mit der Summe der Ausschlüsse. Lean
  zählt 2G. `gain_eq_zero_iff` und `gain_maximizer_preserves_and_shrinks`
  zeigen, wann eine Beobachtung bei korrekten Vorhersagen die Menge
  verkleinert und die Wahrheit erhält.
- `ActiveProbe.one_action_not_injective` und
  `panel_injective_iff_full_coverage` zeigen, warum ein einzelner
  Impuls keine Garantie für alle sieben Fälle geben kann. Fehlt bei
  beliebig vielen Prüfungen eine bestimmte Ausgangs- und Zeitkombination,
  bleibt der zugehörige Weg vom unwirksamen Weg ununterscheidbar.
- `ActivePolicy.two_maximizing_probes_identify` garantiert bei vollständigen
  Antworten für jede Startmenge mit wahrer Hypothese und beliebigem
  Gleichstandsentscheid unter den Maximierern Eindeutigkeit nach spätestens
  zwei Prüfungen. `full_panel_active_gain` bestätigt 30 geordnete Paare.
- `ProbeDrive.gain_difference`, `gain_lt_iff_for_disjoint_ports`,
  `gain_zero_at_most_one` und `gain_positive` zeigen, wann der Vergleich
  der beiden Antriebe die Rangfolge der berechneten Gewinne wiedergibt
  und wann Ruhe angemessen ist. Die Zuordnung der Zählformel zu den
  konkreten Vorhersagen prüfen wir für alle 8.128 Fälle in Python.
- `ProbeContrast.pair_sound` und `pair_complete` begründen die Klassifikation
  bei gültigen Fehlergrenzen. `shifted_base_alias` belegt die Verwechslung
  mit einer Grundwertänderung.

## Einordnung und Reproduktion

Der Versuch zeigt eine gezielte Auswahl ohne Belohnung in einem
vorgegebenen endlichen Hypothesenraum. Die beiden Ausgänge sind als
konkurrierende Schwellenentscheidungen im Python-Modell realisiert.
Der Aufbau dieser Hypothesen, die Bereitstellung vergleichbarer
Ruhephasen und der Übergang zu dauerhafter Plastizität sind offen.
Ein sinnvoller nächster Versuch ist eine zeitlich vertauschte Folge
aus Ruhe und Impuls, die langsame Hintergrundänderungen kontrolliert.

In `NERVA_Math` kompiliert `lake build +Research.LocalDynamics` die
Module. Aufruf aus `NERVA_Modell/research` mit einem freien Ausgabepfad.

```bash
python3 -B -m unittest -v intrinsic.test_active_information
python3 -B -m intrinsic.active_information /tmp/nerva-e31.json
```
