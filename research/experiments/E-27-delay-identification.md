# E-27 · Den Zeitpunkt der sensorischen Rückmeldung lernen

[Lean zur Eindeutigkeit](../lean/Research/LocalDynamics/DelayIdentification.lean) ·
[Lean zu periodischen Signalen](../lean/Research/LocalDynamics/DelayAmbiguity.lean) ·
[E-26](E-26-delayed-sensor.md) ·
[Versuchscode](../../../NERVA_Modell/research/intrinsic/delay_identification.py) ·
[Tests](../../../NERVA_Modell/research/intrinsic/test_delay_identification.py)

## Frage und Herleitung

Welcher frühere Eingang erklärt das aktuelle Sensorsignal? Pro Takt
kommt ein neues Zweibitmuster an. Die äußere Laufzeit d ist für
jede Ausgabe separat verborgen. Der eigene Impuls wirkt weiterhin
nach einem Takt auf den Sensor zurück.

```text
zᵢ(t) = xᵣ₍ᵢ₎(t − dᵢ) + λᵢ aᵢ(t − 1) + eᵢ(t)
```

Die Umgebung leitet die beiden Hinweise gerade oder gekreuzt weiter.
Die E-26-Korrektur verarbeitet jede Messung einmal mit dem tatsächlich
zurückwirkenden Impuls. Für alle Laufzeiten stehen damit dieselben
gültigen Referenzen y(t) zur Verfügung. Die Klassifikation, die
Kalibrierpaare und die Fehlerschranke 1/16 bleiben wie in E-26.

Für den Abstand k ist Xₖ(t) der lokale Eingang vor k Takten. Er
enthält die drei Ankunftsbits und das erregende Potenzial vor
der Hemmung. Eine deterministische Vorhersage aus diesem Zustand
allein ist auf der beobachteten Serie genau dann möglich, wenn

```text
Xₖ(t) = Xₖ(s)  ⇒  y(t) = y(s).
```

Der Empfänger prüft k aus {1, 2, 3}. Genau ein Kandidat muss
widerspruchsfrei sein. Für jeden anderen muss jede der drei Serien
mindestens ein Paar gleicher Eingänge mit gegensätzlicher Referenz
enthalten. Anschließend muss der verbleibende Kandidat die positive
Trennmarge nach E-26 erreichen. Erst dann übernimmt der Empfänger
Laufzeit, Hemmstärken und Schwelle gemeinsam. Bei unklarer Evidenz
bleibt der alte Zustand erhalten. Ohne frühere Festlegung bleibt
die Laufzeit offen.

## Aufbau und vorab festgelegte Kriterien

Eine zyklische Folge über die vier Hinweismuster enthält jedes
Dreierfenster genau einmal. Wir präsentieren vier zusätzliche
Vorlauftakte pro Block, auch für die spätere Gegenprobe mit vier
Takten. Kein Vergleich überschreitet eine Blockgrenze. Wie in E-26
verwenden wir pro Serie einen Block ohne und einen mit Hintergrund.
Der hohe Pegel beträgt in den drei Serien 5/4 und 5/4 ± 1/16.
Damit stehen je Ausgabe 3 × 2 × 64 = 384 Messungen zur Verfügung.
Bei einer falschen Laufzeit gehören für jedes feste Eingangsmuster
und jeden Hintergrund acht Messungen zur Klasse 0 und acht zur
Klasse 1. Keine deterministische Zuordnung kann in diesem Fall
mehr als die Hälfte treffen.

1. Wir beginnen mit Laufzeiten (2, 3), wechseln zu (3, 1) und
   kehren zu (2, 3) zurück. Die Ausgaben sollen die richtigen Zeiten
   bei gerader und gekreuzter Führung jeweils selbst ermitteln.
   Eine einzelne geänderte Serie oder ausbleibende Messungen dürfen
   eine vorhandene Zuordnung nicht ersetzen.
2. Der Test läuft mit einer umgekehrten Reizfolge und eingefrorenem
   Zustand. Jede frühe Vorhersage wird für den gelernten Fälligkeitstakt
   vorgemerkt. Der Vergleich nutzt die Sensoren bei erzwungener Ruhe.
   Hintergrund null oder 5/4 ± 1/8 und unabhängige Störungen beider
   Hinweisstärken um ±1/16 ergeben 12 × 64 = 768 gewertete Takte.
   Beide Bits sollen immer stimmen, der kleinste Abstand soll
   mindestens 1/4 betragen. Als Kontrolle erhalten beide Ausgaben
   dieselben gelernten Hemmungen und Schwellen mit fester Laufzeit 1.
   Bei (2, 3) erwarten wir 192/768 gemeinsame Treffer.
3. Für alle 16 geordneten Paare von Hinweismustern wechseln die
   beiden Muster im Zweiertakt. Damit müssen bei verborgener Laufzeit
   1 oder 3 die Messspuren gleich sein und beide Abstände offenbleiben.
   Die reichhaltigere Folge soll die Mehrdeutigkeit auflösen.
4. Die Grenze des Suchbereichs prüfen wir mit tatsächlicher Laufzeit
   4. In Blöcken mit Periode 3 stimmt das Signal nach vier Takten
   immer mit dem nach einem Takt überein. Wir erwarten eine falsche
   eindeutige Wahl von 1 im Bereich {1, 2, 3}, bei Einbeziehung von
   4 dagegen Mehrdeutigkeit. Eine Folge mit allen Viererfenstern
   soll im kleinen Bereich alle Kandidaten ausschließen und im
   erweiterten Bereich 4 identifizieren.
5. Bei abgeschaltetem Außenreiz und intaktem Eigenimpuls erwarten
   wir bei roher Messung eine scheinbare Laufzeit von 1. Die
   Korrektur soll die fehlende positive Klasse erkennen und das
   Lernen aussetzen. Die korrigierten Messungen mit intaktem
   Außenreiz sollen denen ohne Rückwirkung entsprechen.

## Messwerte

Für gerade und gekreuzte Weiterleitung ergaben sich jeweils die
folgenden Trefferzahlen. Ein Treffer verlangt beide richtigen
Sensorwerte zum richtigen Takt.

| Phase | Tatsächliche und gelernte Laufzeiten | Treffer mit gelernten Zeiten | Treffer bei festem Abstand 1 |
|---|---|---:|---:|
| Erster Erwerb | 2 und 3 | 768/768 | 192/768 |
| Wechsel | 3 und 1 | 768/768 | 384/768 |
| Rückkehr | 2 und 3 | 768/768 | 192/768 |

Der kleinste vorzeichenrichtige Abstand zur Schwelle betrug 1/4.
Innerhalb jeder Streckenführung blieben die erlernten Hemmstärken
und Schwellen über alle drei Phasen gleich. Allein der Zeitpunkt
der Vorhersage änderte sich. In der Kontrolle mit einem Takt traf
jede zeitlich falsch zugeordnete Ausgabe 384/768 Einzelwerte. Die
Prüfung variiert Reihenfolge und Amplituden. Die Dreierfenster der
Hinweise waren bereits vollständig im Training vertreten.

Der passende Abstand hatte in jeder Serie null Eingangsmuster mit
widersprüchlichen Klassen. Bei jedem anderen Abstand betraf dies
alle acht Muster. Ein einzelner Wechsel unter drei Serien oder
vollständig fehlende Messungen ließen den alten Zustand erhalten.
Alle korrigierten Klassen der Hauptmessung stimmten mit der
Wiederholung bei unterbrochener Rückwirkung überein.

### Mehrdeutigkeit und Grenzen der Beobachtung

| Aufnahme | Geprüfte Abstände | Widerspruchsfrei | Entscheidung |
|---|---|---|---|
| Periode 2, tatsächlicher Abstand 1 oder 3 | 1 bis 3 | 1 und 3 | offen |
| Periode 3, tatsächlicher Abstand 4 | 1 bis 3 | 1 | **falsche Zuordnung** |
| Dieselbe Aufnahme | 1 bis 4 | 1 und 4 | offen |
| Alle Viererfenster, tatsächlicher Abstand 4 | 1 bis 3 | keiner | keine Übernahme |
| Dieselbe Aufnahme | 1 bis 4 | 4 | 4 |
| Nur Eigenrückwirkung, rohe Messung | 1 bis 3 | 1 | scheinbar äußerer Zusammenhang |
| Nur Eigenrückwirkung, korrigiert | 1 bis 3 | nur Klasse 0 beobachtet | keine Übernahme |

In der Zweierperiode stimmten die vollständigen Messspuren für
1 und 3 überein. Aus dem leeren Zustand blieb der Abstand offen.
Ein bereits gespeicherter Wert 2 blieb im Speicher, obwohl ihn
die neuen Messungen ausschlossen. Die Entscheidung für diese
Serie lautete „mehrdeutig“. Der Erhalt des alten Zustands
bestätigt seine aktuelle Gültigkeit nicht. Nach einer neuen
Aufnahme mit allen Dreierfenstern lernte die Ausgabe 3.

Bei der Dreierperiode enthielten die Blöcke alle 64 geordneten
Dreiermuster, jeweils als periodische Wiederholung. Eine vollständige
Abdeckung des untersuchten Zeitraums schützt also nicht vor
Verwechslungen mit späteren Signalen außerhalb dieses Zeitraums.
Den Bereich bis vier Takte haben wir für die Gegenprobe vorgegeben.

## Formale Reichweite

- `DelayIdentification.has_decoder_iff_no_conflict` charakterisiert
  das Vorliegen einer deterministischen Zuordnung auf den ausgewerteten
  Messungen. `unique_decodable_delay` begründet die Eindeutigkeit im
  geprüften Kandidatenraum. `conflicting_pairs_at_most_half_hits`
  liefert die Treffergrenze für vollständig gegensätzliche Paare.
- `margin_implies_decoder` verbindet die positive Trennmarge mit der
  deterministischen Zuordnung. Die Umkehrung gilt für den verwendeten
  Schwellenprädiktor im Allgemeinen nicht. Im ergänzenden XOR-Test
  war ein einziger Abstand widerspruchsfrei. Die Trennprüfung
  verhinderte dennoch die Übernahme.
- `DelayAmbiguity.periodic_two_traces_eq` und `no_decoding_both_delays`
  beweisen die Ununterscheidbarkeit von 1 und 3 bei Zweierperiode
  und gleicher Eigenwirkung und Fehlerfolge.

Die Versuche verwenden lokale, gedächtnisfreie Eingangsmerkmale,
festgehaltene Messserien und bekannte zeitliche Zuordnung des eigenen
Rückwegs. Die Auswahl verlangt exakte Wiederholungen und fehlerfrei
klassifizierte Referenzen. Bei kontinuierlich schwankenden Potenzialen,
unbekannten Rückwegen oder in einem rekurrenten Netz bleiben diese
Voraussetzungen zu prüfen. Vier gespeicherte Takte und die gemeinsame
Auswertung einer Serie sind hier Versuchsmittel. Ihre Minimalität
ist offen.

Aufruf aus `NERVA_Modell/research` mit einem freien Ausgabepfad.

```bash
python3 -B -m unittest -v intrinsic.test_delay_identification
python3 -B -m intrinsic.delay_identification /tmp/nerva-e27.json
```
