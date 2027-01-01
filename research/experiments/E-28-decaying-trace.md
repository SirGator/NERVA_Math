# E-28 · Laufzeiten aus einer abklingenden Spur

[Lean zur Rundung](../lean/Research/LocalDynamics/DecayingTrace.lean) ·
[Kreuzmoment](../lean/Research/LocalDynamics/TraceMoment.lean) ·
[Auslesen der Spur](../lean/Research/LocalDynamics/TraceReadback.lean) ·
[E-27](E-27-delay-identification.md) ·
[Versuchscode](../../../NERVA_Modell/research/intrinsic/decaying_trace.py) ·
[Tests](../../../NERVA_Modell/research/intrinsic/test_decaying_trace.py)

## Frage und Herleitung

Kann eine Ausgabe die äußere Laufzeit im laufenden Betrieb lernen,
ohne die Beobachtungen einer ganzen Serie aufzubewahren? Wir isolieren
die Zeitfrage. Die räumliche Zuordnung, die Hemmstärken und die Schwelle
werden vorab in [E-26](E-26-delayed-sensor.md) gelernt und anschließend
festgehalten. Der zeitliche Lerner beginnt ohne bekannte äußere Laufzeit.

Der eigene Impuls wird als x = +1, Ruhe als x = −1 dargestellt.
Vor der Verarbeitung des aktuellen Impulses beschreibt h die bisherigen
Impulse. Wir speichern q = 127 h in einem symmetrischen 8-Bit-Bereich.

```text
q(t+1) = runde((3 · 127 · x(t) + q(t)) / 4)
h(t) = 3/4 x(t−1) + 3/16 x(t−2) + 3/64 x(t−3) + Rest
|Rest| ≤ 1/64 + (1 + 1/4 + 1/16)/254 = 169/8128 = R.
```

Halbe Einheiten runden wir vom Nullpunkt weg. Der Faktor 1/4
ist eine Zweierpotenz, bei der der älteste der drei Koeffizienten
noch größer als 2R ist. Damit bleiben auch bei voller Rundungsabweichung
die folgenden vier Bereiche getrennt.

Pro gültiger Messung bilden wir die korrigierte Klasse y aus E-26,
ebenfalls in {−1,+1}. Die Eigenrückwirkung vom Vortakt lässt sich
mit dem Vorzeichen der Spur korrigieren. Wir summieren y(t) q(t)
und teilen am Ende durch 127 mal die Zahl der Messungen.
Das ergibt das Kreuzmoment C. Wenn y genau einen der letzten
drei Impulse wiederholt und alle drei zeitlichen Positionen
paarweise unkorreliert und balanciert sind, gilt

| Beziehung | Bereich für C |
|---|---|
| Kreuzmomente an allen drei Positionen null | 0 ± R |
| Drei Takte | 3/64 ± R |
| Zwei Takte | 3/16 ± R |
| Ein Takt | 3/4 ± R |

Die Kontrolle mit dem Kreuzmoment allein nimmt die zum Bereich
gehörige Laufzeit. Für die zusätzliche Prüfung lesen wir aus h
dreimal das Vorzeichen aus und ersetzen den temporären Wert
jeweils durch `4h − 3 sign(h)`. So ergeben sich die drei jüngsten
Impulse. Drei Bits markieren die noch möglichen Laufzeiten. Jeder
Widerspruch zu y löscht das betreffende Bit bis zum Serienende.
Wir übernehmen den Vorschlag nur, wenn genau sein Bit übrig ist.
Alle drei aufeinanderfolgenden vollständigen Serien müssen
übereinstimmen und jeweils beide Klassen enthalten.

## Vorab festgelegte Prüfungen

1. Wir verwenden die E-27-Blöcke mit allen Dreierfenstern, den drei
   Hintergrundpegeln und 128 Messungen je Serie. Die Spur läuft
   über die Blockgrenzen weiter. Vier Vorlauftakte je Block liefern
   die aktuelle Vorgeschichte. Bei gerader und gekreuzter Führung
   sollen die Abstände (2, 3), (3, 1) und erneut (2, 3) mit der
   E-27-Auswertung übereinstimmen. Jede Phase soll auf der umgekehrt
   abgespielten, gestörten Folge 768/768 Zweibitmuster erreichen.
2. Wir prüfen die Rundung für jeden Startwert von −127 bis 127
   und alle acht Dreierfolgen. Die drei ausgelesenen Impulse
   müssen jeweils exakt stimmen. Bei einer Messlücke läuft die
   Spur weiter, die unvollständige Serie darf nichts bestätigen.
3. Als Gegenprobe wechseln wir innerhalb jeder Serie nach einem
   vollständigen Zyklus mit Abstand 1 zu vier Zyklen mit Abstand 3.
   Das gewichtete Zentrum ist `(3/4 + 4 · 3/64) / 5 = 3/16`.
   Das Kreuzmoment allein soll den nie aufgetretenen Abstand 2
   vorschlagen. Die Einzelvergleiche sollen das verhindern.
4. Bei einer Zweierperiode mit Abstand 3 sollen 1 und 3 gleich
   gut passen. Bei allen Viererfenstern und tatsächlichem Abstand 4
   soll C im Nullbereich liegen. Dieselbe Nullprobe gilt bei einer
   unabhängigen zweiten Hinweisquelle. Für die Dreierperiode aus
   E-27 erwarten wir weiterhin eine Verwechslung von 4 mit 1.

## Zusatzprobe zur Minimalität nach dem ersten Lauf

Für drei binäre Impulse gibt es acht mögliche Vorgeschichten.
Als direkte Kontrolle speichern wir die jüngsten drei Impulse
in drei Bits und vergleichen sie mit jeder Referenz. Wir verwenden
dieselben Vollständigkeits- und Bestätigungsbedingungen und lassen
die Prüfung des Kreuzmoments weg. Auf den balancierten Folgen erwarten
wir dieselben Entscheidungen. Dann ergänzen wir jede Serie bei fester
Laufzeit 2 um 64 Takte mit ruhenden Hinweisen. Das Kreuzmoment sollte
seinen Bereich verlassen, obwohl der direkte Vergleich weiterhin
genau die Laufzeit 2 stützt.

## Messwerte

Bei gerader und gekreuzter Führung fanden beide Verfahren jeweils
dieselben Laufzeiten wie E-27. Die Spalten zählen gemeinsame Treffer
beider Ausgaben pro Führung. Die neue Laufzeit wurde stets am Ende
der dritten Serie übernommen.

| Phase | Takte je Ausgabe | Spur mit Einzelprüfung | Drei-Bit-Register |
|---|---|---:|---:|
| Erwerb | 2 und 3 | 768/768 | 768/768 |
| Wechsel | 3 und 1 | 768/768 | 768/768 |
| Rückkehr | 2 und 3 | 768/768 | 768/768 |

Der kleinste vorzeichenrichtige Testabstand betrug jeweils 1/4.
Die drei ausgelesenen Impulse stimmten in allen 255 × 8 = 2.040
Fällen mit der eingespeisten Folge überein. Eine fehlende Messung
unterbrach die Bestätigung, während die Spur weiterlief. Eine
absichtlich falsche Referenz schloss in der geprüften Serie alle
drei Abstände aus. Der zuvor bestätigte Abstand blieb erhalten.

### Gegenproben

C ist auf fünf Nachkommastellen gerundet und stammt jeweils aus
der dritten Serie. „Offen“ bezeichnet eine ausbleibende Übernahme
bei leerem Ausgangsspeicher.

| Reizfolge | C | Vorschlag allein aus C | Spur mit Einzelprüfung | Drei-Bit-Register |
|---|---:|---|---|---|
| Wechsel zwischen 1 und 3 im Verhältnis 1 zu 4 | 0,18898 | 2 | offen | offen |
| Periode 2, Abstand 3 | 0,79872 | keiner | offen | offen |
| Periode 3, Abstand 4 | 0,76312 | 1 | **falsch 1** | **falsch 1** |
| Alle Viererfenster, Abstand 4 | 0,01184 | Nullbereich | offen | offen |
| Andere, unabhängig variierte Quelle | 0,00049 | Nullbereich | offen | offen |
| Abstand 2 mit zusätzlicher Ruhe | 0,59387 | keiner | offen | 2 |

Die Mischung schlug in allen drei Serien eine nie aufgetretene
Laufzeit vor. Erst der Vergleich einzelner Messungen entlarvte
den Fehler. In der Ruheprobe erhöhen zeitgleiche negative Werte
das Kreuzmoment, während die Impulszuordnung unverändert bleibt.
Der Nullbereich kann auch bei einem echten, späteren Zusammenhang
auftreten. Beide Verfahren bleiben auf drei Takte beschränkt.

## Speicher und Reichweite

Für den Hauptlauf mit maximal 128 Messungen je Serie lässt sich der
veränderliche Zustand der beiden Zeitregeln pro Ausgabe so codieren.

| Zustandsgröße | Spur | Register |
|---|---:|---:|
| Impulsvorgeschichte | 8 Bit | 3 Bit |
| Summe der Produkte, Betrag höchstens 16.256 | 16 Bit | entfällt |
| Zahl gültiger Messungen und Anlaufzähler | 8 + 2 Bit | 8 + 2 Bit |
| Beobachtete Klassen und mögliche Abstände | 2 + 3 Bit | 2 + 3 Bit |
| Vorschlag, Bestätigungszähler und gespeicherter Abstand | 2 + 2 + 2 Bit | 2 + 2 + 2 Bit |
| Insgesamt | 45 Bit | 24 Bit |

Das sind hinreichende Feldbreiten für die beschriebenen Werte.
Python verwendet größere Objekte. Für die längeren Gegenproben
müssen Zähler und Summe entsprechend ausgelegt werden. Kalibrierung,
räumlicher Prädiktor, Testwarteschlange und Ergebnisprotokoll sind
in der Rechnung ausgeklammert. Nur die Auswertung der Zeitregel
läuft ohne Aufbewahrung der Messserien. Der E-27-Vergleich wird
getrennt nachgerechnet.

### Formale Aussagen

- `DecayingTrace.update_bounds`, `update_neg` und
  `rounded_three_step_error` beweisen Wertebereich,
  Vorzeichensymmetrie und die Fehlerschranke für die Ganzzahlregel.
- `TraceMoment.cross_moment_error_bound`, `one_hot_cross_moment_mem`
  und `unique_enclosure` zeigen unter den angegebenen Bedingungen,
  in welchem Bereich das Kreuzmoment liegt und dass sich diese
  Bereiche nicht überschneiden.
- `TraceReadback.readback_three` begründet das Auslesen der
  drei Impulse. `mixed_lag_in_middle_band` zeigt, warum sich ein
  Wechsel der Laufzeit als fester mittlerer Abstand ausgeben kann.
- `TraceMoment.exact_reconstruction_requires_eight_states` und
  `three_bit_capacity_attained` begründen die Untergrenze von drei
  Bits für die **exakte Rekonstruktion aller Dreierfolgen**.
  `three_bit_register_update` und `conjunction_survives_iff`
  beschreiben das Schieben und den Ausschluss durch Widersprüche.
  Die Untergrenze betrifft weder beliebige statistische Schätzer
  noch den Gesamtzustand der Lernregel.

Für den untersuchten binären Fall ist die direkte Prüfung mit drei
Bits die einfachere Wahl. Ihre strenge Forderung nach vollständiger
Übereinstimmung kann das Lernen bei wiederkehrenden Fehlern blockieren.
Wie oft das bei realen Sensoren passiert, bleibt offen.

Aufruf aus `NERVA_Modell/research` mit einem freien Ausgabepfad.

```bash
python3 -B -m unittest -v intrinsic.test_decaying_trace
python3 -B -m intrinsic.decaying_trace /tmp/nerva-e28.json
```
