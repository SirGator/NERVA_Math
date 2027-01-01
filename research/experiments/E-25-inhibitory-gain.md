# E-25 · Hemmstärken aus lokalen Potenzialen lernen

[Lean zur Stärke](../lean/Research/LocalDynamics/InhibitoryGain.lean) ·
[Lean zu zwei Störquellen](../lean/Research/LocalDynamics/InterferenceGap.lean) ·
[E-24](E-24-learned-inhibition-margin.md) ·
[Versuchscode](../../../NERVA_Modell/research/intrinsic/inhibitory_gain.py) ·
[Tests](../../../NERVA_Modell/research/intrinsic/test_inhibitory_gain.py)

## Fragestellung und Herleitung

Lässt sich die Stärke eines Hemmwegs aus der Wirkung auf die
Trennung zweier Klassen bestimmen? Wie in E-24 liefert der Versuch
jeder Ausgabe einen Sollimpuls `y ∈ {0,1}`. Der Kandidat hat das
Ankunftsbit `x` und trägt aktuell `c = −g_alt x` zum Potenzial `u` bei.
Für jede Probe verwenden wir das Potenzial `v = u − c` ohne diesen
Beitrag. Alle übrigen Kontakte bleiben dabei wirksam.

Für jedes `x` sammeln wir das Minimum `pₓ` von `v` bei Sollimpuls und
das Maximum `nₓ` bei Sollruhe. Fehlt eine der vier Gruppen, setzen wir
die Prüfung aus. Mit einer neuen Stärke `g ≥ 0` beträgt die Lücke
zwischen den beiden Klassen

```text
D(g) = min(p₀, p₁ − g) − max(n₀, n₁ − g).
A = p₁ − p₀,  B = n₁ − n₀
g* = max(0, min(A, B)).
```

Bis zum kleineren der beiden Knickpunkte A und B wächst die Lücke
mit Steigung eins. Zwischen den Knickpunkten bleibt sie gleich und
danach fällt sie mit Steigung minus eins. Daher ist `g*` die kleinste
nichtnegative Stärke mit maximaler Lücke. Es gilt `D(g*) − D(0) = g*`.
Ein neuer Kontakt hilft genau dann, wenn beide Kontraste positiv sind.
Für einen vorhandenen Kontakt zählt der Vergleich mit `D(g_alt)`.
Bei Gleichstand bleibt die bisherige Stärke erhalten. Die optimale
Schwelle aus [E-24](../lean/Research/LocalDynamics/ReadoutMargin.lean)
liegt in der Mitte der neuen Klassenextrema und hat den Abstand D/2.

## Aufbau und vorab festgelegte Kriterien

Das Zweibitmodell erhält wie in E-24 je Ausgabe drei mögliche
Hemmwege. Die erregenden Beiträge sind der eigene Hinweis mit
Stärke 1, der Hintergrund mit Stärke b und der andere Hinweis mit
Stärke q. Jeder Reiz ist binär. Jede Serie enthält alle acht
Kombinationen. Den Vorschlag aus der Nennserie prüfen wir auch
bei `b ± 1/16`. Nur wenn dieselbe Änderung in allen drei Serien
die Lücke strikt verbessert, kommt sie infrage. Nach der größten
Verbesserung in der Nennserie berechnen wir die verbleibenden
Vorschläge neu. Je Durchgang wird jeder Weg höchstens einmal geändert.

1. Aus dem leeren Zustand soll bei `(b,q) = (5/4,1/2)` die E-24-Lösung
   entstehen. Beim eigenen Hinweis gilt `x = y`. Er bleibt wegen der
   fehlenden Gegenfälle ungeprüft.
2. Wir vertauschen die beiden Störstärken und lassen ausgehend vom
   gelernten Zustand erneut kalibrieren. Danach wechseln wir zurück.
   Beide Ausgaben sollen in allen drei Phasen die jeweiligen
   Störstärken exakt ausgleichen. Mit festgehaltenen Stärken und
   Schwellen sollen jeweils alle 48 Prüfmuster gelingen. Sie kombinieren
   vier Hinweismuster mit Hintergrund null oder `b ± 1/8` und unabhängig
   um `±1/16` gestörten Hinweisstärken. Der kleinste vorzeichenrichtige
   Abstand soll mindestens 1/4 betragen, da sich die Störungen auf
   höchstens 1/4 summieren.
3. Die Kontrolle darf pro Ausgabe alle acht Kombinationen der festen
   E-24-Hemmwege ein- und ausschalten und die Schwelle neu bestimmen.
   Im Tauschfall soll selbst ihre größte Trainingslücke höchstens
   −1/4 sein. Für beide Varianten bestimmt nur die Nennserie die Schwelle.
4. In einer Einzelprobe gilt vor der Hemmung `u = y + b z` bei binärem
   Störreiz z und Nennstärke `b = 1`. Wir prüfen einmal den Störreiz z
   selbst und einmal eine anfangs identische Kopie x. Beide sollen bei
   gekoppeltem Training dieselbe Stärke erwerben. Variieren wir x
   und z unabhängig, soll die Kopie Fehler machen. Schon eine
   unabhängig variierte Bestätigungsserie muss den Aufbau der
   Hemmung über die Kopie verhindern und den Weg von z weiterhin
   zulassen. Jede Serie enthält acht Beobachtungen. Bei Kopplung
   wiederholen wir jede Kombination von y und z zweimal.

**Zusatzprobe nach der ersten Messung.** Wir beginnen nun mit der
bereits erworbenen Stärke 1. Bei nur einer unabhängig variierten
Serie soll sie erhalten bleiben. Wenn alle drei Serien x und z
unabhängig variieren, soll die Hemmstärke der Kopie auf null
sinken und die Stärke des echten Störwegs erhalten bleiben.

## Messung

| Phase | Hemmung von Hintergrund und anderem Hinweis | Trainingslücke D | Kleinster Testabstand | Korrekte Zweibitausgaben |
|---|---|---:|---:|---:|
| Ausgangslage, gelernt | 5/4 und 1/2 | 1 | 1/4 | 48/48 |
| Tausch, neu gelernt | 1/2 und 5/4 | 1 | 1/4 | 48/48 |
| Tausch, beste Kombination fester Stärken nach D | 0 und 1/2 | −1/4 | −5/16 | 28/48 |
| Rückkehr, neu gelernt | 5/4 und 1/2 | 1 | 1/4 | 48/48 |

Beide Ausgaben wählten in der ersten Phase zuerst den Hintergrund
und danach den jeweils anderen Hinweis. Beim Tausch sank die
Hintergrundhemmung um 3/4 und die andere Hemmung stieg um 3/4.
Die Schwellen lagen in allen gelernten Phasen bei 1/2. Die Kontrolle
erreichte im Tauschfall ihr größtes D bei abgeschalteter
Hintergrundhemmung und erhielt die Schwelle 9/8. In der Ausgangslage
und nach der Rückkehr erreichte sie ebenfalls 48/48.

Die Grenze der festen Stärken folgt aus der vollständigen Kreuzung.
Bei eigener Hemmung h und Resten `r = b − g_H`, `s = q − g_Q` gilt

```text
D = 1 − h − |r| − |s|.
```

Im Tauschfall beträgt der Restbetrag beim Hintergrund mindestens 1/2
und beim anderen Hinweis mindestens 3/4. Selbst bei h = 0 überlappen die
Klassen. Keine Schwelle kann dann alle Trainingsmuster trennen.
Die 28 Treffer gelten für die gewählte Mittelpunktschwelle im Test.

### Die Störquelle und ihre Kopie

| Kandidat | Stärke nach gekoppeltem Lernen | Korrekt bei unabhängiger Prüfung | Aufbau bei einer unabhängigen Serie | Vorhandene Stärke nach einer / drei unabhängigen Serien |
|---|---:|---:|---|---|
| Störquelle | 1 | 8/8 | ja | 1 / 1 |
| Kopie | 1 | 6/8 | nein | 1 / 0 |

Bei gekoppelten Eingängen finden beide Kandidaten dieselben vier
Werte `(p₀,p₁,n₀,n₁) = (1,1+b,0,b)`. Bei unabhängiger Variation
sieht die Kopie `(1,1,b,b)`. Jede positive Hemmung über die Kopie
verkleinert dann D um genau ihre Stärke. Bereits eine solche Serie
blockiert den Aufbau. Erst der Durchgang mit drei übereinstimmenden
Vergleichen setzt die vorhandene Stärke auf null. Die Eingangsvariable
bleibt als Kandidat verfügbar. Einen physischen Kontakt entfernt
dieser Versuch nicht.

## Formale Reichweite und Grenzen

- `InhibitoryGain.best_gain_maximizes`, `maximizers_iff` und
  `improvement_eq_gain` beschreiben den optimalen Bereich und
  den Gewinn für beliebige reelle Extrema. `coupled_gain` und
  `crossed_proxy` betreffen die beiden beobachteten Extremwertmuster.
- `InterferenceGap.gap_eq`, `threshold_separates_iff` und
  `swap_gap_bound` gelten für die vollständig gekreuzten additiven
  Beiträge des Zweibitmodells. Die Entscheidung bei Gleichheit mit
  der Schwelle ist ein Impuls.
- Für den Vorschlag genügen vier Extremwerte je Kandidat und Serie.
  Die Auswahl zwischen Kandidaten und das erneute Auswerten derselben
  Serie nach einer Änderung erfordern zusätzliche Arbeit am Empfänger.
  Ein einzelner Ausreißer kann ein Extremum verändern. Die drei
  Serien prüfen die Richtung der Änderung an einer festen Stärke.
  Sie liefern keine statistische Sicherheit.
- Die Sollimpulse und der Kandidatenraum bleiben vorgegeben. Die
  Ergebnisse zeigen erneutes Lernen unter kontrollierter Variation.
  Offen bleiben die Herkunft eines unabhängigen Sollsignals und die
  Stabilität bei Rückkopplung in einem laufenden Netz.

Aus `NERVA_Modell/research` mit einem freien Ausgabepfad.

```bash
python3 -B -m unittest -v intrinsic.test_inhibitory_gain
python3 -B -m intrinsic.inhibitory_gain /tmp/nerva-e25.json
```
