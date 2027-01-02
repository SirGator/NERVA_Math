# E-35 · Kann das Gewebe eine offene Frage selbst auslösen?

[E-31](E-31-active-information.md) · [E-32](E-32-active-scaling.md) ·
[E-33](E-33-intrinsic-uncertainty.md) · [E-34](E-34-balanced-context.md) ·
[Lean](../lean/Research/LocalDynamics/EndogenousProbe.lean) ·
[Natives Experiment](../../../NERVA/examples/endogenous_probe.rs)

## Fragestellung und Abgrenzung

Kann ein kleines Gewebe eine unbekannte Zuordnung durch eigene Impulse
ermitteln und bei eindeutiger Vorhersage auf weitere Impulse verzichten?
Der Versuch verwendet zwei Kontexte wie in E-34, zwei mögliche Antworten
und maximal zehn Neuronen. Er soll die Kette vom lokalen Gedächtnis
über die Handlung bis zur Rückmeldung nachweisen. Er trifft keine
Aussage über die spontane Entstehung der Verschaltung.

## Aufbau und Vorhersage vor dem Lauf

Der Ereigniskern von NERVA integriert ein einziges Netzwerk. Nach dessen
Aufbau gibt es nur einen Aufruf von `run_until`. Kein äußerer Reiz, kein
vom Versuchsprogramm gesetzter Motorimpuls und keine Auswertung während
des Laufs sind zulässig. Die Umgebung besteht aus festen, im Voraus
gewählten Rückwegen der beiden Motorausgänge. Die lokale Lernregel kennt
weder deren Zuordnung noch die Zellnummern.

1. Kontextzelle A feuert durch konstanten Eigenstrom. Zelle B wird um
   32 µs versetzt angeregt. A hat τ = 64 µs und einen Strom von 24.800
   Potenzialeinheiten pro Sekunde. Das Ruhepotenzial ist null, die
   Schwelle eins. Der erste ganzzahlige Schwellendurchgang liegt bei
   64 µs. Für die anderen Zellen gilt τ = 1 µs. Damit liegen zwischen
   den Kontexten lange Ruhephasen. Die Taktung ist konstruiert.
2. Vier plastische Kontakte von A und B nach X und Y erzeugen nach
   1 µs die frühe Vorhersage. In Vierteln der Schwelle startet w bei
   1. Eine passende späte Antwort erhöht w auf min(5, w + 2).
   Zwei Bestätigungen reichen für einen frühen Spike. Der Kontakt
   registriert die letzte lokale Ankunft. Ausschließlich ein Spike der
   Zielzelle vier Mikrosekunden später zählt als Bestätigung. Der
   Vorhersagespike selbst hat Abstand null und ändert kein Gewicht.
3. Eine hemmende Zelle H erhält von X und Y je 5 Viertel. Eine erregende
   Zelle F erhält je 2,5 Viertel. H feuert bei mindestens einer Prognose,
   F bei zwei Prognosen. Der zum Kontext gehörende Motor erhält nach
   3 µs insgesamt 5 − 3 H + 3 F Viertel, der andere nur −3 H + 3 F.
   Ohne Prognose oder bei zwei unvereinbaren Prognosen sollte genau der
   eigene Motor die Schwelle 4 erreichen. Bei einer einzigen Vorhersage
   sollten beide Motoren ruhig bleiben. Die Unsicherheit ist hier ein
   beobachtbares Aktivitätsmuster, keine kalibrierte Wahrscheinlichkeit.
4. Eine Motorzelle kann X, Y, beide oder keine der beiden erreichen.
   Die direkte Wirkung trifft nach 2 µs ein. Parallel erzeugt ein
   erregendes Relais ein indirektes Echo an X. Eine hemmende Zelle
   erzeugt eine zeitgleiche Kopie mit entgegengesetztem Vorzeichen.
   Beide Wege haben dieselbe Gesamtlaufzeit wie die direkte Wirkung.
   Eine rein zeitliche Trennung wäre unmöglich. Die Amplitude der
   Kopie ist vorgegeben. Korrektur und Echo sollen sich am Eingang
   von X aufheben, während eine direkte Wirkung bestehen bleibt.

## Vorab festgelegte Prüfungen

- Bei zwölf Besuchen je Kontext prüfen wir alle 16 festen Paarungen
  der Antwortmengen. Je eindeutiger Zuordnung sollen genau die ersten
  beiden Besuche einen Prüfimpuls auslösen, alle weiteren nur die
  richtige frühe Vorhersage. Ausbleibende oder doppelte Antworten
  sollen die Anfrage offenlassen. Wir prüfen auch die vollständigen
  Zeitfolgen und die vier Endgewichte.
- Der Tausch A→X, B→Y gegen A→Y, B→X bei identischen Randhäufigkeiten
  muss beide frühen Vorhersagen tauschen. Bereits vorab bestätigte
  Kontexte sollen keine Prüfung auslösen. Bei genau einer Wissenslücke
  darf nur deren Motor feuern. Wir prüfen beide Seiten.
- Ohne Eigenstrom erwarten wir Ruhe. Ohne Plastizität und ohne wirksame
  Vorhersagehemmung erwarten wir bei eindeutigen Antworten weiterhin
  Prüfungen. Ohne Konflikterregung soll eine doppelte Antwort fälschlich
  Ruhe auslösen. Ohne Echokorrektur darf das Echo bei fehlendem direkten
  Weg eine falsche X-Vorhersage erzeugen.
- Wir prüfen als Grenzen eine zeitlich verschobene Kopie und einen
  irrtümlich bereits bestätigten Kontakt. Bei fehlender unabhängiger
  Rückmeldung kann eine falsche Gewissheit unentdeckt bleiben.

## Verschaltung

Die festen Verbindungen bestimmen, wie Prognosen einen Motorimpuls
zulassen oder hemmen. In der Grafik steht jede zusammengefasste Gruppe
für die angegebenen Zellen. Nur die vier Kanten von A und B nach X
und Y sind plastisch.

```mermaid
flowchart LR
    A["A mit Eigenstrom"] -->|"32 µs"| B["B"]
    A -->|"plastisch"| P["X und Y"]
    B -->|"plastisch"| P
    A -->|"nur M A"| M["Motoren A und B"]
    B -->|"nur M B"| M
    P --> H["H bei einer oder zwei Prognosen"]
    P --> F["F bei zwei Prognosen"]
    H -->|"hemmt beide"| M
    F -->|"erregt beide"| M
    M -->|"unbekannte direkte Wege"| P
    M --> E["Echorelais"]
    M --> I["hemmende Kopie"]
    E -->|"nur X"| P
    I -->|"nur X"| P
```

Die Zielzellen X und Y werden zweimal gelesen. **Früh** zeigen sie die
eigene Prognose, **spät** die tatsächlich ausgelöste Antwort. Der
zeitliche Abstand schützt davor, dass die eigene Frühprognose das
Gewicht weiter erhöht. Die Unterscheidung zwischen direktem Signal und
Echo benötigt zusätzlich die passende hemmende Kopie am späten Eingang.

## Lean und Implementierung

Im Modul `Research.LocalDynamics.EndogenousProbe` liefern
`or_cell_correct`, `and_cell_correct` und `motor_fires_iff` die
Entscheidung aus den Schwellen. Für den eigenen Kontext ergibt sich

| X früh | Y früh | H | F | Motorantrieb in Vierteln | Prüfung |
|---:|---:|---:|---:|---:|---|
| 0 | 0 | 0 | 0 | 5 | ja |
| 1 | 0 | 1 | 0 | 2 | nein |
| 0 | 1 | 1 | 0 | 2 | nein |
| 1 | 1 | 1 | 1 | 5 | ja |

`matched_copy_corrects_sensor` und `uncancelled_echo_alias` zeigen
die Wirkung und die Grenze der Kopie. `update_preserves_allowed`
und `visit_preserves_allowed` sichern den Wertebereich.
`two_visits_resolve` und `resolved_state_is_fixed` zeigen die
Beendigung bei genau einer konstanten Antwort aus neutralem Start.
`empty_or_double_answers_keep_probing` zeigt die dauernde Anfrage
bei leerer oder doppelter Antwort unter denselben Startbedingungen.

Lean beschreibt ein diskretes Modell isolierter Zeitfenster.
Der native Test überprüft, ob die kontinuierlich abklingenden
Membranpotenziale, gleichzeitigen Eingänge und Laufzeiten im
Ereigniskern dieses Verhalten reproduzieren. Die Prognose im
Auswertungsprogramm wird erst nach Ende des gesamten Laufs mit
den beobachteten Spikezeiten verglichen. Sie steuert keine Aktion.

## Ergebnisse

**Alle 16 Kombinationen der festen Rückwege** erfüllten die erwarteten
Zeitfolgen und Endgewichte bei neutralem Start. Die folgenden Werte
zählen Motorimpulse pro zwölf Besuche der jeweiligen Kontextzelle.

| Rückweg A | Rückweg B | Motor A | Motor B | Frühprognose ab dem dritten Besuch |
|---|---|---:|---:|---|
| X | Y | 2 | 2 | X bei A, Y bei B |
| Y | X | 2 | 2 | Y bei A, X bei B |
| X | keine Antwort | 2 | 12 | X bei A, keine bei B |
| beide | Y | 12 | 2 | beide bei A, Y bei B |
| keine Antwort | keine Antwort | 12 | 12 | keine bei beiden |

Im ersten Fall lauten die beiden Gewichtszeilen in Einheiten der
Schwelle (1,25, 0,25) und (0,25, 1,25). Im zweiten Fall tauschen sie
ihre Plätze. In beiden Fällen treten X und Y als direkte Antworten
je zweimal auf. Die vier Prüfungen genügen, um anschließend in allen
20 weiteren Kontextbesuchen die passende Frühvorhersage ohne
Motorimpuls zu erzeugen. Das zeigt die Zuordnung für zwei bereits
getrennte Kontextzellen. Die Gewinnung dieser Zellen aus einer
Zeichenfolge wie in E-34 bleibt offen.

### Elf Gegenproben

- Mit bekanntem A und offenem B entstanden 0 und 2 Impulse. Nach dem
  Tausch der Wissenslücke entstanden 2 und 0. Bei zwei richtigen
  Voreinstellungen blieben beide Motoren ruhig. Bei fälschlich
  voreingestelltem A→Y und richtigem B→Y blieben sie ebenfalls ruhig.
  Die falsche Prognose für A blieb bei allen zwölf Besuchen bestehen.
- Ohne Eigenstrom gab es im gesamten Netz keinen Spike. Mit eingefrorenen
  Gewichten entstanden bei zwei eindeutigen Antworten 24 Motorimpulse.
  Ohne Hemmung waren es trotz vier richtiger Gewichtsänderungen ebenfalls
  24. Ohne Konflikterregung stellten beide Motoren bei doppelten Antworten
  nach je zwei Prüfungen fälschlich die Prüfung ein.
- Ohne Kopie sowie mit einer um 1 µs verspäteten Kopie wurde auch bei
  zwei fehlenden direkten Wegen zweimal X als Zuordnung gelernt.
  Die korrekt getaktete Kopie verhinderte diese vier Gewichtsänderungen.
  Bei gleichzeitig entferntem Echo und entfernter Kopie ergaben sich
  für X und Y dieselben Zuordnungen wie mit beiden intakten Pfaden.

### Zusatzprüfung aller Startgewichte

Nach den Gegenproben haben wir für jede der 16 Umgebungen alle
3⁴ = 81 erlaubten Startzustände der vier Kontakte durchlaufen.
Alle 1.296 Läufe mit zusammen 31.104 Kontextbesuchen stimmten mit der
diskreten Vorhersage für früh aktive Zellen, Motorimpuls, späte Antwort
und Endgewichte überein. Das schließt die vorhergesagten Fehler ein.

In 1.296 der 2.592 einzeln betrachteten Kontext-Lauf-Kombinationen
gab es genau eine richtige Antwort. Davon endeten 864 mit korrekter
Vorhersage, 288 mit einer falschen Einzelvorhersage ohne Nachfrage und
144 mit zwei aktiven Prognosen und fortgesetzter Nachfrage. Die
Verteilung folgt aus den neun lokalen Startpaaren je eindeutiger
Antwort. Sechs Paare führen zur richtigen Wahl, zwei sind schon falsch
festgelegt und eines startet mit einem Konflikt. Das sind ausgezählte
Zustände und keine geschätzten Wahrscheinlichkeiten für reale Netze.

## Was damit gezeigt ist

Das Netz erzeugt bei laufendem Eigentakt den **Prüfimpuls und dessen
Unterdrückung** durch Spikeintegration. Auch die Veränderung der vier
Kontakte findet innerhalb der Simulation statt. Die lokale Regel
`LocalConfirmation` ist eine minimale, begrenzte Bestätigungsregel für
diesen Versuch. Sie ersetzt nicht die bisherige Konsolidierung,
Abschwächung und strukturelle Entwicklung.

Die Motorzuordnung, der Takt, die zwei Prognosekanäle, die Zeitfenster
und die Echokorrektur sind von Hand vorgegeben. Die Verschaltung
selbst ist nicht aus Erfahrung entstanden. Weder allgemeine
Kausalerkennung noch autonome Exploration in einer offenen Umwelt
folgen daraus. Ausbleibende oder widersprüchliche Antworten verursachen
weiterhin eine Prüfung pro Besuch. Der Motor kann eine einmal
festgelegte falsche Zuordnung nicht selbst widerlegen.

**Nächster kleiner Test.** Eine unabhängige sensorische Beobachtung
nach falscher Gewissheit sollte eine erneute Prüfung nur für den
betroffenen Kontext ermöglichen. Dabei muss geprüft werden, ob die
bisherige Zuordnung eine einzelne Störung übersteht und wiederholte
Widersprüche tatsächlich zum Umlernen führen. Vor diesem Test gibt
es keinen Anlass zur Skalierung oder zum Debian-Langzeitlauf.

## Reproduktion

```bash
cargo test --manifest-path NERVA/Cargo.toml --release --example endogenous_probe --locked --offline
cargo run --manifest-path NERVA/Cargo.toml --release --example endogenous_probe --locked --offline
(cd NERVA_Math && lake build +Research.LocalDynamics)
```

Das Programm schreibt JSON mit Masken für keine Antwort (0), X (1),
Y (2) und beide (3). Die Zeitreihen sind nach Kontext und Besuch
geordnet. Alle vier Rust-Tests bestanden. Der lokale Kern und eine
separate Kopie des veröffentlichten NERVA-Stands `69a86ad` mit demselben
neuen Beispiel lieferten bytegleiches JSON. Das prüft die technische
Wiederholbarkeit innerhalb dieses Projekts.
