# Weshalb der Sensory-Lauf nach vier Wachstumsrunden bei 3.807 Kontakten blieb

Im Startlauf `free01/start` mit Startwert 33024 kamen nach 100, 200,
300 und 400 ms jeweils 256 Kontakte hinzu. In den folgenden 96
Entwicklungsterminen bis 10 s kam keiner hinzu. Abbau blieb ebenfalls aus.
**Die Schwelle für die Suche nach neuen Quellen erklärt das Plateau
im beobachteten Zeitraum.** Ein dauerhafter Höchstgrad lässt sich daraus
nicht ableiten.

## Modell und Beweis

Jede der 256 Kernzellen beginnt mit
[Bedarf 2,5](https://github.com/SirGator/NERVA_Modell/blob/131c0b3ec8d81831960e1933cff0ae061947ebaa/Modell/src/model/config.rs#L119).
Die [Entwicklungsroutine](https://github.com/SirGator/NERVA_Modell/blob/131c0b3ec8d81831960e1933cff0ae061947ebaa/Modell/src/model.rs#L1461-L1566)
sucht nur bei Bedarf **größer als 0,5** und wählt höchstens eine Quelle
pro Ziel und Termin. Jede erfolgreiche Neubildung
[verbraucht 0,5](https://github.com/SirGator/NERVA/blob/4f2a8de084ebab9c90eb8ce10b8d6f9ae9946d51/src/development/plan.rs#L258-L271)
des Bedarfs. Die [lokale Homöostase](https://github.com/SirGator/NERVA/blob/4f2a8de084ebab9c90eb8ce10b8d6f9ae9946d51/src/learning/homeostasis.rs#L143-L198)
kann zwischen den Terminen den Bedarf erhöhen oder verringern.

Für eine Zelle seien $D_n$ der Restbedarf nach $n$ Terminen, $B_n$
die Zahl ihrer neu gebildeten Eingänge und $C_n$ die Summe aller
tatsächlich wirksamen Bedarfskorrekturen bis dahin, einschließlich
der Begrenzung auf $[0,3]$. [Lean](CheckSensoryGrowth.lean) beweist
über reellen Zahlen

$$D_n + B_n/2 = 5/2 + C_n.$$

Am nächsten Termin gibt es genau dann einen neuen Eingang, wenn
eine geeignete Quelle bereitsteht und $B_n+1 < 5+2C_{n+1}$ gilt.
Nach vier Zugängen erfordert ein fünfter also $C_{n+1}>0$.
Für die vier ersten Zugänge sind auch negative Korrekturen zulässig.
`plateau_iff` charakterisiert diese gesamte Folge für jeden endlichen
Horizont. Eine erfolglose Quellensuche bleibt als zweite Erklärung
für ausbleibende Zugänge ausdrücklich möglich.

Gilt ab dem fünften Termin $C_{n+1}\le 0$ für jede Zelle, dann ist
die Zahl aller Kontakte zuzüglich der bis dahin entfernten höchstens
$2783+256\min(n,4)$. Für genau 3.807 verbleibende Kontakte müssen unter
diesen Voraussetzungen alle 256 Zellen je vier Zugänge bekommen haben
und sämtliche Kontakte erhalten geblieben sein. `hit_iff` beweist auch
die Rückrichtung. Die vier anfangs konfigurierten **ausgehenden**
Kontakte einer Zelle sind eine andere Größe als diese neu gebildeten
**eingehenden** Kontakte.

### Wann kann die Suche wieder beginnen?

Im [idealen Wartungsmodell](../../src/NERVA/Learning/Homeostasis.lean)
mit den [Sensory-Parametern](https://github.com/SirGator/NERVA_Modell/blob/131c0b3ec8d81831960e1933cff0ae061947ebaa/Modell/src/model.rs#L147-L160)
ist die Korrektur vor Begrenzung $0{,}002(50-r)\Delta t$.
Bei Eingangsrate $r\ge 0$ beträgt der Zufluss höchstens
$\Delta t/10$. Für insgesamt $T$ angerechnete Wartungssekunden folgen
$5B_n<25+T$ und ausgehend von Bedarf null **streng mehr als fünf**
weitere Wartungssekunden bis zum nächsten möglichen Zugang.
`time_bound` und `reopen_delay` benötigen die jeweilige Zuflussschranke.
Die Summe lokaler Wartungsintervalle kann von der Dauer zwischen
zwei Bildschirmbeobachtungen abweichen. Die Schranke wird für
gerundete Rust-Werte nicht vorausgesetzt.

`reopens` liefert ein Gegenbeispiel zur pauschalen Vierergrenze.
Mit Bedarf 0,5 lässt eine Eingangsrate von 50 die Suche geschlossen.
Bei Rate 49 und 0,1 s steigt der ideale Wert auf 0,5002, und die
Suche öffnet sich wieder. Ob eine Quelle gefunden wird, bleibt offen.

## Prüfung des Startlaufs

Der [Prüfer](check_sensory_growth.py) liest die
[Bedarfswerte am Fensterende](https://github.com/SirGator/NERVA_Modell/blob/131c0b3ec8d81831960e1933cff0ae061947ebaa/research/examples/observe.rs#L203-L229)
und die Kontaktänderungen. Bei 50 ms pro Fenster liegt ein
Entwicklungstermin an jedem zweiten Fensterende. Für alle 25.600
Ziel-Termin-Paare rechnet er mit den gespeicherten Binärwerten als
exakten Brüchen. Er rekonstruiert den Bedarf unmittelbar vor der
Abbuchung durch Addieren von 0,5 je protokolliertem Zugang. Die
Korrekturen zwischen den Terminen sind damit aus den Randwerten
erschlossen. Einzelne Wartungsereignisse und Kandidatenlisten werden
hier nicht unabhängig gemessen.

| Neuronale Zeit | Kleinster Restbedarf | Größter Restbedarf |
|---|---:|---:|
| 100 ms | 1,969652 | 2,001849 |
| 200 ms | 1,442064 | 1,493890 |
| 300 ms | 0,909127 | 0,984290 |
| 400 ms | 0,371486 | 0,465336 |
| 500 ms | 0,326720 | 0,449313 |

Alle vier frühen Termine hatten je 256 verschiedene Ziele. Ab 500 ms
war das Maximum über alle weiteren Entwicklungstermine 0,449313.
Die Schwelle blieb damit selbst bei vorhandenen Quellen unterschritten.
Ab 3,6 s bis zum Ende wurde in allen 256 Kernzellen bei jeder Messung
Bedarf null beobachtet.

Die 1.024 Zugänge hatten 120 verschiedene Quellen. Laut
[anfänglicher Ringanordnung](https://github.com/SirGator/NERVA_Modell/blob/131c0b3ec8d81831960e1933cff0ae061947ebaa/Modell/src/model/hemispheres.rs#L97-L151)
konnte ein Kontakt ursprünglich nur in dieselbe oder die nächste
Hemisphäre führen. 274 der Zugänge blieben in derselben Hemisphäre,
252 führten zur nächsten und 498 zu den beiden übrigen.
Die Zuordnung verwendet die vier Mitgliederlisten im Kopf der
Messung. Aus der Anzahl der Kontakte folgt keine Wirkung auf Verhalten
oder funktionale Spezialisierung.

## Fünfter Zugang nach späterem Bildbeginn

Im [vorab geplanten Folgeversuch](https://github.com/SirGator/NERVA_Modell/blob/7dd7c3a5ebbd244b130dc92206f3d995eb6648d6/research/observatory/OPEN_GROWTH_PLAN.md)
sahen acht frische Netze je Bedingung dieselben 40 Bilder ohne
Aktionskopie. Während der vorgeschalteten Dunkelzeit entstanden keine
Kontakte. Beim fünften Entwicklungstermin nach Bildbeginn erhielten
nach 0, 1 und 2 s Dunkelzeit **0, 1 und 677 von jeweils 2.048 Zellen**
ihren fünften Eingang seit dem Start. Nach 2 s war die Zahl in allen
acht Paaren höher als bei sofortigem Beginn. Nur bei Startwert 33039
lag die mittlere Bedingung strikt dazwischen. In den sieben übrigen
Paaren ergab sie ebenfalls null.

`fifth_residual` beweist $D_n=C_n>0$ unmittelbar nach der fünften
Abbuchung. Das kleinste gespeicherte Minimum betrug rund
$9{,}954\cdot10^{-6}$. Der Prüfer gleicht die 24 Zusammenfassungen ab.
Die einzelnen Wartungsfolgen sind darin nicht enthalten.

Bei einem durchgehenden Eingangsdefizit von mindestens $g\ge0$ und
ohne Neubildungen liefert `deficit_floor` für $k$ ideale Wartungen
$d_k\ge\min(3,d_0+g\sum_{j<k}\Delta t_j/500)$.
Bei Eingangsrate null und zwei angerechneten Sekunden steigt der
Bedarf von 2,5 auf 2,7. Die Messung isoliert diesen Einfluss nicht.
Auch Netzalter und Poisson-Ziehungen können sich unterscheiden.

## Reproduktion

Im eingerichteten Lean-Projekt genügt für den formalen Teil

```bash
lake build NERVA.Learning.Homeostasis
lake env lean -DwarningAsError=true research/validation/CheckSensoryGrowth.lean
```

Die Prüfung des Startlaufs braucht lokal das ursprüngliche Verzeichnis
mit `meta.json`, `header.json.gz`, `journal.jsonl` und `windows/*.json.gz`.
Das Skript vergleicht die Prüfsummen von Journal und benutzten
Strukturdaten. Der Folgeversuch wird separat über die Ergebnisdatei
`onset.json` geprüft. Bilder und Gastdateien werden nicht gelesen.

```bash
python3 -B -S research/validation/check_sensory_growth.py /pfad/zu/free01/start
python3 -B -S research/validation/check_sensory_growth.py --onset /pfad/zu/free01/onset.json
```

Lean prüft die mathematischen Folgerungen. Der Python-Lauf prüft die
angegebenen Messbedingungen. Ein Beweis der Übereinstimmung der
Rust-Simulation mit der reellen Arithmetik bleibt offen.
