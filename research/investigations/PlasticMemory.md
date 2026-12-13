# Wie lange darf eine Synapse einer neuen Erfahrung widerstehen?

Im [Lean-Modell](../lean/Research/Model/PlasticMemory.lean) hängt
die Stärke einer Änderung von den vorherigen Änderungen am selben
Kontakt ab. Der Versuch dazu liegt in
`NERVA_Modell/research/examples/fast_memory/plastic.rs`. Die Regel
benötigt weder eine Bewertung des Verhaltens noch einen Hinweis
darauf, ob sich die Umwelt dauerhaft geändert hat.

## Ein Kontakt mit zeitlich begrenztem Schutz

Seien w das vorhandene Gewicht, p der durch PairStdp schon begrenzte
Vorschlag und d das Vorzeichen von p − w. Der bisherige Zähler h
liegt zwischen −3 und 3. Zuerst wird der Faktor bestimmt. Für
h d ≤ −2 beträgt er ein Viertel, sonst eins. Das Gewicht wird zu
w + Faktor · (p − w). Danach wird h + d auf den zulässigen Bereich
begrenzt. Jede Änderung richtet sich nach dem Vorschlag vor der
Dämpfung. Bei p = w ändert sich nichts.

* `bounded_history`, `quiet` und `preserves_interval` garantieren,
  dass der Zähler begrenzt bleibt, ein unverändertes Angebot den
  Zustand erhält und die Dämpfung das Gewichtsintervall bewahrt.
* `full_after_two` zeigt für jede mögliche Vorgeschichte, dass
  spätestens der dritte gleichgerichtete Vorschlag ungedämpft
  wirkt. `tight_release` liefert eine Vorgeschichte, in der beide
  vorherigen Vorschläge tatsächlich gedämpft werden. Gezählt
  werden nur von null verschiedene Änderungen. Drei Zeitpunkte
  oder drei Umweltereignisse müssen keine drei Änderungen erzeugen.
* `protected_margin` und `first_two_preserve` betrachten einen
  anfänglich positiv gesättigten Zähler. Wenn die ersten beiden
  negativen Vorschläge das Gewicht jeweils um a und b verringern
  würden, beträgt der tatsächliche Verlust (a + b)/4. Dabei ist
  b bereits relativ zum neuen Gewicht definiert. Ein anfänglicher
  Abstand oberhalb dieses Verlusts erhält die Schwelle.
* `sealed_never_reverses` prüft den Grenzfall der dauerhaften
  Sperre. Ein gesperrtes positives Gewicht bleibt bei jeder
  endlichen Folge von Angeboten positiv.

## Warum die Eingänge einen Unterschied machen

Für n aktive Merkmale gibt es n(n − 1)/2 ungeordnete Paare.
Wenn zwei Reize r Merkmale teilen, haben sie genau r(r − 1)/2
gemeinsame Paare. `overlap_fraction` beweist den algebraischen
Vergleich der relativen Überlappung für 0 < r < n. Bei vier
Eingängen und zwei Übereinstimmungen sind zunächst 2 von 4,
nach Ergänzung aller Paare 3 von 10 Kanälen gemeinsam aktiv.
Die absolute Zahl ist gestiegen. Ob die relative Trennung beim
Abruf hilft, hängt zusätzlich von den Gewichten und der Lernfolge ab.

## Grenzen des Schlusses

`incompatible_targets` formuliert eine Informationsgrenze. Zwei bis
zur Abfrage identische Zustände erzeugen unter derselben deterministischen
Regel dieselbe Entscheidung. Ist in einer Umgebung die alte Zuordnung
weiterhin richtig und in der anderen bereits die umgekehrte, kann das
System zu diesem Zeitpunkt nicht in beiden richtig liegen. Der Satz
setzt identische Zustände voraus. Die zufällig zusammengestellten
Gruppen im Versuch enthalten unterschiedliche Reize und teilen
Kontakte. Für diese Gruppen folgt daraus keine feste Trefferquote.

Die Beweise gelten für rationale Rechenschritte und ganzzahlige Zähler.
Sie liefern keine Schranke für die Rundung des nativen Kerns und
keine Garantie für die Leistung eines gekoppelten Netzes.

## Folgetests zur funktionalen Spezialisierung

Die vier folgenden Prüfdateien lassen sich aus `NERVA_Math` mit
`lake env lean -DwarningAsError=true` und dem jeweiligen Dateipfad
ausführen. Sie sind eigenständige Prüfungen außerhalb der Zählung
des Forschungsmoduls.

* [Verteilung der Lernfaktoren](../validation/CheckPlasticRates.lean).
  Vier Einzelmerkmale und sechs Paare tragen bei allen drei
  Verteilungen den Faktor 5/2 pro Ausgang. Teilen zwei Reize
  r Merkmale, verschiebt sich der geteilte Anteil gegenüber der
  Gleichverteilung um r(4 − r)/16 in die jeweilige Richtung.
  Der größte Unterschied beträgt 1/4 bei zwei geteilten Merkmalen.
  Ein Gegenbeispiel zeigt die Grenze bei verschieden starken
  Änderungsvorschlägen der beiden Gruppen.
* [Wechselwirkung beim exklusiven Oder](../validation/CheckPlasticTransfer.lean).
  Bleiben alle Nebenmerkmale fest, kann die Summe zweier isolierter
  Beiträge und einer Konstanten die vier Fälle nicht streng trennen.
  Ein gemeinsamer Beitrag reicht aus. Für einen Mindestabstand m
  ist ein gemischter Differenzbetrag von mindestens 4m in der
  richtigen Richtung nötig. Der Satz betrifft mögliche Antworten
  bei festgehaltenen Nebenmerkmalen. Er behauptet keine bestimmte
  Trefferquote bei zufälligen Nebenmerkmalen.
* [Welches Feld wird sichtbar?](../validation/CheckPlasticFocus.lean)
  Acht gleich große absolute Kontraste pro Feld ergeben Gleichstand.
  Eine punktweise Dominanz mit mindestens einer strikten Stelle
  reicht für einen eindeutigen Vergleich zweier Felder. Ein Vorsprung
  über 16ε bleibt bei höchstens ε ungünstiger Abweichung je Kontakt
  erhalten. Das Vertauschen aller Ausgangsgewichte erhält die
  absoluten Kontraste und damit die Blickwahl. Das erklärt, warum
  die Wahl des richtigen Feldes allein die Antwort nicht verbürgt.
* [Erkundung bei eingeschränkter Sicht](../validation/CheckPlasticExploration.lean).
  Wenn eine Wahl immer das einzige Feld mit positivem Antrieb
  wieder aufruft und diese Beobachtung den Zustand im selben Bereich
  hält, kann die Wahl für beliebig viele Schritte dort verbleiben.
  Für den Besuchsantrieb 8/(1 + n) gewinnt ein ungesehenes Feld mit
  gelernter Stärke null nach einem einzigen Besuch des Konkurrenten,
  falls dessen gelernte Stärke unter vier liegt. Oberhalb von vier
  gewinnt der Konkurrent. Die Erkundung hat also eine präzise Grenze.
