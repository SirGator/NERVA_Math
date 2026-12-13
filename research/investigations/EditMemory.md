# Wann reicht ein Widerspruch zum Umlernen?

Die [Lean-Aussagen](../lean/Research/Model/EditMemory.lean)
behandeln jeweils eine gespeicherte Zuordnung. Sie trennen eine
deterministische Zählregel und die Bewertung unzuverlässiger
Beobachtungen bei zwei möglichen Antworten. Die sprachliche Auswahl
der Zuordnung ist eine eigene Aufgabe.

## Zwei Formen der Lernregulation

Eine Bestätigung erhöht bei der Zählregel die Schutzstärke bis zu
einer festen Grenze. Bei Stärke s braucht ein neuer, durchgehend
gleicher Kandidat genau s Beobachtungen. Die Schaltung empfängt
zuerst 64 − s + r bei bisher r < s Gegenmeldungen, dann einen
weiteren Impuls. Die Schwelle 64 wird genau dann erreicht, wenn
r + 1 ≥ s. Das sind die Aussagen `threshold` und `run_length`.
Bei einer ausdrücklichen Korrektur legt das Programm sofort eine
neue Zuordnung an. Eine Beobachtung allein kann eine neue Lage
und einen vorübergehenden Fehler gleich aussehen lassen.

Das zweite Verfahren schätzt die beiden möglichen Ursachen
gemeinsam. Es ist von der [Unterscheidung zwischen Störung und
Veränderlichkeit](https://pubmed.ncbi.nlm.nih.gov/34782597/) und
der [Akkumulation von Evidenz bei Wechseln](https://pmc.ncbi.nlm.nih.gov/articles/PMC4584511/)
angeregt. Zwanzig Hypothesen mit unterschiedlichen Raten arbeiten
auf derselben Folge. Für eine Hypothese seien a und b die Massen,
p die Wechselrate und q die Fehlerrate. Vor einer neuen Beobachtung
liegen die Massen bei

    A = (1 − p) a + p b
    B = (1 − p) b + p a.

Die Differenz wird mit 1 − 2p multipliziert, die Gesamtmasse bleibt
erhalten. Eine Meldung für B führt zu q A und (1 − q) B. Der zweite
Wert ist mindestens so groß wie der erste genau dann, wenn
B ≥ q (a + b). Insbesondere genügen q ≤ p ≤ 1/2 und nichtnegative
Massen für diese Richtung. Bei sehr kleinen Wechselraten kann
ein einzelner Widerspruch dagegen zu schwach sein. Eine gemeinsame
Normierung aller Paare erlaubt einer Hypothese, gegenüber den
anderen an Einfluss zu gewinnen.

## Grenzen der Interpretation

* `copy_bound` und `strict_gain` vergleichen die erwartete richtige
  Masse bei Wahl des jeweils wahrscheinlicheren Zustands mit dem
  Kopieren der Meldung. Die Erwartung setzt richtige Vorhersagemassen
  voraus. Eine bessere Trefferquote für jede einzelne Folge oder
  eine geschätzte Filterbank folgt daraus nicht.
* Eine Wechselrate von 3/8 ohne Störung erzeugt dieselbe Rate
  unterschiedlicher Folgemeldungen wie eine feste Lage bei 1/4
  unabhängiger symmetrischer Fehlerwahrscheinlichkeit.
  `two_lags` prüft die algebraische Rückrechnung der Wechselrate aus
  zwei exakten, vorausgesetzten Korrelationsgleichungen. Die
  Schätzung solcher Momente aus wenigen Beispielen ist offen.
* Der letzte Schritt rundet pro Paar die Differenz der Massen auf
  das nächste Vielfache von 2⁻²⁰. Unter der Annahme eines Fehlers
  von höchstens 2⁻²¹ pro Beitrag beträgt der Verlust durch die
  Entscheidung nach dem gerundeten Vorzeichen höchstens 10/1048576.
  Die Aussage gilt für die zwanzig festliegenden Beiträge, auch bei
  Gleichstand. Sie umfasst weder vorherige Gleitkommarechnungen
  noch die Wahl der zwanzig Parameterpaare oder der Frageadresse.

## Wenn sich die Verlässlichkeit ändert

Ein einmal sehr kleines Gewicht kann die Erholung einer Hypothese
behindern. Die [hierarchische Betrachtung von Wechselraten](https://pmc.ncbi.nlm.nih.gov/articles/PMC2966286/)
motiviert die Trennung von Antwort und Zuverlässigkeit. Der
[Gewichtsübertrag zwischen Experten](https://mlanthology.org/mlj/1998/herbster1998mlj-tracking/)
liefert einen zweiten Bezugspunkt. Für jede Antwort wird hier ein
Anteil h der zugehörigen Masse gleichmäßig unter den zwanzig
Hypothesen verteilt. Die verbleibende Masse behält ihre Zuordnung.

* `marginal` und `contraction` zeigen, dass die Masse der Antwort
  dabei erhalten bleibt und sich jede Differenz ihrer Komponenten
  um den Faktor 1 − h verändert. Das gilt vor dem nächsten
  Zustandswechsel und vor dem Einbezug neuer Beobachtungen.
* Bei h = 1/64 garantiert `recover_prior` jeder Hypothese über beide
  Antworten mindestens 1/1280 der Gesamtmasse. Für die verwendeten
  Wahrscheinlichkeiten und einen Normierungsfaktor im Intervall
  (0, 1] folgt nach der Meldung eine Untergrenze von 1/163840
  aus `recover_posterior`. Die Aussage gilt auch für eine vorher
  verdrängte Hypothese. Eine positive Masse muss nicht ausreichen,
  um die Antwort zu ändern.
* Die weiterführende Variante mischt drei Banken mit h gleich 0,
  1/64 und 1/16. Für jedes bisherige Gewicht wird die Masse mit der
  Vorhersagewahrscheinlichkeit der gerade beobachteten Meldung
  multipliziert. Das Verhältnis der neuen zur alten **Gesamtmasse**
  ergibt die gemeinsame Vorhersagewahrscheinlichkeit der Meldung.
  `telescope` beweist, wie sich die Verhältnisse über die Folge
  kürzen. `sequence_bound` zeigt bei gleichen Startgewichten, dass
  die gemeinsame Wahrscheinlichkeit der gesamten Folge mindestens
  ein Drittel der besten der drei einzelnen Wahrscheinlichkeiten
  beträgt. Durch Logarithmieren ergibt sich ein zusätzlicher Verlust
  von höchstens ln(3) über die ganze Folge. Lean prüft hier die
  rationale Ungleichung vor dem Logarithmieren.

Die drei Vorhersagen müssen für jedes beobachtete Symbol positiv
sein. Zur Bewertung der Vorhersagen dienen die eingehenden Meldungen.
Bei einer unzuverlässigen Quelle kann eine gute Vorhersage der
Meldungen mit Fehlern über die wahre Antwort einhergehen. Lean
prüft weder die Gleitkommaimplementierung noch die Textzuordnung.

## Eine Freigabe mit gekoppelten Eingängen lernen

Die Anschlussuntersuchung vergleicht die bisherige lokale
Gewichtskorrektur mit einer rekursiven Regression, angelehnt
an die Verwendung der kleinsten Quadrate in
[FORCE](https://www.nature.com/articles/s41467-017-01827-3).
Die Frage nach der Adressfreigabe ist getrennt von der
zeitlichen Bewertung des Antworttextes.

Für bisherige Normalgleichung A w = b, A P = I und Eingang x
mit Ziel y sei u = P x und d = 1 + xᵀu positiv.
`online_normal` beweist komponentenweise die algebraische
Identität für w + u (y − xᵀw) / d nach der Erweiterung von
A um x xᵀ und b um x y. `online_inverse` beweist die entsprechende
Identität für P − u (xᵀP) / d. Die Implementierung nutzt die
Symmetrie von P. Die Aussagen setzen die genannten bisherigen
Gleichungen voraus. Sie verifizieren keine Matrixbibliothek.

Bei 34 gerundeten Beiträgen mit je höchstens 1/2 Fehler zeigt
`online_readout`, wann ein Abstand von 17 zur Schwelle genügt.
Im Programm ist dafür der ganzzahlige Eingang durch 256 zu
teilen. Bei einer neu kalibrierten Schwelle kommt ein weiterer,
hier nicht betrachteter Unterschied hinzu.

Die Umsetzung im Nachbarprojekt steht in
`NERVA_Modell/research/examples/edit_read.rs` und
`NERVA_Modell/research/examples/edit_trace.rs`. Dort werden zusätzlich
die Potenziale mit ganzzahligen Summen verglichen.
