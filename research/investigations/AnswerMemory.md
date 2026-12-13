# Wann braucht die Auslese zwei Zeitskalen?

Das [Lean-Modul](../lean/Research/Model/AnswerMemory.lean)
modelliert die Folge der Entscheidungen für genau eine mögliche
Ausgabeadresse. Ein Impuls addiert eins. Zwischen Entscheidungen
bleibt der Anteil r des vorherigen Wertes. Die Folge in Lean beginnt
beim neuesten Ereignis. Ein Lesefehler zwischen −1/32 und 1/32
kommt beim Ablesen hinzu. Die Rekursion selbst rechnet exakt.

## Zwei getrennte Fragen an denselben Speicher

1. War der letzte Schritt ein Impuls? Die älteren Schritte sind
   beliebig und unbekannt.
2. Ist acht leere Schritte zuvor genau ein Impuls aufgetreten
   oder herrschte von Anfang an Stille?

Ein Leser der ersten Art muss ein einzelnes aktuelles Ereignis
von zwei unmittelbar vorausgegangenen Ereignissen mit nun stummem
Eingang trennen. Schon diese drei Schritte erzwingen
`r + r² + 2ε < 1`. Für nichtnegative Raten folgt `r < 2/3`.
Nach acht Schritten ist das Signal damit höchstens 1/16.
Der Mittelpunkt zwischen den beiden störungsfreien Messwerten
ist für beide Vorgeschichten erreichbar. An diesem Punkt scheitert
jede deterministische Entscheidung über die zweite Frage.

Der Satz `one_insufficient` kombiniert die Grenzen für zwei
Schwellenleser. `overlap` liefert die stärkere Aussage für
den zweiten Leser. `two_sufficient` konstruiert eine Lösung
mit r = 1/4 für den jüngsten Impuls und s ≥ 15/16 für die zweite
Aufgabe, mit den Schwellen 2/3 und 1/2.

## Bezug zum Schreiber

Im Versuch `NERVA_Modell/research/answer_memory` sinkt die
Aktivität pro Schritt auf ein Viertel. Die zusätzliche Schwelle
wird mit dem Faktor exp(−1/16) ≈ 0,9394 multipliziert. Beide Werte
werden aus der ausführenden Zelle abgefragt. Die rationalen Sätze
betreffen ein idealisiertes Lesemodell. Die trainierte Auslese
ist nichtlinear, hat mehrere Adressen und kennt die Schrittnummer.
Sie erhält im Experiment keine künstliche Lesestörung. Weder der
konkrete Gleitkommafehler noch die Güte deutscher Sätze noch die
Notwendigkeit zweier Zeitskalen für beliebige Netze folgt aus
diesen Sätzen. Für letztere Frage wären andere Klassen von Lesern,
Aufgaben und Informationsquellen zu spezifizieren.
