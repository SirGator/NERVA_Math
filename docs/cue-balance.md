# Welche Trefferquote erlaubt ein einzelner Hinweis?

Ein Netz kann bei allen Trainingsbeispielen das richtige Ausgabezeichen wählen, obwohl es dafür nur eine wiederkehrende Formulierung nutzt. Das Modul [CueBalance](../src/NERVA/Dynamics/CueBalance.lean) bestimmt die beste mögliche Trefferzahl für jede vorgegebene Gruppierung der Beispiele. Die Gruppierung darf auch mehrere Hinweise zusammenfassen.

Für jeden Wert \(i\) des Hinweises bezeichnen \(n_i\) und \(p_i\) die Häufigkeiten negativer und positiver Zielentscheidungen. Die Entscheidung eines Verfahrens, das nur den Hinweis kennt, muss für alle Beispiele desselben Werts gleich sein. Mit \(N=\sum_i(n_i+p_i)\) gelten die folgenden Aussagen.

* `maximal` und `ceiling` zeigen, dass die Mehrheitsentscheidung je Gruppe das Optimum erreicht. Für die optimale Trefferzahl gilt \(2 C^*=N+\sum_i |p_i-n_i|\).
* `mistakes` liefert die minimale Fehlerzahl \(\sum_i\min(n_i,p_i)\).
* Nach `no_advantage_iff` erreicht jedes solche Verfahren höchstens die Hälfte genau dann, wenn die beiden Häufigkeiten **innerhalb jedes Hinweiswerts** gleich sind. Eine ausgeglichene Gesamtverteilung reicht dafür nicht.
* Nach `no_gain_over_negative_iff` ist die ständige Wahl „nein“ genau dann optimal unter diesen Verfahren, wenn in jeder Gruppe \(p_i\le n_i\) gilt. Diese Variante ist für häufige negative Beispiele nützlich.

## Beispiel aus der Tokenforschung

Im [Versuch zu Python-Namen](https://github.com/SirGator/Nerva-Token/blob/7e3b1af/docs/benchmarks/dialog-identifier-compound-cues-protocol.md) bezeichnet „positiv“ das Auftreten des Unterstrichs in der Zielantwort. Ein Hinweis ist die Aktivierung des Eingangs 326 im Auftrag. 10.752 Zeilen ohne den Hinweis haben ausschließlich negative Ziele. 5.376 Zeilen mit dem Hinweis haben ausschließlich positive Ziele. Die beste Regel, die nur diesen einen Hinweis kennt, erreicht 16.128 von 16.128.

Ein möglicher Gegenversuch kreuzt zwei Formulierungen mit zwei Namensformen. Jede Formulierung erscheint je 1.344-mal mit und ohne Unterstrich. Im gekreuzten Teil erlauben die Formulierungen damit maximal 2.688 von 5.376 Treffern. Fügt man 5.376 allgemeine Aufgaben ohne Unterstrich und ohne den Hinweis hinzu, erreicht die ständige Wahl „nein“ 8.064 von 10.752. Die zusätzliche Kenntnis des Hinweises verbessert diese Zahl nicht.

Die Rechnung bezieht sich auf die Häufigkeiten und die gewählte Gruppierung. Sie sagt weder, dass ein bestimmtes Netz die optimale Regel lernt, noch dass alle anderen Abkürzungen ausgeschlossen sind. Die prüfbare Antwort ist hier eine einzelne binäre Eigenschaft. Ein vollständiger Python-Ausdruck verlangt weitere korrekte Entscheidungen.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Dynamics/CueBalance.lean
lake build NERVA Token
~~~
