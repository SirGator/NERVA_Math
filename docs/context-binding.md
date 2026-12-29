# Welche Hinweise erfordert eine korrekte Zuordnung?

[Lean-Datei](../src/NERVA/Dynamics/ContextBinding.lean) im gemeinsamen
Modell für Token und Sensory. Zwei unterscheidbare Inhalte erscheinen
in derselben Reihenfolge. Eine von zwei Kennzeichnungen wird jedem
Inhalt im aktuellen Durchgang unabhängig zugewiesen. Erst danach
wird einer der Inhalte abgefragt. Bewertet wird die gesamte Antwort,
einschließlich möglicher weiterer Zeichen.

* `hidden` beschreibt zwei ansonsten ununterscheidbare Fälle mit
  unterschiedlichen Zielwerten. Eine identische Ausgabe kann höchstens
  einen davon treffen. So behandeln wir die Abfrage eines unbekannten
  Namens ohne weitere Information.
* `ignores_first` und `ignores_second` begrenzen die Leistung auf
  sechs von acht, wenn eine Antwort vom zugehörigen Kennzeichen
  unabhängig bleibt. `ignores_query` zeigt dieselbe Grenze für
  eine Ausgabe, die die Frage ignoriert. `last_label_attains`
  zeigt die Erreichbarkeit durch die letzte Kennzeichnung allein.
* `distinct_histories` gilt auch für mehr als zwei mögliche Klassen.
  Wenn aus demselben Zustand vor der Abfrage beide späteren Fragen
  in jeder Belegung richtig beantwortet werden, müssen verschiedene
  Belegungen verschiedene Zustände erzeugt haben. Ein Gegenbeispiel
  mit vollständig erhaltener Belegung und falscher Nutzung zeigt,
  warum die Umkehrung scheitert.

Die Sätze gelten für deterministische Ausgaben und die vollständige,
gleich gewichtete Tabelle. Die Ausgabefunktion darf beliebig viele
weitere neuronale Schritte umfassen. Schon sieben von acht Treffern
schließen diese drei speziellen Unabhängigkeiten aus. Damit ist noch
keine Übertragung auf neue Namen nachgewiesen. Im
[gemeinsamen Versuchsaufbau](https://github.com/SirGator/Nerva-Token/blob/main/docs/benchmarks/dialog-words-protocol.md)
werden neue Namen separat geprüft.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Dynamics/ContextBinding.lean
lake build NERVA Token
~~~

## Welche Änderung der Ausgabe verlangt der Konfliktfall?

[BindingInteraction.lean](../src/NERVA/Dynamics/BindingInteraction.lean)
verbindet die [gemessene Zuordnung](https://github.com/SirGator/Nerva-Token/blob/main/docs/benchmarks/dialog-words-binding.md)
mit der Trennbarkeit von vier Aktivitätsmustern. Für dieselben Namen
A und B seien \(a,b,c,d\) die Differenzen der Logits von Ausgang 1
und Ausgang 2 vor der ersten Antwort.

| Historie | Frage nach A | Frage nach B |
|---|---:|---:|
| `A1B2` | \(a\) | \(b\) |
| `A2B1` | \(c\) | \(d\) |

Die gemischte Differenz ist \(D = (a-b)-(c-d)\). Der kleinste
Abstand in der richtigen Richtung ist \(m=\min(a,-b,-c,d)\).

* `additive_iff` zeigt, dass sich diese vier Logitdifferenzen
  genau dann als Summe aus einem Beitrag der Historie und einem
  Beitrag der Frage darstellen lassen, wenn \(D=0\) ist.
* `margin` zeigt \(D\geq 4m\). Bei vier strikt korrekten
  Entscheidungen ist der Abstand positiv. `separated` verbindet
  diesen Fall mit `CellSelectivity.separates`.
* `reversal` schließt die additive Darstellung auch dann aus,
  wenn bei Gleichstand der zweite Ausgang gewinnt.
* `perturbation` begrenzt die Änderung von \(D\) durch
  \(4\varepsilon\), wenn sich jeder Eintrag um höchstens
  \(\varepsilon\) ändert. Das gilt bei festen Testfällen und
  gleicher Skalierung der Logits.
* `insufficient` konstruiert beliebig große positive Werte von
  \(D\) bei durchgehend gleicher Entscheidung. Deshalb messen wir
  auch die kleinste vorzeichenrichtige Differenz und die
  tatsächliche Auswahl unter allen Ausgangszellen.

Die Aussagen gelten für reelle Antworten an diesen vier Punkten.
Sie identifizieren keine einzelne Zelle und keinen bestimmten
Speichermechanismus. Die anderen vier Belegungen mit gleichen
Werten und die Folgetoken werden separat geprüft.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Dynamics/BindingInteraction.lean
lake build NERVA Token
~~~
