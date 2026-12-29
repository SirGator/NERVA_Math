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
