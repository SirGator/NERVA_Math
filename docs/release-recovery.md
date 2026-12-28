# Wie viel kann ein Kontakt in einer Reizfolge übertragen?

Der [Beweis in Lean](../src/NERVA/Dynamics/ReleaseRecovery.lean)
beschreibt den Ressourcenanteil eines einzelnen Kontakts im
[gemeinsamen Framework](https://github.com/SirGator/NERVA/blob/917fd26/src/core/short_term.rs).
Für die verfügbare Fraktion r nach dem letzten Spike, eine neue Pause d
und eine Erholungszeit τ > 0 gilt vor der nächsten Abgabe

    R = 1 − (1 − r) exp(−d/τ).
    a = R u
    r' = R − a

Die aktuelle Nutzung u darf sich bei jeder Abgabe im Intervall [0, 1]
ändern. Die Ressource bleibt in [0, 1]. Der neue Zugewinn R − r
ist höchstens d/τ. Die Gesamtabgabe einer beliebigen Folge **einschließlich der letzten
verbleibenden Ressource** ist damit höchstens die anfängliche
Ressource plus die Summe der Pausen geteilt
durch τ. Das gilt auch bei wechselnder Nutzung. Die erste Abgabe einer
frischen Synapse startet mit r = 1 und Pause null.

## Vollständiger Verbrauch

Bei u = 1 bleibt nach jeder Abgabe null übrig. Ab dem zweiten Spike
gilt a(d) = 1 − exp(−d/τ). Bei kürzerer Pause fällt die einzelne
Abgabe schwächer aus. Wird eine Pause in s und l aufgeteilt, gilt exakt

    a(s) + a(l) − a(s + l) = a(s) a(l).

Ein zusätzlicher Spike kann also trotz kleinerer Einzelabgaben die
Gesamtabgabe erhöhen. Die Obergrenze für eine Folge von 50 ms mit
voller Anfangsressource und τ = 10 ms ist 6. Sie betrifft die Summe
der Freisetzungsfaktoren an einem Kontakt. Für die spätere Zellantwort
spielen auch Gewichte, Vorzeichen, Zeitpunkt, Integration, Schwellen
und weitere Eingänge eine Rolle.

Die Sätze gelten über reellen Zahlen. Die Rundung in den Rust-Zuständen
und eine mögliche Änderung der Bildbenennung sind getrennt zu prüfen.

~~~bash
lake env lean -DwarningAsError=true src/NERVA/Dynamics/ReleaseRecovery.lean
lake build NERVA Token
~~~
