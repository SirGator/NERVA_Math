# Wie beeinflusst eine Spur ihren nächsten Zuwachs?

Die [allgemeine Rechnung](../src/NERVA/Dynamics/TraceStability.lean)
betrifft einen Kontakt mit reellem Zustand s. Der Eingang e ist die
vorzeichenbehaftete Koaktivität. Die [Anwendung auf Token](../Token/Memory/WriteStability.lean)
bindet die Rechnung über `signed_update` an `synapticTraceStep` mit
vollständigem Erhalt zwischen den lokalen Schreibereignissen.

    z(s) = s / (ε + |s|)
    U(s,e) = s + c e sigmoid(b + g |e| − k e z(s))

## Gleicher lokaler Reiz

Für ε > 0, c und k nichtnegativ und |e| ≤ 1 gilt bei c k ≤ 8 ε

    |U(s,e) − U(t,e)| ≤ |s − t|.

Die Sekantensteigung von z liegt zwischen 0 und 1/ε, die der Sigmoidfunktion
zwischen 0 und 1/4. Die Sekante des Updates hat deshalb die Form
1 − c k e² u v mit 0 ≤ u v ≤ 1/(4 ε). Sie liegt zwischen −1 und 1.
Das Begrenzen auf das zulässige Intervall kann die Distanz nur erhalten
oder weiter verkleinern. Der Satz `common_history` überträgt das auf
beliebig viele gemeinsame Ereignisse. Eine echte Verringerung ist bei
e = 0 im Inneren des Intervalls ausgeschlossen.

## Verschiedene Reizfolgen

Für die konkrete Einstellung ε = 0,001, c = 0,225 · 0,002, k = 16,
g = 12 und b = −0,5 gilt c k = 0,0072. Für den Einfluss des Reizes bei
festem s begrenzt `evidence_bound` die Steigung durch c (1 + (|g|+k)/4).
Daraus folgt in `trajectory_error` für zwei zeitlich ausgerichtete Folgen

    |s_n − t_n| ≤ |s_0 − t_0| + 0,0036 Σ_i |e_i − f_i|.

Ein ausgebliebenes Schreiben kann innerhalb der Grenzen [−0,9, 0,9]
durch einen Nullreiz dargestellt werden (`idle`). Die Abschätzung
enthält somit auch Kosten unterschiedlicher Schreibzeitpunkte.

## Gegenprobe

Die vorher getestete Einstellung mit α = 0,13, k = 8 und zusätzlichem
Term −12 |z(s)| vergrößert den Abstand zweier verschiedener Spuren
in [−0,9, 0] bei jedem gemeinsamen Reiz 0 < e ≤ 1 strikt
(`damped_expands`). Die Begrenzung greift in diesem Fall nicht.
Das ist eine mögliche Ursache für wachsende numerische Unterschiede.

Die Rechnung über ℝ schränkt weder die Rückkopplung des vollständigen
Graphen noch Rundungsfehler der Implementierung ein. Sie beweist weder
Speicherkapazität noch korrekte Tokenentscheidungen. Die
[Versuchsplanung](https://github.com/SirGator/Nerva-Token/blob/main/docs/benchmarks/direct-local-bounds-protocol.md)
prüft diese Einstellung getrennt auf CPU und CUDA.

## Prüfung

~~~sh
lake build NERVA Token
lake env lean -DwarningAsError=true src/NERVA/Dynamics/TraceStability.lean
lake env lean -DwarningAsError=true Token/Memory/WriteStability.lean
~~~
