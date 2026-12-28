# Wann kann eine hemmende Quelle nachrücken?

[Lean-Modul](../src/NERVA/Development/Complementary.lean)
zur [gemeinsamen Auswahl mehrerer Kontakte](https://github.com/SirGator/NERVA/blob/7bb5700/src/development/complementary.rs).

Ein Empfänger vergleicht seine Reaktion zu zwei Zeitpunkten. r ist die
Differenz. Die erste ausgewählte Quelle u erklärt rechnerisch einen
Anteil dieser Differenz. Die mögliche hemmende Quelle v konkurriert
danach um einen weiteren freien Kontakt.

    g = Cov(u,r)       q = Var(u) + ε
    a = Cov(v,r)       b = Var(v) + ε
    h = Cov(v,u)       δ = λ g / q
    r' = r − δ (u − Mittel(u))

Für eine positive Regularisierung ε und eine Mindestschwelle τ gilt

    −Cov(v,r') / √b > τ  genau dann, wenn
    λ g h > q (a + τ √b).

Der Satz `centered_residual` verknüpft den Abzug mit der laufenden
Kovarianzberechnung über jedes endliche Fenster. `signed_fit` zeigt,
warum sich das Vorzeichen der schon gewählten Quelle im geschätzten
Beitrag herauskürzt. Bei der Auswahl selbst bleibt es entscheidend.

Für a ≥ 0, g ≥ 0, λ ≥ 0 und τ ≥ 0 kann die hemmende Quelle vor
dem Abzug die Schwelle nicht überschreiten. Bei h ≤ 0 kann sie es
nach dem Abzug ebenfalls nicht. Bei positiver Überlappung h und
hinreichend großem erklärten Anteil ist dagegen erstmals eine
hemmende Verbindung zugelassen. Andere Kandidaten können im Wettbewerb
weiterhin höhere Werte haben.

## Beispiel mit zwei Quellen

| Beobachtung | u erregend | v hemmend | r |
|---:|---:|---:|---:|
| 1 | 0 | 0 | 1 |
| 2 | 0 | 1 | 0 |
| 3 | 1 | 1 | 2,01 |
| 4 | 1 | 2 | 1,01 |

Mit ε = 0,01 ergeben sich g = 0,2525, q = 0,26, a = 0,0025,
b = 0,51 und h = 0,25. Für τ = 0,000001 ist zuerst nur u
zulässig. Mit λ = 1/16 wird auch v zulässig. Die Sätze
`example_moments`, `example_excitation` und `example_recruits`
rechnen dies über ℝ nach. Ein Test im Framework verwendet dieselben
vier Beobachtungen in FP32 und die reale Auswahlfunktion.

Das Resultat gilt für die lokale Auswahl bei gegebenen Zellvorzeichen
und Beobachtungen. Die Entstehung der Beobachtungen, die spätere
Stabilität von Pfaden und der Nutzen für eine Aufgabe sind eigene
Fragen. Die [Sensory-Versuche](https://github.com/SirGator/NERVA_Modell/blob/c18682c/research/token_ports/refinement-residual-sources.md)
und [Token-Versuche](https://github.com/SirGator/Nerva-Token/blob/504844a/docs/benchmarks/direct-local-complementary.md)
prüfen die Funktion nach dem tatsächlichen Einbau.

~~~sh
lake build NERVA Token
lake env lean -DwarningAsError=true src/NERVA/Development/Complementary.lean
~~~

Eine weitere Ursache für eine veränderte Zulassung ist die
[gemeinsame Zentrierung über verschiedene Vorgeschichten](exposure.md).

Die [Kosten einer konstanten Korrektur](recruitment-level.md) bestimmen,
wie weit die Zellmittelwerte bei der Quellwahl berücksichtigt werden.
