# Welche lokalen Messwerte reichen für neue E/I-Kontakte?

Die [Partnerwahl im aktuellen Lernfenster](https://github.com/SirGator/NERVA/blob/5a2065f/docs/research/local-recruitment.md)
schätzt die Antwort eines Empfängers anhand von K Vergleichssignalen.
Der [Beweis](../src/NERVA/Development/LocalPrediction.lean)
zeigt, wie sich die Summe der lokalen Korrekturen berechnen lässt,
sobald die letzte Beobachtung des Fensters vorliegt.

## Warum das Vorzeichen zählt

Für eine mögliche Quelle x, Antwort y und Vergleichssignale sⱼ
bezeichne C(u,v) die **Summe** der zentrierten Produkte von u und v
über n Beobachtungen. Die Steigungen und die Vorhersage lauten

    bⱼ = (g / K) C(sⱼ,y) / (C(sⱼ,sⱼ) + n ε)
    ŷᵢ = Mittel(y) + Σⱼ bⱼ (sᵢⱼ − Mittel(sⱼ)).

Dann gilt für den Aktivitätssollwert r

    Σᵢ xᵢ (r − ŷᵢ) = n Mittel(x) (r − Mittel(y)) − Σⱼ bⱼ C(x,sⱼ).

`without_replay` verbindet diese Identität mit der
[Online-Rekursion](../src/NERVA/Development/ActivityFormation.lean)
für zentrierte Produkte. `shared_mean` zeigt, dass alle Kandidaten
dieselben Mittelwerte der Vergleichssignale verwenden können.
`signed_sum` verbindet das Ergebnis mit der vorzeichenbehafteten
Korrektur für einen einzelnen Kontakt.

Erreicht die mittlere Antwort den Sollwert, verschwindet der erste
Summand. Bei einer rein mittelwertbasierten Regel verschwindet damit
die gesamte Evidenz. Für eine erregende Quelle kann eine hinreichend
negative Summe Σⱼ bⱼ C(x,sⱼ) den Ausschlag geben, für eine hemmende
eine hinreichend positive. Bei Schwelle τ und positivem
regularisiertem Effektivwert d der Quelle lautet der genaue Test

    τ d n < −Vorzeichen · Σⱼ bⱼ C(x,sⱼ).

`at_balance` beweist die Äquivalenz für n > 0. Die lokale Konkurrenz
um freie Plätze, die Mindestzahl an Beobachtungen und die räumliche
Zulässigkeit bleiben zusätzliche Bedingungen. Bei K = 0 ist die
Summe leer. Ein Kontakt allein garantiert keine brauchbare Schaltung.

## Reichweite der Aussage

Die Identität gilt bei gleicher Beobachtungsfolge, festem Sollwert
und innerhalb des Fensters konstanten Schätzparametern. Sie braucht
weder unabhängige Reize noch unkorrelierte Vergleichssignale. Die
Koeffizienten entstehen aus getrennten Steigungen. Eine gemeinsame
Mehrfachregression wird hierbei nicht vorausgesetzt. Gleitkommafehler
und ihre möglichen Auswirkungen auf spätere Partnerwahlen werden im
[Framework-Versuch](https://github.com/SirGator/NERVA/blob/0f6aa73/docs/research/local-statistics-protocol.md)
separat geprüft.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Development/LocalPrediction.lean
lake build NERVA Token
~~~

Für die anschließende [Konsolidierung](local-consolidation.md)
lässt sich die Stabilität einzelner Entscheidungen getrennt prüfen.
