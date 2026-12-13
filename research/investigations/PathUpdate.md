# Wie stark muss sich eine Verbindung ändern?

[Lean-Modul](../lean/Research/Model/PathUpdate.lean) · KM-725 bis KM-734 ·
[Auswahl zwischen zwei Absichten](RoleFeedback.md)

Ein Leser soll die unterrichtete Folge von Wortrollen gegenüber
der stärksten konkurrierenden Folge bevorzugen. Jeder vollständige
Pfad aktiviert eine Folge von Kontakten. Für die Rechnung zählt
pro Kontakt seine Häufigkeit auf dem Pfad. Ein Kontakt kann über
mehrere Wörter hinweg beteiligt sein.

## Minimale Korrektur für einen Konkurrenten

Die Vektoren a und b zählen die Aktivierungen auf dem Lehrerpfad
und dem Konkurrenzpfad. Der Abstand unter signierten Gewichten w
ist das Skalarprodukt von w mit d = a − b. Dadurch fallen gleiche
Aktivierungen auf beiden Pfaden heraus. Es gilt für den nichtnegativen
Fehlbetrag g und die Summe E der quadrierten Einträge von d

```
s = min(1, g / E)
w' = w + s · d
Abstand nachher − Abstand vorher = min(g, E)
```

Bei E = 0 sind beide Kontaktbelegungen gleich. Der Versuch lässt
dann die Gewichte unverändert. Die Division durch null in Lean
ergibt für rationale Zahlen ebenfalls null.

Für g ≤ E hat der gewählte Schritt die kleinste quadratische Größe
unter allen Änderungen, die den verlangten Vorsprung erreichen
(`closest`). Der Beweis entwickelt die nichtnegative Summe der
Quadrate der Differenz zu einer beliebigen hinreichenden Anpassung.
Ein größerer Fehlbetrag lässt bei begrenztem Schritt einen Rest.

## Erhalt früher gelernter Antworten

Jeder andere Abfragevektor v erfährt die Änderung s · ⟨d,v⟩.
Orthogonalität genügt daher zum vollständigen Schutz seines Werts,
auch wenn sich einige Kontakte überschneiden. Ein negatives
Skalarprodukt ist bei positivem Schritt notwendig und hinreichend
für eine Abnahme. Für den Abstand zweier alter Angebote setzt man v
gleich ihrer eigenen Kontaktdifferenz.

Diese Aussagen betreffen einen festgehaltenen Konkurrenten und
exakte rationale Arithmetik. Eine andere Folge kann anschließend
den höchsten Wert erhalten. Neue Beispiele, Rundung und zeitliche
Mittelung sind zusätzliche Einflüsse. Aus der Minimalität eines
Schritts folgt keine Garantie gegen späteres Vergessen.

Der empirische Vergleich im Schwesterprojekt steht unter
`NERVA_Modell/research/role_feedback/PATHS.md`. Dort gehen die
Vorgänger auf beiden Pfaden mit ihren jeweils eigenen
Kontakten ein. Eine explizite Suche bestimmt den Konkurrenten.
