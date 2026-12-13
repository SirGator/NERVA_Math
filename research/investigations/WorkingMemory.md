# Später Hinweis und begrenztes Arbeitsgedächtnis

[Die Lean-Datei](../lean/Research/Model/WorkingMemory.lean) trennt
drei Fragen. Was muss der gesamte Zustand unterscheiden können?
Was leistet der gewählte Schreib- und Abrufmechanismus? Welche
Auswirkung hat der numerische Zerfall auf die Siegerentscheidung?
Der Versuch in `NERVA_Modell/research/working_memory/PLAN.md`
prüft zusätzlich die sensorische Erkennung an einem impulsgebenden Netz.

## Erforderliche Information

Fordert ein identischer späterer Hinweis bei allen möglichen
achtstelligen Wörtern exakte Wiedergabe ohne weitere nutzbare
Eingabe, muss die Kodierung injektiv sein (`distinguish`).
`capacity` zählt 26⁸ = 208 827 064 576 Zustände. Für einen Speicher
mit fester Bitzahl ergibt sich die Untergrenze von 38 Bit (`bits`).
Dazu zählen alle noch lesbaren Zustände, auch im Kern oder in
einem externen Speicher. Für ein beschränktes Vokabular und bei
erlaubten Fehlern ergibt sich diese Forderung nicht. Bei Folgen,
die vorwärts und rückwärts verschieden sind, verfehlt jede
unveränderliche Antwort mindestens eine Richtung (`need_cue`).

## Erreichbare Leistung im diskreten Modell

`write_order` zeigt, dass das Schreiben bis zur Kapazität die
Reihenfolge erhält. `overflow` beweist die Verdrängung bei
Überlauf. `play` liest pro Schritt an genau einem Ende, lässt
die übrige Liste in ihrer Reihenfolge und erzeugt bei leerer
Liste keine Symbole. Die Umkehrung in der Definition dient der
mathematischen Beschreibung des Zugriffs vom Ende. Der ausführbare
Rust-Leser entnimmt einzelne Aktivierungsmuster aus einer
doppelseitigen Warteschlange. Die Präfixaussage `read_order` gilt
für jede Schrittzahl, auch während einer unvollständigen Ausgabe.
`complete` setzt sie mit dem Schreiben zusammen. Voraussetzung sind
bereits korrekte Symbole, ein korrekt ausgewählter Auftrag und ein
fehlerfreier Zugriff auf jeden Platz. Die getrennte numerische
Aussage liefert eine hinreichende Bedingung für die Rangfolge.

## Numerische Stabilität

Die ungestörte Aktivierung jedes Buchstabens entwickelt sich nach

```text
D(x) = trunc(63 x / 64)
63 x - 63 ≤ 64 D(x) ≤ 63 x + 63
```

Hier bedeutet trunc Abschneiden in Richtung null, auch für negative
Werte. Für einen gewünschten Abstand k ≤ 126 nach einem Schritt
genügt der vorherige Abstand k + 4. Denn 63(k + 4) − 126 ≥ 64k.
`horizon` wendet dies induktiv an, beginnend mit einem gewünschten
Endabstand von eins. Die größte während des Beweises benötigte
Zwischenschranke ist 125. `preserve` gilt gleichzeitig für alle
25 Konkurrenten bei anfänglichem Mindestvorsprung 129.

Der früheste Eintrag erlebt höchstens sieben weitere Buchstaben,
16 leere Fenster, einen Hinweis und acht Ausgabeschritte.
`window` liefert die zugehörigen 32 Aktualisierungen. Damit ist
der Abstand in ganzzahligen Projektionseinheiten direkt am
Schreibzeitpunkt prüfbar. Die Rangfolge kann auch bei kleineren
Abständen stabil bleiben. Der Satz behauptet keine Notwendigkeit.

Die formalen Aussagen modellieren weder die anfängliche Erkennung
noch das Erlernen der Richtung, die konkrete Implementierung,
die Zeit bis zum nächsten Motorimpuls oder allgemeine Intelligenz.
Diese Schnittstellen erfordern gesonderte Experimente.
