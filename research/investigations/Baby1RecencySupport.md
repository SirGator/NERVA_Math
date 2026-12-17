# Baby-1 · Gemeinsame Merkmale bei der motorischen Freigabe

Im gepaarten geschlossenen Blender-Versuch verschob die erworbene Hemmung bei
gleichem Bild das Quorum für `up` von 19.001 auf 35.001 µs. Die drei anderen
Quoren blieben an ihren Zeitpunkten, und `right` wurde im intakten Arm gewählt.
Beide Arme führten in 32 Gelegenheiten je 16 Bewegungen aus. Der intakte Arm
besuchte 6 Stellungen mit 10 neuen Wegen, der Schnittarm 5 mit 4. In beiden
Replay-Aufnahmen wurde bei je 384 Entscheidungen mit intakter Freigabe kein
Quorumsabstand unter 50 µs gemessen. Die räumliche Abdeckung
blieb in beiden Aufnahmen hinter der Gleichverteilung. Der Befund trennt die
erfolgreiche Zeitverschiebung von der weiterhin begrenzten Erkundung.
[Physischer Pilot](https://github.com/SirGator/NERVA_Modell/blob/aab6d9fb5cb0d214d9d9e4559019ff327ed2ae70/research/action_effect/active_blender/debian_viewport/plane/recency_release_live/README.md), [Replay und kausale Kopien](https://github.com/SirGator/NERVA_Modell/blob/aab6d9fb5cb0d214d9d9e4559019ff327ed2ae70/research/action_effect/active_blender/debian_viewport/plane/recency_release/README.md)

## Überlappende Aktivierung an einem Motorpfad

Derselbe frühe Motorpfad empfängt in zwei Kontexten die aktiven Merkmalsmengen
`A` und `B`. Seine Gewichte `w`, der sonstige Antrieb und das Auswertungsfenster
bleiben gleich. Der modellierte Hemmungswert `H(A)` ist die Summe der Beiträge
`w(i)` für `i ∈ A`. Er bezeichnet additiven Antrieb in einer einheitlichen
Modellskala, ohne Umrechnung in Energie, Spannung oder Quorumszeit des
Rust-Gewebes. `τ` bezeichnet den Hemmungswert, ab dem der frühe Pfad geschlossen
bleibt. Ein späterer Wahlweg liegt außerhalb dieses Modells.

Die Differenz `H(A) − H(B)` besteht genau aus den vorzeichenbehafteten
Beiträgen der exklusiven Merkmale. Bei `|w(i)| ≤ c` kann ihr Betrag
höchstens `c · (|A \ B| + |B \ A|)` erreichen. Die Schnittmenge kann in
beiden Kontexten dennoch erhebliche Hemmung erzeugen. Bei identischen
aktiven Mengen und gleichem sonstigen lokalem Zustand erhalten beliebige
deterministische lokale Ausleser dieselbe Beobachtung. Eine große
Schnittmenge und hohe Sparsamkeit sind jeweils mit einem Abrufverlust
vereinbar. Ein formales Beispiel mit hundert möglichen Merkmalen setzt in
beiden Zuständen dasselbe Einzelmerkmal. Ein anderes setzt je ein verschiedenes
Einzelmerkmal, das an diesem Empfänger unter gleichen Gewichten denselben
Hemmungswert erzeugt.

## Abzug und Schwellmargen

Seien `C` der gemeinsame Beitrag, `E_A` und `E_B` die exklusiven Beiträge und
`r ≥ 0` der Höchstbetrag unabhängig eintretender Fehler je Auslese. Ein in
beiden Zuständen gleicher Abzug `q` hemmt den frühen Pfad in `A` und gibt ihn
in `B` bei unveränderter Schwelle `τ` robust frei genau dann, wenn

```text
C + E_B + r − τ < q ≤ C + E_A − r − τ.
```

Die linke Ungleichung ist strikt, weil ein Wert genau an der Schwelle den
Pfad sperrt. Die rechte Grenze erlaubt Gleichheit. Liegt die Obergrenze des
verfügbaren Signalabstands bei höchstens `2r`, genügt kein gemeinsamer Abzug.
Er verändert den Abstand zweier Hemmungswerte nicht. Bleibt der Pfad vor dem
Abzug in beiden Kontexten auch am unteren Fehlerrand gesperrt und erfüllen
die exklusiven Anteile die beiden Margen, genügt das Entfernen von `C`.

Das geprüfte Beispiel verwendet `C = 4`, `E_A = 3`, `E_B = 1`, `τ = 2` und
`r = 0,5`. Die rohen Werte 7 und 5 sperren den frühen Pfad in beiden Kontexten.
Jeder Abzug `3,5 < q ≤ 4,5` trennt beide robust. Der tatsächliche Schnitt der
Merkmalsmengen ist hier eine mathematische Referenzgröße. Ob räumlich lokale
Spuren oder Vergleichseingänge einen hinreichend genauen Abzug liefern und
ob dies die Besuchsverläufe verbessert, bleibt eine empirische Frage. Die
beobachteten engen Besuchsverläufe allein identifizieren keine gemeinsame
Hemmungsursache. [Lean-Sätze](../lean/Research/ActionChoice/RecencySupport.lean), [Modelltests](../validation/CheckRecencySupport.lean), [Modell der Wahlzeit](Baby1RecencyLatency.md)
