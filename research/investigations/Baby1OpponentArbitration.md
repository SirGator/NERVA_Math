# Baby-1 · Selektive Hemmung vor der Handlung

Ein früher nativer Vorhersageversuch erhielt einen vorgegebenen Motorport. In zwei
Panels mit unterscheidbaren physischen Wirkungen reproduzierte er 23 von 24 Mengen
signierter Rezeptoradressen. Die ursprünglichen Impulszeiten wurden dabei nicht
rekonstruiert. Ein lernender Start gab vor der aktuellen Kopie einen vorzeitigen Burst
aus. Die nächste Prüfung öffnet Vorhersagepfade für mehrere vorbereitete Handlungen.
[Nativer Vorhersageversuch](https://github.com/SirGator/NERVA_Modell/blob/f25d2253e998e6b238a881967170afc2e7b612e4/research/action_effect/affordance_prediction/README.md)

## Ein Vergleichszeitpunkt

Die beiden weitergeleiteten Kandidaten haben Antriebe `L` und `A` auf einer
gemeinsamen Skala. Bei Schwelle `θ` gewinnt ein Kandidat streng, wenn sein Antrieb
mindestens `θ` erreicht und den anderen übersteigt. Der Basistest hat einen
eindeutigen Anführer, wenn `L ≥ θ` und `L > A`. Die modellierte Bremse reduziert
`L` um `b`, die Mithemmung des Alternativwegs reduziert `A` um `s`. Die
Alternative gewinnt genau dann, wenn

```text
θ + s ≤ A    und    L − A < b − s
```

Damit kann `b` bei unverändertem Alternativweg nur bei vorhandener, ausreichend
starker Alternative eine neue Wahl auslösen. Eine Bremse in Höhe des Antriebsabstands
ergibt Gleichstand, gleiche Abzüge auf beiden Wegen erhalten die Reihenfolge. Eine
Bremsobergrenze höchstens in Höhe des Abstands reicht bei nichtnegativer Mithemmung
für keinen strengen Wechsel. [Lean-Modul](../lean/Research/ActionChoice/OpponentArbitration.lean)

Im idealisierten Vergleich startet die Bremse nur bei einer exakten inversen
Vorhersage zur letzten gerichteten Änderung. Der Satz `aligned_opponent_switch_iff`
verwendet das Modell der [gerichteten Rückkehr](Baby1DirectedReturn.md), um den
betroffenen Weg über dessen vorhergesagten Endpunktcode zu bestimmen. Voraussetzung
sind ausgerichtete Codekoordinaten, ein gemeinsamer mittlerer Zustand und eine
getrennt zugeordnete Vorhersage je Kandidat. Der nicht passende Kandidat behält
seinen Antrieb. Der Beweis setzt exakte Übereinstimmung voraus. Teilüberlappung,
verlorene zeitliche Information und der kausale Erwerb der Vorhersagen sind
gesondert zu prüfen.

## Wiederverfügbarkeit und Quellenzuordnung

Bei verbleibender Bremse `r` gewinnt der ursprüngliche Anführer wieder streng,
sobald `r ≤ L − θ` und `r < L − A`. Bei konstanten Antrieben, positiver Reserve
gegenüber Schwelle und Alternative und ausbleibender Nachverstärkung sorgt
`r = b qⁿ` mit `0 ≤ q < 1` nach endlich vielen Schritten für einen strengen
Sieg in jedem weiteren Vergleich. Der Beweis wählt einen Schritt mit
`qⁿ < min(L − θ, L − A)/b` für `b > 0`. Nach einem erneuten Treffer, bei
veränderten Antrieben oder genau an der Schwelle gilt diese Folgerung ohne weitere
Annahmen nicht.

Eine Summation beider vorbereiteten Vorhersagen liefert denselben Code, wenn der
passende und der nicht passende Kanal ihre Rollen tauschen. `merged_forecasts_cannot_attribute`
beweist, dass eine Zuordnung allein aus dieser Summe in mindestens einem der beiden
Fälle scheitert. Separate synaptische Träger, zeitlich eindeutig zuordenbare
Ereignisse oder weitere lokale Hinweise können die Beobachtung ändern.
[Formale Mehrdeutigkeit lokaler Beobachtungen](Baby1SensoryTimeout.md)

## Bezug zum zeitlichen Versuch

Der geplante Versuch trennt die Vorhersagewege der vorbereiteten Kandidaten und
öffnet das Lernfenster erst mit der Kopie des tatsächlich ausgeführten Ports.
Im Entwurf folgt die erste motorische Stimme nach etwa 19 ms, der gleichförmige
späte Antrieb nach etwa 35 ms. Das skalare Modell beschreibt einen Vergleich von
erreichten Antrieben. Die native Entscheidung wertet die frühesten motorischen
Impulse aus und sieht bei weniger als 50 µs Abstand Warten vor. Die Bedingungen
für die skalare Bremse setzen voraus, dass die Hemmung vor der betrachteten
Stimme eintrifft. Der Vergleich enthält keinen Beweis für diese Ankunft.
Ein gepaarter Versuch mit gleichem aktuellem Bild und gewechseltem Vorgänger kann
die rechtzeitige Hemmung des jeweils passenden Kandidaten prüfen. Ein eigener
Arm kann die Verfügbarkeit des späten Wegs bei fehlender Alternative messen.

In den [Modelltests](../validation/CheckOpponentArbitration.lean) sind selektiver
Wechsel, gleich starke Mithemmung, Gleichstand, fehlende Alternative,
Wiederverfügbarkeit, ausbleibende Wiederverfügbarkeit genau an der Schwelle und
vertauschte Quellen als konkrete Fälle geprüft. Die Parameter der Beispiele sind
dimensionslose Modellwerte.
