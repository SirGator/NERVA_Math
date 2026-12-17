# Baby-1 · Vorübergehender Schutz wirksamer Handlungswege

Im Debian-Leseraum ergab vollständige Exposition 119/126 wirksame
Probevorschläge gegenüber 107/126 bei selbst erzeugter Exposition.
Ein Gewinn trat in drei der sechs Netzstarts auf. Das vorab festgelegte
Kriterium wurde verfehlt. Vollständige Exposition verringerte die Zahl
der Ansichten, in denen sämtliche wirksamen Wege einen Hemmimpuls
erhielten, von 54/126 auf 13/126. Sie ließ weiterhin 165 einzelne
wirksame Kandidaten mit Hemmimpuls übrig. Die geänderte Exposition
änderte zugleich die Reihenfolge der Erfahrungen.
[Abdeckungsversuch](https://github.com/SirGator/NERVA_Modell/tree/00e7a984b6371195daa6c85823a28e2260c64276/research/action_effect/affordance_coverage)

## Gewicht und Reihenfolge

Das Modell betrachtet einen Kontakt, der ein hemmendes Relais speist.
Ein Gewichtsupdate wird nach einer abgeschlossenen lokalen Beobachtung
übernommen. Die Grundregel verstärkt bei ausbleibender Rückmeldung um
0,20 und schwächt bei erhaltener Rückmeldung um 0,20 ab. Eine zu
prüfende Variante erhöht die Abschwächung auf 0,40. Nach jeder Änderung
wird das Gewicht auf den Bereich von 0,02 bis 1,10 begrenzt. Der Kontakt
empfängt ausschließlich die zugestellten lokalen Signale.
[Vorheriges Kontaktmodell](Baby1ArrivalLearning.md) ·
[Frist und Veröffentlichung am Folgekandidaten](Baby1SensoryTimeout.md)

`Research.ActionChoice.EffectProtection.stays_bounded` überträgt die
bisherige Beschränkung auf eine positive Untergrenze L.
`Research.ActionChoice.EffectProtection.below_after_effects` bestimmt,
wann n aufeinanderfolgende bestätigte Abschwächungen die Kontaktstärke
unter eine Schwelle θ oberhalb von L bringen. Genau dann gilt
`n·d > w−θ`. Beispielsweise bringt ein bestätigter Schritt von 0,40
die Stärke 1,10 auf 0,70. Mit 0,20 sind es zwei Schritte. Die
rechnerische Schwelle 0,72 dient hier zur Überprüfung der Gewichtsdynamik.
Ob das Relais tatsächlich feuert, hängt von seinen gesamten Eingängen,
Übertragungsverlusten und seinem Zustand ab.

Die Reihenfolge bleibt bei gemischten Beobachtungen relevant. Mit
Startstärke 0,02 führen 0,20 Verstärkung und danach 0,40 Abschwächung
zurück auf 0,02. In umgekehrter Reihenfolge ergibt sich 0,22. Die
abgeschnittene Abschwächung wird im zweiten Fall nicht nachgeholt.
`Research.ActionChoice.EffectProtection.asymmetric_order_matters`
prüft beide Reihenfolgen mit denselben Beobachtungszahlen.

## Ende des Schutzes ohne neue Bestätigung

Die zweite Variante vergibt für eine zugestellte, zum lokalen Fenster
passende Wirkung einen Kontaktkredit und begrenzt den Vorrat auf drei.
Sie behält die Abschwächung um 0,20 bei. Eine spätere ausbleibende
Rückmeldung kann bei frischem Vorrat einen Kredit verbrauchen und
dadurch die Verstärkung überspringen. Frische wird anhand der Kopiezeit
und der letzten zugestellten passenden Wirkung berechnet. Liegt die
Kopiezeit mindestens 750 ms nach dieser Wirkung, gilt der Vorrat bei
der Auswertung als abgelaufen. Die Kreditvergabe und der Zeitpunkt der
Übernahme folgen der lokalen Beobachtungsregel.

`Research.ActionChoice.EffectProtection.unshielded_after_credit` zeigt
für r vorhandene Kredite und ausbleibende neue Bestätigung, dass der
Vorrat höchstens r Verstärkungsschritte unterdrückt. Bei maximal drei
Krediten ist der vierte Schritt
spätestens wieder ungeschützt. `Research.ActionChoice.EffectProtection.unshielded_at_expiry`
zeigt dieselbe Wirkung schon beim ersten Kopiezeitpunkt ab Ablauf der
Frist. Die Übernahme wartet weiterhin auf die dafür berechtigte nächste
Ankunft. Die Frist garantiert daher keine Änderung nach einer bestimmten
Zeit in einem Kontakt ohne weitere Gelegenheiten.

`Research.ActionChoice.EffectProtection.finite_return_horizon` ergibt
eine ausreichende Anzahl `r + ceil(max(0,(θ−L)/g))` übernommener
ausbleibender Rückmeldungen, um bei g > 0 eine Gewichtsschwelle θ
höchstens an der Obergrenze zu erreichen. Selbst vom Boden 0,02 aus
reichen damit bei θ = 0,72 und g = 0,20 sieben solcher Beobachtungen.
Die Schranke setzt einen zusammenhängenden Abschnitt ohne neue
Bestätigung voraus. Fortgesetzte bestätigte Rückmeldungen dürfen den
Vorrat vorher erneuern.

## Gemeinsame Kontakte begrenzen die Selektivität

Im Leseraum waren die 21 vollständigen nativen Merkmalsmengen
verschieden. Zwei Ansichten überlappten zu bis zu 91,4 %. Für alle 35
wirkungslosen Tastenkombinationen fand die externe Auswertung mindestens
ein unterscheidendes Merkmal. Eine einzelne gemeinsam verwendete
Leitung kann trotzdem dieselbe lokale Vorgeschichte aus zwei Ansichten
empfangen. Dann kann sie das Gewicht auch mit Kredit oder stärkerer
Abschwächung nicht zugleich unter der Schwelle für die wirksame Ansicht
und an oder über der Schwelle für die wirkungslose Ansicht halten.
`Research.ActionChoice.EffectProtection.aliased_no_selective_brake`
prüft genau diesen Konflikt. Das konkrete Kleinstmodell hat zwei
verschiedene physische Wirkungen und dieselbe gelieferte Lernspur vor
der Wahl. Die Trennung kann in weiteren Kontakten des tatsächlichen
Gewebes liegen. Die Sätze bestimmen weder deren Erreichbarkeit noch
einen empirischen Vorteil der Varianten.
[Gemessene Merkmale und Hemmungsdiagnose](https://github.com/SirGator/NERVA_Modell/tree/00e7a984b6371195daa6c85823a28e2260c64276/research/action_effect/affordance_policy) ·
[Lean-Sätze](../lean/Research/ActionChoice/EffectProtection.lean) ·
[Fünf Modelltests](../validation/CheckEffectProtection.lean)

```bash
lake build Research.ActionChoice
lake env lean -DwarningAsError=true research/validation/CheckEffectProtection.lean
```
