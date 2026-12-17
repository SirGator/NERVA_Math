# Baby-1 · Wann lokale Ankunftsbestätigung ein Gewicht ändert

Im ersten Replay war am Ende der 48 ursprünglichen Blöcke in allen zwölf
Netzen nur eine der beiden Zuordnungen abrufbar. Die getrennte Folge mit
72 ursprünglichen Blöcken und zwölf neuen Netzstarts erreichte in 12/12
Netzen Ersterwerb, Umkehr und Wiederherstellung. Die beiden Folgephasen
dauerten dort jeweils 24 Blöcke. Das Ein-Kontakt-Modell unten bestimmt,
welche Ankünfte für die Zahl verarbeiteter Gewichtsschritte zählen. Es
erklärt den Unterschied zwischen den Versuchsreihen nicht kausal.
[Erster Replay](https://github.com/SirGator/NERVA_Modell/tree/fc965682da3e25206b10dd4ecee2367cc9ac0500/research/action_effect/debian_goal_choice/arrival) ·
[Replay mit längerer erster Phase](https://github.com/SirGator/NERVA_Modell/tree/a00a5dbb14ce52d185d1a7c10dcaab31ad667a3c/research/action_effect/debian_goal_choice/arrival_extended)

## Beobachtung, Ablauf des Fensters und Übernahme

Ein Kandidatenkontakt hält höchstens eine offene Ankunft. Die Motorkopie
bestätigt diese als Beobachtung, wenn sie am Ziel strikt nach dem
Kandidaten und strikt vor dem Fensterrand eintrifft. Die Bestätigung
merkt Evidenz vor. Erst eine weitere Kandidatenankunft am selben Kontakt
übernimmt den vorherigen Gewichtsschritt, wenn die vorherige Ankunft
mindestens 8.000 µs zurückliegt und die Evidenz eine Zu- oder Abnahme
zulässt. Ein zu früh wiederholter Kandidat ersetzt den offenen Eintrag.
Der bloße Zeitablauf ohne weitere Kandidatenankunft übernimmt keinen
Schritt. Bei abgeschalteter Plastizität oder beim Übernehmen noch
mehrdeutiger Evidenz bleibt das Gewicht erhalten.
[Native Ankunftsregel](https://github.com/SirGator/NERVA/blob/f4339acbc8cfcd32f06a99567bfa9272f8cd6322/src/learning/arrival_confirmation.rs)

`Research.ActionChoice.ArrivalLearning.eligible_of_spaced` zählt für m
ausreichend getrennte Kandidatenankünfte genau `max(0,m−1)` zeitlich
berechtigte Übergänge innerhalb des beobachteten Präfixes. Vorausgesetzt
ist ein anfangs leerer Eintrag auf diesem Kontakt. Die letzte Ankunft
bleibt offen. Bei einer Messung direkt nach einem Phasenwechsel kann
ein übernommener Schritt deshalb noch vom Vorgänger stammen.
Zeitliche Berechtigung und tatsächliche Änderung nach Begrenzung
bleiben getrennte Merkmale.

## Exakte Gewichte nach gleichgerichteten Schritten

Das Modell begrenzt einen erregenden Kontakt nach jeder übernommenen
Änderung auf das Intervall [0,C].
`Research.ActionChoice.ArrivalLearning.stays_bounded` beweist diese
Invariante für eine beliebige Reihenfolge. Für n ausschließlich
bestätigte Schritte mit Erhöhung g gilt `min(C,w+n·g)`. Für n
ausschließlich unbestätigte Schritte mit Abnahme d gilt `max(0,w−n·d)`.
Die Startstärke w liegt jeweils im Intervall. Für eine positive
Gewichtsschwelle θ gilt nach n Abnahmen genau dann `w_neu < θ`, wenn
`n·d > w−θ`. Diese Schwelle beschreibt einen einzelnen Kontakt.
Die Summe zeitlich verteilter Beiträge am Ziel und das Verhalten des
Motorquorums sind weitere Bedingungen.
[Lean-Sätze](../lean/Research/ActionChoice/ArrivalLearning.lean)

Mit exakten reellen Modellwerten 0,030 und 0,022 erreicht ein Gewicht
von 0,050 nach 23 bestätigten Schritten 0,740 und nach 24 Schritten die
Obergrenze 0,750. Von 0,750 aus braucht es 16 statt 15 unbestätigte
Schritte, um strikt unter 0,400 zu fallen. Dieselben Anzahlen in
gemischten Reihenfolgen können andere Endwerte erzeugen. Aus 0,750
führen zuerst Bestätigung und dann Nichtbestätigung zu 0,728.
Bei umgekehrter Reihenfolge endet der Kontakt wieder bei 0,750, weil
die letzte Bestätigung die Obergrenze erreicht.
[Vier Modelltests](../validation/CheckArrivalLearning.lean)

Der Rechenvergleich nimmt konstante Grenzen und Änderungsbeträge eines
Kontakts an und verwendet reelle Arithmetik. Die native Veröffentlichung
der Gewichte verwendet zusätzlich Gleitkommazahlen und Lernresiduen.
Ein Erfahrungsblock liefert keine feststehende Zahl bestätigter Schritte
pro Kontakt. Visuelle Merkmale können von mehreren Wirkungen geteilt
werden. Je nach Folge der Motorankünfte erhalten ihre Kontakte auch in
derselben Phase gemischte Evidenz. Wie viele bestätigte oder
unbestätigte Ankünfte ein einzelner Kontakt wirklich übernimmt, bleibt
eine Messfrage des Rust-Laufs.

```bash
lake build Research.ActionChoice
lake env lean -DwarningAsError=true research/validation/CheckArrivalLearning.lean
```
