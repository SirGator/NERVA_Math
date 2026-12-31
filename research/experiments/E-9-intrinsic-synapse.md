# E-9 · Plastizität einer einzelnen Synapse

[Lean-Modul](../lean/Research/LocalDynamics/IntrinsicSynapse.lean) ·
[Versuchscode](intrinsic_synapse.py)

Für eine spätere lokale Beobachtung (y) und den momentanen Beitrag (c)
ist der Gewinn durch Hinzunahme der Synapse
`(y - (u - c))² - (y - u)²`. Dieser Gewinn lässt einen übergroßen Beitrag
noch positiv erscheinen, solange er näher am Ziel liegt als die
vollständige Entfernung. Für die Gewichtsänderung verwenden wir daher
die lokale Ableitung des negativen quadratischen Fehlers bei Skalierung
von (c), also `e = 2c(y - u)`. Sie ergibt sich aus dem Gewinn durch
Subtraktion von (c^2). Die Rechnung hält (y) und (u-c) fest.

Bei festem Gewicht sammeln wir pro Fenster den Mittelwert (m) von (e).
Das normierte Gewicht (w) bewegt sich dann um den Anteil
`η min(1, |m|)` seiner verbleibenden Distanz zur Obergrenze für
(m>0) oder zur Untergrenze für (m<0).

- `neutral` beweist exakte Erhaltung für (m=0). Das impliziert keine
  erwartete Driftfreiheit bei verrauschten Fenstern. Schon gleich
  wahrscheinliche Fenstermittel (+m) und (-m) ergeben eine erwartete
  Änderung von `η min(1, |m|)(1 - 2w)/2`.
- `invariant` gilt für beliebige Evidenzfolgen durch wiederholte
  Anwendung auf das Intervall `[0, 1]`. `strengthens` und `weakens`
  erlauben die Erholung von beiden Grenzen bei passend gerichteter
  Evidenz. Für echte Stille mit (c=0) ergibt die Regel selbst keine
  Evidenz. Die Versuchssynapse hat deshalb eine positive
  Mindeststärke.
- `balanced_background` zeigt, dass sich bei paarweise gegensätzlichen
  Beobachtungsresiduen der lineare Term aufhebt. Der verbleibende
  quadratische Fehler liefert gerichtete Evidenz zur Abschwächung.
- Ein Gewicht ist der einzige persistente Lernparameter. Für die
  Auswertung braucht die Regel zusätzlich eine bis (y) verfügbare
  Spur von (u,c) und eine Fenstersumme. Zustandsminimalität bleibt offen.
- Die Gewichtsschranke gilt in jeder endlichen Verschaltung
  komponentenweise. Membran- oder Aktivitätsstabilität eines
  rekurrenten Netzes erfordert zusätzlich Bedingungen an
  Eingänge, Leck und Rückkopplung.

## Lauf und Kriterien

Die Werte sind dimensionslos. Der Basiswert ist null. Die Stärke
`0,125 + 0,75w` begrenzt den Beitrag für Eingänge ±1, lässt
aber am kleinsten Gewicht noch eine messbare Wirkung zu. Beobachtungen
±0,5 ergeben bei passender Zuordnung das Gleichgewicht `w = 0,5`.
Die Rate `η = 1/4` hält jeden Schritt unter einem Viertel der
verbleibenden Distanz zur gewählten Grenze. Bei der durchmischten
Kontrolle ist die Rate mindestens (1/128), solange die Mindeststärke
(1/8) gilt. Tausendvierundzwanzig Fenster reichen damit rechnerisch
für den Abstand 0,001 zur Untergrenze. Der erste Lauf mit
512 Fenstern dort verfehlte diese Toleranz mit `w = 0,001057`.
Die Toleranz blieb für den verlängerten Lauf gleich.

Das Skript prüft pro Fenster die Gewichtsgrenzen und die erwartete
Änderungsrichtung. Alle Endwerte müssen bis auf 0,001 mit dem
angegebenen Ziel übereinstimmen. Aufruf aus `NERVA_Math` über
`python3 research/experiments/intrinsic_synapse.py`.

| Kontrolle | Fenster | Start | Ziel | Gemessen |
| --- | ---: | ---: | ---: | ---: |
| Ausgeglichene Evidenz | 512 | 0,5 | 0,5 | 0,500000 |
| Assoziation ab Untergrenze | 512 | 0 | 0,5 | 0,500000 |
| Assoziation ab Obergrenze | 512 | 1 | 0,5 | 0,500000 |
| Vollständig durchmischte Beobachtungen | 1024 | 0,5 | 0 | 0,000019 |
| Erneute Assoziation | 512 | 0,000019 | 0,5 | 0,500000 |

In E-9 ist (y) eine feste Versuchsbeobachtung. Die nächste Stufe
muss zeigen, ob ein Neuron einen geeigneten späteren Messwert selbst
gewinnen kann. Wenn der eigene Kontakt die spätere Beobachtung
verursacht, kann er seine eigene Evidenz erzeugen. Eine
Zwei-Neuronen-Prüfung braucht deshalb eine verzögerte Zuordnung samt
zeitlich vertauschter und eingefrorener Kontrolle.

## Referenzen für Langzeitbeobachtung

[Debian-Entwicklung](../../../NERVA_Modell/research/intrinsic/DEBIAN-ENTWICKLUNG.md)
verwendet fortgesetzte Zustände und eingefrorene Kontrollen. In
[H279](../../../NERVA_Modell/research/intrinsic/H279-results.md)
gingen beim eingefrorenen Beobachter zwei passende
Motorentscheidungen gegenüber H278 verloren. Für spätere Vergleiche
sind damit sowohl die wirksame Handlung als auch die Vorhersage im
eingefrorenen Vergleich zu messen. E-9 enthält keinen neuen VM-Lauf.
