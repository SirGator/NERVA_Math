# E-10 · Zeitliche Assoziation mit zwei Neuronen

[Stufe 1](E-9-intrinsic-synapse.md) · [Versuchscode](delayed_synapse.py)

## Modell

Das erste Neuron ist ein diskreter Schwellenwertgeber mit Leck und
Rücksetzung. Ein Einheitsimpuls erzeugt einen Spike `xₜ = 1`. Das zweite
Neuron ist als linearer unterschwelliger Integrator ohne Rücksetzung
modelliert. Sein Membranpotenzial ist

```text
vₜ = α vₜ₋₁ + cₜ + qₜ
cₜ = (1/8 + 3w/4) xₜ
uₜ = vₜ − α vₜ₋₁
yₜ₊₁ = vₜ₊₁ − α vₜ − cₜ₊₁
eₜ = 2 cₜ (yₜ₊₁ − uₜ)
```

Der verbleibende Eingang `qₜ` ist ein äußerer Reiz in dieser Versuchsstufe.
Die Lernregel bekommt nur Potenziale und den Beitrag ihres eigenen
Kontakts. Die lineare Gleichung gibt `yₜ₊₁ = qₜ₊₁`. Dadurch zählen
weder das Nachwirken des eigenen Beitrags im Membranpotenzial noch
sein erneutes Eintreffen im Folgetakt als Bestätigung. Der aktuelle
Prädiktor `uₜ` ist der neue Potenzialanteil nach Abzug des Lecks.
Das Gewicht bleibt im Fenster konstant, damit jeder Beitrag dem
tatsächlich verwendeten Gewicht zugeordnet wird.

## Versuch und vorab festgelegte Kriterien

Ein Fenster enthält vier Takte. Der Cue kommt im ersten Takt, der zweite
Eingang liefert einen Reiz der Stärke 1/2 im zweiten Takt (passend) oder
im dritten Takt (verschoben). Die Eingangsreihen haben dieselben
Pulszahlen und Amplituden. Der vierte Takt bleibt still. Das Gewicht
wird aus den drei aufeinanderfolgenden Taktpaaren aktualisiert. Der
letzte Takt eines Fensters trägt als stiller Ausgangstakt Evidenz null.
Der Membranzustand läuft über Fenstergrenzen weiter. Der Leckfaktor
beträgt 3/4. Die Lernrate beträgt 1/4 in den plastischen Läufen und
null in der eingefrorenen Kontrolle. Die drei vom gleichen Gewicht
gestarteten Vergleichsläufe erhalten je 3072 Fenster.

- In gepaarten Fenstern soll `w` aus beiden Grenzen sowie aus dem
  gemeinsamen Startwert 1/4 bis auf 0,001 an 1/2 heranlaufen. Jeder
  Schritt bleibt auf derselben Seite des Gleichgewichts oder trifft es.
- Bei verschobenem Reiz soll `w` aus 1/4 bis auf 0,001 an die
  Untergrenze heranlaufen. Nach Rückkehr zur passenden Verzögerung
  soll das Gewicht im selben Modellzustand wieder 1/2 erreichen.
  Das eingefrorene Modell bleibt trotz passender Verzögerung bei 1/4.
- In einer Auswertung ohne Gewichtsänderung mit zusätzlichen Leertakten
  zwischen den Cues soll die gepaart trainierte Synapse den direkten
  Reiz im nächsten Takt genauer vorhersagen als die eingefrorene
  Kontrolle. Die eingefrorene Kontrolle soll auf demselben Prüfstrom
  genauer sein als die zeitversetzt trainierte Synapse. Ein Leerfenster
  mit ausgelassenem Cue und Reiz muss eine Vorhersage von null ergeben.
  Bei einem nach dem Training allein präsentierten Cue muss das Modell
  den verzögerten Reiz weiterhin mit einem Wert nahe 1/2 vorhersagen,
  obwohl der gemessene Reiz im Folgetakt ausbleibt.
- Bei zwei aufeinanderfolgenden Spikes ohne direkten Reiz muss die
  korrigierte Evidenz negativ sein. Dieselben Potenziale mit dem rohen
  Folgepotenzial als Ziel müssen positive Evidenz ergeben. Das Gewicht
  wird für diese Diagnose nicht verändert.

Die Laufzeiten folgen aus der Regel. Im gepaarten Fenster zieht jeder
Schritt den Gewichtsfehler um mindestens den Anteil 1/128 zusammen.
1024 Fenster reichen aus einer maximalen Abweichung von 1/2 für die
geforderte Genauigkeit. Im verschobenen Fenster schrumpft das Gewicht
um mindestens den Anteil 1/384 pro Fenster. 3072 Fenster reichen aus
einem Startwert von 1/4 für dieselbe Genauigkeit. Die Werte folgen aus
der Mindeststärke 1/8, der Lernrate 1/4 und drei Taktpaaren je Fenster.

## Lean und Messung

[Lean-Modul](../lean/Research/LocalDynamics/TemporalAssociation.lean).
`observation_eq_drive` beweist die lokale Rekonstruktion des
Folgereizes. `one_pulse_window` ergibt die Evidenz des Vier-Takt-Fensters
für einen beliebigen anfänglichen Membranzustand.
`matched_window_contraction` und `shifted_window_contraction`
beweisen die verwendeten Schranken. `frozen_weight` und
`burst_control` entsprechen den beiden Zusatzkontrollen.

Aufruf aus `NERVA_Math` über `python3 -B research/experiments/delayed_synapse.py`.

| Trainingsverlauf | Fenster | Startgewicht | Endgewicht |
| --- | ---: | ---: | ---: |
| Gepaart ab Untergrenze | 1024 | 0 | 0,500000 |
| Gepaart ab Obergrenze | 1024 | 1 | 0,500000 |
| Gepaart | 3072 | 0,25 | 0,500000 |
| Verschoben | 3072 | 0,25 | 0,000018 |
| Eingefroren | 3072 | 0,25 | 0,250000 |
| Nach Verschiebung erneut gepaart | 1024 | 0,000018 | 0,500000 |

Im gemeinsamen Prüfstrom betrug der mittlere quadratische Fehler
gerundet 0,000000000 nach gepaartem Training, 0,035156250 bei
eingefrorenem Gewicht und 0,140614794 nach zeitversetztem Training.
Die trainierte Synapse sagte bei allein präsentiertem Cue einen
Folgereiz von 0,500000 voraus. Die lokale Messung eine Periode später
ergab 0. Bei zwei direkt aufeinanderfolgenden Spikes ohne direkten
Reiz war die rohe Evidenz +0,146484375 und die korrigierte Evidenz
−0,195312500.

## Grenzen und Bezug zu NERVA

Die Lösung setzt voraus, dass das Neuron seinen Leckfaktor und den
momentanen Beitrag des betrachteten Kontakts zur Verfügung hat. Bei
einem falsch angesetzten Leckfaktor `α̂` verschiebt sich die Evidenz
um `2 cₜ (α − α̂) (vₜ − vₜ₋₁)`. Die Daten belegen daher auch
keine Robustheit gegen einen ungenauen Leckfaktor. Das lineare Modell
hat weder einen postsynaptischen Reset noch rekurrente Wege. Ein
eigener Impuls, der später über andere Kontakte zurückkehrt, kann
weiterhin im gemessenen Rest erscheinen. Die im Versuch gelernte
Verzögerung ist vorgegeben. Lernen über verschiedene Verzögerungen,
die Wahl relevanter Signale und gleichzeitige Erregung und Hemmung
bleiben offen.

Der [zweite Debian-Lernblock](../../../NERVA_Modell/research/intrinsic/DEBIAN-ZWEITER-LERNBLOCK.md)
liefert eine Referenz für vertauschte Paarungen und eingefrorene
Kontrollen. [H278](../../../NERVA_Modell/research/intrinsic/H278-results.md)
zeigt, warum Rückmeldung allein kein Gütesignal ist. Sichtbare
Folgen verstärkten dort auch falsche Ausgaben.
[H279](../../../NERVA_Modell/research/intrinsic/H279-results.md)
beendete einen aufgezeichneten Vergleich bei der ersten abweichenden
künftigen Handlung. Vierzehn lokale Unit-Tests zu H208, H278 und H279
bestanden anhand gespeicherter Testfälle. Es gab keinen neuen
Debian-Lauf und keinen vollständigen H279-Replay.
