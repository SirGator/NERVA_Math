# E-14 · Fortlaufendes Lernen unter Debian 13

[Stufe 5](E-13-tissue-specialization.md) · [Versuchscode](debian_continuity.py) ·
[VM-Start](run_debian_continuity.py)

## Umfang

Die zwanzig Neuronen aus E-13 laufen als reduzierter
Forschungsversuch in einem eigenständigen Debian-13-Gast. Der
Gast verwendet die vorhandene Projekt-ISO und einen frischen
Arbeitsspeicherzustand. Seine Netzwerkschnittstelle bleibt aus.
Die optische Debian-Entwicklungslinie und die H-Checkpoints
dienen als getrennte historische Referenz. In E-14 kommen die
Reize aus einem festgelegten numerischen Lehrplan. Das
Experiment beobachtet die Lernregel über mehrere fortlaufende
Lernphasen, eine Ruhephase und einen Prozessneustart.
Die Ruhephase stützt sich auf `neutral` aus
[E-9](../lean/Research/LocalDynamics/IntrinsicSynapse.lean).
Die rekonstruierte Referenz bei unterbrochenem Rücklauf folgt aus
`sample_at_window_after_unsilenced_tick` aus
[E-13](../lean/Research/LocalDynamics/TissueSpecialization.lean).

## Vorab festgelegte Prüfung

Ein Lernfenster enthält die sechs vollständigen Zweiermuster.
Jede Präsentation dauert neun Takte. Prüfungen erfolgen wie in
E-13 mit aktivem Rücklauf und eingefrorenen Gewichten, in einer
Kopie des aktuellen Zustands. Beide Rollen müssen für einen
gemeinsamen Treffer stimmen.

1. **Erwerb und Fortsetzung.** Nach 4096 Fenstern muss der
   Gast 10/10 ungezeigte Hinweisgruppen korrekt zuordnen. In
   vier weiteren Blöcken zu 4096 Fenstern muss die Zuordnung
   bei 10/10 bleiben.
2. **Prozessneustart.** Nach dem zweiten Fortsetzungsblock wird
   der Zustand beider Gewebe einschließlich Gewichten,
   Membranpotenzialen und Relaiszuständen gespeichert. Ein
   frischer Gastprozess soll nach zwei weiteren Blöcken
   exakt denselben serialisierten Zustand erreichen wie
   der durchgehend laufende Vergleich. Ein zweiter, frisch
   gestarteter Debian-Gast soll den exportierten Zwischenstand
   mit identischer Prüfsumme fortsetzen und dieselbe
   Endprüfsumme melden. Beide Fortsetzungen beginnen an
   einer Blockgrenze mit derselben Reizfolge und Zuordnung
   der Messfenster.
3. **Ruhephase.** 65.536 stille Takte sollen die Gewichte exakt
   erhalten und die Membranen zur Ruhe bringen. Die Zuordnung
   muss beim anschließenden Test bei 10/10 bleiben.
4. **Rollenwechsel und Rückkehr.** 4096 Fenster mit vertauschten
   Messzeitpunkten müssen die neue Zuordnung auf 10/10 bringen.
   Die eingefrorene Kontrolle muss dieselbe Reizfolge erhalten
   und die alte Zuordnung behalten. Nach 4096 weiteren Fenstern
   mit den ursprünglichen Messzeitpunkten muss das plastische
   Modell seine ursprüngliche Zuordnung wieder auf 10/10 bringen.
5. **Ausfall der Referenzmessung.** Wenn der Rücklauf während
   4096 weiterer Fenster auch im gewählten Messtakt aktiv
   bleibt, erwarten wir Fehler in mindestens einem Prüfmuster.
   Eine parallel fortgesetzte Kontrolle mit der üblichen
   Unterbrechung muss bei 10/10 bleiben. Nach Wiederherstellung
   der Unterbrechung muss sich dieselbe fortgesetzte Schaltung
   binnen 4096 Fenstern auf 10/10 erholen.

## Messung

Debian GNU/Linux 13 mit Kernel `6.12.117+deb13-amd64`
lief unter QEMU mit TCG. Die fortlaufende Versuchslinie
umfasste 36.864 Lernfenster und 2.056.192 simulierte Takte
einschließlich der Ruhephase. Die parallelen Kontrollarme
und Prüfungen laufen auf Zustandskopien und sind in dieser
Taktzahl nicht enthalten. Zwei unabhängig gestartete
vollständige Läufe lieferten identische Messwerte und
Checkpoint-Prüfsummen. Die eigentliche Messung im Gast
dauerte rund 99 bzw. 116 Sekunden.

| Prüfung | Gemeinsame Treffer aus zehn Mustern |
| --- | ---: |
| Erwerb und alle vier Fortsetzungsblöcke | 10 je Messung |
| Nach 65.536 stillen Takten | 10 |
| Nach Vertauschen der Messfenster | 10 |
| Nach Vertauschen bei eingefrorenen Gewichten, in neuer Zuordnung | 1 |
| Rückkehr zur ursprünglichen Zuordnung | 10 |
| Ausfall der Referenzmessung | 7 |
| Fortgesetzte Kontrolle mit intakter Referenzmessung | 10 |
| Nach Wiederherstellung der Referenzmessung | 10 |

Beim Ausfall der Referenzmessung verlor das früh messende
Gewebe drei Treffer. Das später messende Gewebe behielt
alle zehn. In dieser Schaltung schließt die Refraktärzeit
einen Relaisimpuls unmittelbar nach dem ersten Relaisimpuls
aus. In der Ruhephase sanken die Membranpotenziale auf null.
Die Gewichte blieben exakt erhalten.

Nach dem Prozessneustart waren die fortgesetzten Checkpoints
byteidentisch. Der frisch gestartete Debian-Gast bestätigte
die Prüfsumme des eingelesenen Zwischenstands und erreichte
nach 8192 Fenstern dieselbe Endprüfsumme wie der durchgehende Lauf.

## Reproduktion

Aufruf aus `NERVA_Math` mit zwei neuen Ausgabeordnern.
Der Launcher verwendet bei fehlendem KVM die CPU-Emulation
von QEMU. Das Basissystem und die ISO bleiben schreibgeschützt.
Der Zwischenstand wird über die serielle Konsole exportiert
und nach Hashprüfung gespeichert. Der zweite Gast erhält
diese Datei über sein eigenes Initramfs.

```bash
python3 -B research/experiments/run_debian_continuity.py --output /tmp/nerva-e14
python3 -B research/experiments/run_debian_continuity.py --output /tmp/nerva-e14-resumed --checkpoint /tmp/nerva-e14/midpoint.json
```

In den beiden `result.json` müssen `continued_sha256` und
im ersten bzw. zweiten Lauf `midpoint_sha256` und
`started_from_sha256` übereinstimmen.

## Historische Referenz und Geltungsbereich

Die archivierte [Debian-Entwicklungslinie](../../../NERVA_Modell/research/intrinsic/DEBIAN-ENTWICKLUNG.md)
benutzt sichtbare Desktopaufgaben und einen nativen
H275-Beobachter. Dessen Offline-Nachlauf reproduzierte
in drei fortgesetzten Übergängen 51 aufgezeichnete
Sensorfenster und die vollständigen End-Checkpoints
byteidentisch. Die beiden historischen Manifeste wurden
gegen Beobachter und Checkpoint bei Takt 36.016 bzw.
36.528 geprüft. Der historische Nachlauf liest archivierte
Bilddaten. E-14 verwendet die lokale Lernregel in einem
numerischen Lehrplan und prüft keine Desktopaufgaben.
Für einen Einsatz im nativen Beobachter fehlen weiterhin
der Anschluss an dessen Ein- und Ausgabeprotokoll sowie
eine Referenzmessung, die ohne die externe Unterbrechung
des Rücklaufs auskommt.
