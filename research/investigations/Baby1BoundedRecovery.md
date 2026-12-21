# Begrenzte Erkundung nach Verlust einer Tastenwirkung

Der Versuchsregler sitzt zwischen dem nativen Vorschlag
und der physischen HID-Ausgabe. Sein Zustand besteht aus
der zuletzt mit beobachteter Wirkung ausgeführten Taste
und einer Zahl aufeinanderfolgender Fehlschläge.
[Implementierung und Live-Versuch](https://github.com/SirGator/NERVA_Modell/blob/2b9b3f6/research/action_effect/debian_goal_choice/adaptive_layout_recovery_live/README.md)

## Aussagen des Lean-Modells

- Nach einem beobachteten Erfolg und vier unmittelbar folgenden
  Fehlschlägen derselben Taste wählt der nächste erneute Vorschlag
  dieser Taste die Gegentaste. Warten wird unverändert ausgeführt.
- Der Test verbraucht die Freigabe. Bleibt auch der Test ohne
  beobachtete Wirkung, kann der Regler bis zu einer neuen
  Wirkungsbeobachtung keinen weiteren Vorschlag ändern.
- Ein beobachteter Erfolg bindet die Freigabe an die tatsächlich
  ausgeführte Taste. Aus einem neutralen Startzustand ist die
  Zahl erzwungener Tests durch die Zahl positiver
  Rückmeldungen nach oben beschränkt.

Die Sätze gelten für beliebige Folgen der zwei Tasten und
Warteentscheidungen. Die Übergangsfunktion verwendet den
beobachteten Effekt. Eine optisch wirksame Aktion kann fehlen
oder falsch registriert werden. Die Aussage über das Budget
setzt keine fehlerfreie Erfassung voraus, die Aussage über
das konkrete Auslösen nach vier Fehlschlägen bezieht sich auf
die registrierten Rückmeldungen. Der Beweis bestimmt weder
die Wirksamkeit der Gegentaste noch die Wahl, die der
native Host nach einem Test lernt.
[Zustandsübergänge und Beweise](../lean/Research/ActionChoice/BoundedRecovery.lean)

## Abgleich mit den Gastprotokollen

Der Lean-Replay erhält pro Gelegenheit den Vorschlag, die
physisch quittierte Ausgabe und das Vorliegen einer nativen
Wirkungsbeobachtung. Er prüft die Ausgabe vor Anwendung der
Rückmeldung. Für die beiden Reglerarme wurden je 48
Entscheidungen und je ein Eingriff reproduziert. Das prüft
die Konformität der aufgezeichneten Abläufe mit dem
Zustandsmodell.

```sh
lake build Research.ActionChoice
lake env lean -DwarningAsError=true research/validation/CheckBoundedRecovery.lean
python3 -B research/validation/replay_bounded_recovery.py \
  ../NERVA_Modell/research/action_effect/debian_goal_choice/adaptive_layout_recovery_live/results/observations.json.gz
```
