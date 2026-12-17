# Fehlende Beobachtung und beobachteter Widerspruch

Beim [kurzen Linksschritt in Blender](https://github.com/SirGator/NERVA_Modell/blob/17aec5599d8d07e62a01fc3cdfe68023444b8983/research/action_effect/active_blender/debian_viewport/parallax/step_transfer/SITE_AUDIT.md) ergab die Rekonstruktion am Feldzentrum (420, 260) in 24 Erwerbsfenstern sechsmal eine Bestätigung für +1 und 18-mal keine lokale Bestätigung. Daraus entsteht eine Frage für die Lernregel. Soll ein Kontakt auch dann an Stärke verlieren, wenn die lokale Beobachtung keine der verfügbaren Alternativen stützt?

## Modell und Beweise

[AbsentEvidence.lean](../lean/Research/ActionChoice/AbsentEvidence.lean) betrachtet einen Kontakt und drei endliche Anzahlen bereits abgeschlossener Aktualisierungen. Es gibt `c` Bestätigungen, `r` zuverlässige Widersprüche und `u` unbekannte Ausgänge. Im binären Verlauf steht ein Impuls der jeweils anderen Alternative für einen Widerspruch. Das setzt voraus, dass die beiden Ergebnisse einander tatsächlich ausschließen. Diese Annahme folgt im Gewebe weder aus gemeinsamem Empfang noch aus bloßem Schweigen.

Bei festen Schritten für Verstärkung `g` und Abschwächung `d` ergeben sich ohne Gewichtsgrenzen zwei Bilanzen.

| Regel | Änderung | Für c = 6, r = 0, u = 18 mit g = 0,030 und d = 0,022 |
|---|---|---:|
| Abzug nur bei beobachtetem Widerspruch | g·c − d·r | +0,180 |
| Abzug bei jeder fehlenden Bestätigung | g·c − d·(r+u) | −0,216 |

- `partition`, `unknown_invariant` und `insert_missing` zählen die drei Fälle und zeigen, dass zusätzliche unbekannte Ausgänge die erste Bilanz auch innerhalb einer Folge unverändert lassen.
- `penalty_gap` liefert die Differenz d·u, hier 0,396. `sign_reversal_iff` charakterisiert den strikten Vorzeichenwechsel durch d·r < g·c < d·(r+u). An einem Rand ist eine Bilanz null.
- `six_eighteen` beweist die Rechnung der Tabelle. Die Zahlen sind ein Modellfall für einen durchgängig beteiligten Kontakt. Die Beobachtung am Feldzentrum belegt keine 24 abgeschlossenen Aktualisierungen jeder zuführenden Synapse.

### Wann zählt ein Ereignis?

Die vorangegangene Beobachtung wird erst bei einer weiteren hinreichend späten Ankunft am selben Kontakt berücksichtigt. `committed_windows` verwendet [ArrivalLearning.eligible_of_spaced](../lean/Research/ActionChoice/ArrivalLearning.lean). Bei n ausreichend weit auseinanderliegenden Ankünften ohne abschließende Sonderverarbeitung können genau n−1 Fenster abgeschlossen sein, mindestens null. Ein ausbleibender Kontakt erzeugt daher auch kein zusätzliches unbekanntes Fenster. Die erste Ankunft eröffnet lediglich eine Beobachtung. Das zum Zeitpunkt der nächsten Ankunft bereits gesendete Paket trägt noch das bisherige Gewicht.

Bei 24 Ankünften mit Abstand 64 ms und Mindestfenster 20 ms ergeben sich 23 abgeschlossene Entscheidungen. Wenn das letzte von sechs positiven und 18 unbekannten Ereignissen offen bleibt, können die abgeschlossenen Anzahlen (5, 0, 18) oder (6, 0, 17) sein. Für beide beweist `one_pending` denselben Vorzeichenunterschied. Bei seltener aktivierten Kontakten sind die tatsächlich abgeschlossenen Anzahlen gesondert zu bestimmen.

### Gegenbeispiel und Grenze

`alternating_both_ready` betrachtet vier abgeschlossene, abwechselnde Bestätigungen zweier Alternativen. Bei Startgewicht 0,005 und Verstärkung 0,030 liegen anschließend beide Wege mit je 0,065 über der Schwelle 0,050, obwohl kein Fenster beide gemeinsam stützt. Ein Abzug von 0,022 je bestätigter Gegenalternative lässt hier beide bei 0,021 unter der Schwelle. Eindeutige Auswahl folgt aus keiner der beiden Rechenregeln.

[ArrivalLearning.same_counts_different_weight](../lean/Research/ActionChoice/ArrivalLearning.lean) zeigt schon bei harter Begrenzung verschiedene Endgewichte für dieselben Anzahlen in verschiedener Reihenfolge. Die native weiche Gewichtsbegrenzung, die lokale Bildung der Bestätigung und die Rückkopplung auf künftige Aktivität liegen außerhalb der additiven Sätze. Aus dem Vorzeichen folgt keine empirische Stabilität oder verbesserte Vorhersage. Eine spätere Prüfung müsste sowohl ausbleibende als auch mehrfach aktive Wege bei vergleichbarem Reiz und Kontaktbudget erfassen.

## Prüfung

```bash
lake build Research.ActionChoice.AbsentEvidence
lake env lean -DwarningAsError=true research/lean/Research/ActionChoice/AbsentEvidence.lean
lake env lean -DwarningAsError=true research/validation/CheckAbsentEvidence.lean
```

[Neun Beispielfälle](../validation/CheckAbsentEvidence.lean) prüfen unter anderem eine einzelne Ankunft, beide offenen letzten Fälle, echte Widersprüche und den Effekt der Reihenfolge bei Begrenzung.
