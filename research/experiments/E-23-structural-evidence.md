# E-23 · Strukturelle Entwicklung aus bestätigter Evidenz

[E-22](E-22-functional-inhibition.md) ·
[Rust-Versuch](../../../NERVA/examples/structural_evidence.rs)

## Modell

Der Kandidatenraum enthält zwei gerichtete Kontakte zu
derselben Ausgabezelle. Vor jeder Prüfung verzweigen wir den
aktuellen Graphen. Ein Arm enthält den zu prüfenden Kontakt,
der andere lässt ihn weg. Beide durchlaufen dieselben
externen Eingänge im nativen Ereigniskern. Die Sollentscheidung
ist Teil des Versuchsaufbaus.

Eine Probe zählt nur bei tatsächlich eingetroffenem Signal
über den Kandidaten und verfügbarer Sollentscheidung.
Ein fehlender Kontakt wird nach drei aufeinanderfolgenden
Proben aufgebaut, in denen der Arm mit Kontakt die Aufgabe
löst und der Arm ohne Kontakt scheitert. Ein vorhandener
Kontakt wird nach drei aufeinanderfolgenden Proben entfernt,
in denen beide Arme die Aufgabe lösen. Fehlende, inaktive
oder anderslautende Proben beenden die kurze Bestätigung und
lassen den Graphen unverändert. Nach einem strukturellen
Eingriff werden Bestätigungen für diesen Zielvergleich
verworfen. Die nächste Prüfung verzweigt den geänderten Graphen.

## Vorab festgelegte Kontrollen

- Ein fehlender Kontakt soll erst nach drei bestätigten
  Nutzennachweisen entstehen. Ein vorhandener, später selten
  benötigter Kontakt soll 65.536 inaktive Proben überstehen.
  Zwei Tests auf Entbehrlichkeit vor der Pause dürfen beim
  ersten erneuten Test keinen Rückbau auslösen.
- Wenn ein äußerer Eingang die korrekte Ausgabe wiederholt
  auch ohne aktiven Kontakt erzeugt, soll der Kontakt nach
  drei gültigen Vergleichen wegfallen. Nach erneut bestätigtem
  Nutzen soll er wieder entstehen können.
- Zwei redundante Kontakte sollen jeweils einzeln entbehrlich
  erscheinen. Der gemeinsame Schnitt soll die Ausgabe
  verlieren. Bei aufeinanderfolgender Prüfung soll der erste
  Kontakt ausgebaut werden und der zweite erhalten bleiben,
  weil der Vergleich nach dem ersten Schnitt seinen Nutzen
  erkennt.

## Ergebnis

| Probe | Beobachtung |
| --- | --- |
| Fehlender Kontakt, dreimal nachgewiesener Nutzen | Aufbau bei der dritten gültigen Probe |
| Vorhandener Kontakt nach zwei Entbehrlichkeitsproben und 65.536 inaktiven Fenstern | Kontakt erhalten und beim seltenen Reiz erneut wirksam |
| Vorhandener Kontakt, dreimal bestätigte Entbehrlichkeit | Rückbau bei der dritten gültigen Probe |
| Nach Rückbau erneut dreimal benötigter Kontakt | Kontakt wieder aufgebaut |
| Zwei redundante Kontakte, jeder einzeln entfernt | Jeweils korrekte Ausgabe |
| Beide redundanten Kontakte zusammen entfernt | Erforderliche Ausgabe fällt aus |
| Nach dem ersten Rückbau den zweiten erneut prüfen | Der zweite Kontakt bleibt erhalten |

[Lean](../lean/Research/LocalDynamics/StructuralEvidence.lean)
beweist den Erhalt bei fehlenden Proben und die Freigabe
nach drei Bestätigungen. Ein elementares Modell mit zwei
redundanten Pfaden zeigt den Unterschied zwischen einzeln
zulässigen Schnitten und ihrem gemeinsamen Effekt.

Der Rust-Versuch speichert die tatsächlich geänderte
Verschaltung im Graphen. Jede Probe startet mit frischem
Membranzustand und benutzt den kontrollierten Sollwert.
Der Kandidatenraum ist vorgegeben. Geprüfte Entbehrlichkeit
gilt für die beobachteten Situationen. Ein Kontakt könnte
in einer ungetesteten Situation weiterhin gebraucht werden.
Die erhaltene Verbindung nach Ruhe belegt Schutz vor
Rückbau ohne Probe und keine allgemeine Garantie für
seltene Funktionen.

Vom gemeinsamen Projektordner aus.

```bash
cargo run --offline --manifest-path NERVA/Cargo.toml --example structural_evidence
python3 -B NERVA_Math/research/experiments/run_debian_continuity.py --native-evidence NERVA/target/debug/examples/structural_evidence --output /tmp/nerva-e23
```
