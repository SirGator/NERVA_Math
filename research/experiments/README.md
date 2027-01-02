# Experimente

Ein Experiment prüft eine **formale Aussage** an der Implementierung. Es ist
das Gegenstück zur Lean-Arbeit und der Ort, an dem die Übertragbarkeit von
Ergebnissen auf NERVA tatsächlich entschieden wird (SPEC §12).

## Grundregeln

1. **Kein Experiment ohne formale Aussage.** Jedes Experiment beginnt mit einem
   Verweis auf einen Lean-Satz (`../proofs/`). Ein Experiment, das keine
   Aussage prüft, ist ein Tuning-Vorgang und gehört nicht hierher.
2. **Keine Parameteroptimierung ohne Begründung.** Die Parameter eines
   Experiments werden entweder aus der formalen Aussage übernommen oder aus
   einem anderen, benannten Grund gewählt (SPEC §8).
3. **Erfolgskriterien vorab festlegen.** Das Kriterium wird vor der Messung
   formuliert und nicht an das beobachtete Ergebnis angepaßt (SPEC §8).
4. **Der Meilenstein ist der Auftrag.** Solange kein Rust-Experiment zu
   `Research.Tam.milestone_two_association` / `soft_milestone` vorliegt, ist
   die Übertragbarkeit des Meilensteins auf NERVA **eine Vermutung, keine
   Tatsache**.

## Protokollvorlage

Jedes Experiment erhält eine ID `E-##` und diese Abschnitte:

| Abschnitt | Inhalt |
|---|---|
| Fragestellung | welche formale Aussage wird geprüft? |
| Lean-Bezug | Modul, Satzname, verwendete Annahmen |
| Versuchsaufbau | Meßgrößen, Reizfolgen, Dauer |
| Parameter | Werte und Begründung |
| Kriterium | die im Voraus festgelegte Entscheidungsschwelle |
| Ergebnis | Messwerte |
| Interpretation | bestätigt, widerlegt, oder unentschieden |
| Grenzen | was der Versuch *nicht* zeigt |

## Stand

| ID | Experiment | Lean-Bezug | Status |
|---|---|---|---|
| E-1 | Zwei Assoziationen nacheinander erwerben und gemeinsam abrufen | `Research.Tam.soft_milestone`, `Research.Tam.milestone_joint` | **offen** |
| E-2 | Selektivität: keine Kreuzrede zwischen den Kanälen | `Research.Tam.milestone_two_association` (`Selectivity`) | **offen** |
| E-3 | Erhaltung unter der Bedingung `rho · peak ≥ theta` | `Research.Tam.run_ab_wA_lt`, `Research.Tam.run_ab_wA_ge` | **offen** |
| E-4 | Verhalten bei `rho · peak < theta` (erwartetes Scheitern der Erhaltung) | `Research.Tam.run_ab_wA_lt` | **offen** |
| E-5 | Stabilität über lange Reizfolgen | `Research.Tam.soft_stability` | **offen** |
| E-6 | Erhaltungshorizont: ab wie vielen B-Erfahrungen ist A vergessen? | `Research.Tam.retention_horizon`, `Research.Tam.tam_no_durable_retention_A` | **offen** |
| E-7 | Kanalkopplung: reagiert `wA` auf `wB`? | `Research.Tam.milestone_update_coupled`, `Research.Tam.updateA_strict` | **offen** |
| E-8 | Kanalunabhängigkeit der Lernprozesse | `Research.Tam.milestone_channel_dependent` | **offen** |

E-1 bis E-5 sind der experimentelle Kern des Meilensteins. Sie sind in
[`../ROADMAP.md`](../ROADMAP.md) unter M3.3 verortet.

E-6 bis E-8 sind die **Gegenexperimente** zu den negativen Ergebnissen aus
`LR-0011` und `LR-0012`. Sie prüfen nicht, ob der Meilenstein gelingt, sondern
ob die im Modell bewiesenen *Grenzen* in der Implementierung auftreten:

* **E-6** prüft die *Vorhersage* des Modells: der Erhaltungshorizont ist
  keine Eigenschaft des Modells allein, sondern eine Funktion der Parameter
  (`theta`, `rho`, `peak`, `eta`, `d`). Misst man in der Bibliothek einen
  deutlich längeren Horizont, stimmt die Modellabbildung nicht.
* **E-7** und **E-8** prüfen, ob die Kopplung über den postsynaptischen Antrieb
  in der Bibliothek messbar ist. Ein *negatives* Ergebnis (keine meßbare
  Kopplung) wäre ein Hinweis darauf, dass die Modellabbildung zu grob ist;
  ein *positives* bestätigt, dass `ChannelIndependence` in NERVA praktisch
  nicht erfüllt ist — mit allen Konsequenzen für G3 und G5.

> **Vorrang.** E-1 bis E-3 haben Vorrang vor E-6 bis E-8: Solange nicht
> einmal die Grundübertragbarkeit des Meilensteins geprüft ist, sagen
> Experimente zu seinen Grenzen wenig aus.

## Vorbereitete Rust-Bezugspunkte

Die folgenden Stellen der Bibliothek sind die naheliegenden
Messpunkte. Sie sind **nicht** validiert — die Angabe ersetzt kein Experiment.

| Beobachtung | naheliegende Stelle |
|---|---|
| Gewichtsentwicklung je Kanal | `learning/` (Gewichtsspeicher) |
| Lerndruck je Kanal | `learning/bounds.rs` |
| Homöostatische Begrenzung | `homeostasis.rs` |
| Konkurrenz um Budget | `competition.rs` |
| Spurabfall | `decay.rs` |
| STDP-Kopplung | `pair_stdp.rs` |

Die Rust-Bibliothek liegt in `main/NERVA/` (Git-Stand `455a1e4`).

[E-9 · Plastizität einer einzelnen Synapse](E-9-intrinsic-synapse.md) prüft lokale Evidenz, Gewichtsgrenzen und Erholung im reduzierten Modell.

[E-10 · Zeitliche Assoziation mit zwei Neuronen](E-10-delayed-synapse.md) prüft verzögerte lokale Evidenz gegen zeitversetzte und eingefrorene Kontrollen.

[E-11 · Erregung, Hemmung und Rückkehr eines Eigenimpulses](E-11-relay-feedback.md) prüft drei Neuronen sowie die lokale Mehrdeutigkeit rekurrenter Evidenz.

[E-12 · Überlagerte Hinweise in einem Netz aus zwölf Neuronen](E-12-overlapping-cues.md) prüft die Trennung gleichzeitig aktiver Hinweise und ihre Identifizierbarkeit.

[E-13 · Zeitliche Spezialisierung zweier Gewebe](E-13-tissue-specialization.md) prüft getrennte zeitliche Funktionen, gekoppelte Gewichte und reversiblen Rollentausch.

[E-14 · Fortlaufendes Lernen unter Debian 13](E-14-debian-continuity.md) prüft Langzeitfortsetzung und Wiederanlauf in einem isolierten Gast.

[E-15 · Lokale Evidenz im nativen Ereigniskern](E-15-native-evidence.md) prüft explizite Quellmarkierungen, physische Schnitte und die native Gewichtsfolge.

[E-16 · Kontaktmessung im H275-Beobachter](E-16-h275-telemetry.md) prüft Nachlaufparität und Verfügbarkeit einer lokalen visuellen Referenz.

[E-17 · Vorhersage im festen H275-Nachlauf](E-17-h275-shadow-learning.md) prüft chronologisch getrenntes Lernen und lokale Schwellenänderungen.

[E-18 · Vorhersage und Übertragung getrennt](E-18-h275-prediction-channel.md) prüft einen getrennten Informationskoeffizienten im H275-Nachlauf.

[E-19 · Selektive Konsolidierung](E-19-selective-consolidation.md) prüft den Schutz vor Ausreißern sowie den Preis strenger Bestätigung.

[E-20 · Abklingende Bestätigung](E-20-decaying-confirmation.md) prüft den Erhalt kurzer Evidenzspuren über Messlücken.

[E-21 · Äußere Korrektur bei eigener Rückkopplung](E-21-external-validation.md) prüft unabhängig variierte Reize und Handlungen.

[E-22 · Funktionale Hemmung bei gleicher Ausgabeaktivität](E-22-functional-inhibition.md) vergleicht gezielte und gleichmäßige Hemmung im nativen Ereigniskern.

[E-23 · Strukturelle Entwicklung aus bestätigter Evidenz](E-23-structural-evidence.md) prüft Aufbau, Rückbau und den Erhalt redundanter Pfade.

[E-24 · Hemmwege nach Schwellenabstand auswählen](E-24-learned-inhibition-margin.md) prüft erworbene Hemmwege unter Störungen.

[E-25 · Hemmstärken aus lokalen Potenzialen lernen](E-25-inhibitory-gain.md) prüft reversible Anpassung und die Verwechslung einer Störquelle mit ihrer Kopie.

[E-26 · Eine Lernreferenz aus dem späteren Sensorsignal](E-26-delayed-sensor.md) prüft die Korrektur der eigenen Rückwirkung und das Umlernen nach einem Spurwechsel.

[E-27 · Den Zeitpunkt der sensorischen Rückmeldung lernen](E-27-delay-identification.md) prüft, wann sich äußere Laufzeiten eindeutig aus lokalen Beobachtungen bestimmen lassen.

[E-28 · Laufzeiten aus einer abklingenden Spur](E-28-decaying-trace.md) vergleicht eine 8-Bit-Spur mit einem Drei-Bit-Register bei wechselnden Laufzeiten und Ruhephasen.

[E-29 · Fehlertoleranz beim Lernen der Laufzeit](E-29-delay-tolerance.md) prüft die Grenze für falsche und fehlende Referenzen sowie die Verwechslung eines Laufzeitwechsels mit Sensorfehlern.

[E-30 · Zeitliche Konsistenz vor der Konsolidierung](E-30-delay-consistency.md) prüft, wann lokale Widersprüche eine Übernahme verhindern und welchen Preis das beim Umlernen hat.

[E-31 · Aktive Informationsgewinnung durch Prüfimpulse](E-31-active-information.md) prüft die Auswahl eigener Impulse aus widersprüchlichen Vorhersagen und die Trennung von äußerer Wirkung und eigenem Echo.

[E-32 · Aktive Auswahl im Netz und beim Tokenlernen](E-32-active-scaling.md) prüft die Portauswahl bis 262.144 Sensoren und die Präfixauswahl beim Zeichenlernen bis 32.768 Neuronen pro Modell.

[E-33 · Welche Zeichen sollte ein einzelnes Modell erfragen?](E-33-intrinsic-uncertainty.md) vergleicht die Unsicherheit eines einzelnen Modells mit dem Widerspruch dreier Modelle, Zufall und der Wiederholung derselben Lernziele.

[E-34 · Kontext oder Häufigkeit?](E-34-balanced-context.md) prüft gegensätzliche Zuordnungen bei gleichen Zeichenhäufigkeiten im kleinen Tokenmodell.

[E-35 · Kann das Gewebe eine offene Frage selbst auslösen?](E-35-endogenous-probe.md) prüft in zehn Spiking-Neuronen die lokale Entstehung und Beendigung von Prüfimpulsen, die Unterdrückung eines Echos und das Lernen aus der Antwort.

[E-36 · Wann öffnet ein Widerspruch die eigene Prüfung wieder?](E-36-probe-revision.md) untersucht die gezielte Wiederaufnahme einer Prüfung nach widersprechenden Sensorsignalen und die Korrektur durch eigene Prüfimpulse.

[E-37 · Was verrät die Pause zwischen zwei Handlungen?](E-37-probe-pauses.md) vergleicht eigene Handlungen und selbst erzeugte Pausen bei gleich häufigen Sensorsignalen und prüft die Grenze zwischen direktem und indirektem Rücklauf.

[E-38 · Kann derselbe Kontext seinen Prüfrhythmus wechseln?](E-38-probe-switch.md) prüft rückmeldungsabhängige Hemmverzögerungen, die Bestätigung über mehrere Prüfblöcke und die Erholung nach ausbleibender Rückmeldung.

[E-39 · Lernen im Verbund](E-39-parallel-program.md) verbindet die mathematische Vorauswahl, sechs Lernmodelle, gekoppelte Gewebe, eine Debian-Fortsetzung und die Token-Kontrolle in einer [gemeinsamen Versuchsumgebung](program/README.md).

[E-40 · Ein Netz lernt weiter](E-40-continual.md) führt Kontextbildung, intrinsische Plastizität, Nachprüfung und Motorlernen in einem fortsetzbaren Netz zusammen. Der [Versuchsstart](program/Continual.md) umfasst den Zeichenstrom, echte Prozessneustarts und einen geschlossenen Rundgang.
