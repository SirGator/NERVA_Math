# LR-0086 · Lokale Erwartung und nächste Wahl

[Bericht](../investigations/LR-0086.md) · [Lean-Import](../lean/Research/ActionChoice.lean) · [34 Kleinsttests](CheckActionChoice.lean) · [Wissenskarte](../KNOWLEDGE_MAP.md) KM-1633 bis KM-1693

Die elf Module enthalten 82 Sätze, davon 61 in der Wissenskarte.
Die nachstehenden Gruppen nennen alle Sätze einschließlich der
Hilfssätze. Die Aussagen über Erwartung, Adaptation und Strom gelten
für exakte reelle Zahlen. Das Rust-Modell summiert in einfacher
Gleitkommagenauigkeit. Das Vertauschen der Summationsreihenfolge kann
daher selbst bei theoretisch gleichen Summen zu kleinen Abweichungen
führen. Die mathematischen Grenzen ersetzen keine Messung der
Fließkommafehler, der Schwellenabstände oder der Entscheidung im Graphen.

## 1. Verlauf und eigene Erfahrung

[History](../lean/Research/ActionChoice/History.lean) setzt eine
deterministische Wahl und einen festen Übergang voraus. Die vereinfachte
Umwelt ist eine nach Takt und gewählter Aktion indizierte Tabelle.
Für einen Versuch mit tatsächlichem Umweltgedächtnis muss die Tabelle
den relevanten Verlauf wiedergeben oder der Zustand um die Umwelt
erweitert werden. Zufallszustände sind mitzuführen.

| Sätze | Schluss und Messbezug | Grenze |
|---|---|---|
| `observed_path`, `prior_discrepancy` | Schon Gleichheit der Rückmeldungen auf den tatsächlich besuchten Alternativen genügt für denselben Zustand. Bei derselben Initialisierung und Regel erfordert eine veränderte Wahl einen früheren Reizunterschied. | Das ist kein Vergleich zwischen verschiedenen Lernregeln. |
| `hidden_alternative` | Das ungewählte zweite Verhalten kann eine andere Folge haben, während die beobachteten Verläufe gleich bleiben. | Fehlende Exposition ist keine negative Beobachtung. |
| `transient_reversal` | Ein unmittelbares Durchreichen des Bildsignals kann die Reaktion umkehren. | Eine solche Umkehr ist ohne dauerhaftes Lernen möglich. |
| `transfer_requires_state` | Verschiedene Ausgaben nach Übertragung eines Teilzustands in eine fixe Fortsetzung erfordern einen Unterschied im übertragenen Zustand. | Für eine Aussage über Gewichte darf der Neuaufbau keine weiteren Unterschiede mitnehmen. |

Die Fortsetzung auf einem gemeinsamen Reizstrom verwendet
[LR-0085](../lean/Research/Integrated/Continuity.lean). In einem
verzweigten Versuch muss der Zustand vor dem Eingriff einschließlich
der anhängigen Aktionskopie gleich sein. Die Probe antwortet auf die
nächste Entscheidung. Spätere verglichene Entwicklungen können durch
unterschiedliche Rückmeldungen auseinanderlaufen.

## 2. Die Größen an einem Kontakt und einem Motorpol

[Dendrite](../lean/Research/ActionChoice/Dendrite.lean) und
[Current](../lean/Research/ActionChoice/Current.lean) verwenden eine
normierte lokale Eingabe x und den alten Erwartungswert q. Bei Kopie
ist der Anteil des neuen Werts 1/8. Die Fehler werden vor dem Update
getrennt gleichgerichtet. Die Adaptation nimmt in jedem Takt um ein
Viertel ab und erhält bei Kopie eine Einheit. Die linearen Rekursionen
verwenden die [Spurformeln aus LR-0084](../lean/Research/LocalDynamics/Association.lean).

| Sätze | Annahmen und Schluss | Grenze oder Kontrolle |
|---|---|---|
| `absent_copy`, `as_mix`, `bounded`, `fixed_iff` | Bei Kopie bleibt q im Einheitsintervall und ist genau bei x=q unverändert. Ohne Kopie bleibt es unabhängig von x unverändert. | Zeit ohne Kopie ist keine beobachtete Auslassung. |
| `after_update`, `signed_error` | Bei früher Aktualisierung fallen beide Beträge auf 7/8. Am selben Kontakt ist nur eine Fehlerrichtung positiv. Summe und Differenz ergeben absoluten und signierten Fehler. | Verschiedene Kontakte können gleichzeitig entgegengesetzte Abweichungen tragen. |
| `copy_count`, `alternating_order` | Bei konstantem Rückreiz zählt die Zahl der Kopien. Für die beiden Folgen 0,1 und 1,0 beträgt der Unterschied ab q=0 genau 1/64. | Bei wechselnden Rückreizen beeinflusst die Reihenfolge den Endwert. |
| `omission`, `no_expectation`, `novelty_after_silence` | Eine stille Rückkehr liefert den Fehlbetrag q. Nach k solchen Kopien aus Erwartung eins hat eine volle Rückkehr den Neuheitsanteil 1−(7/8)ᵏ. | Ohne Erwartung kann das Ausbleiben des Reizes an diesem Kontakt keine Enttäuschung erzeugen. |
| `adapt_bound`, `recovery`, `copy_load`, `repeated_load`, `load_order` | Die Adaptation a bleibt zwischen null und vier. k Wiederholungen ab null ergeben 4·(1−(3/4)ᵏ). Zwei vertauschte Takte mit einer Kopie unterscheiden sich um 1/4. | Die gleiche Häufigkeit schließt verschiedene Ermüdung nicht aus. |
| `sat_range`, `sat_gain`, `decreasing_gain` | Für nichtnegative Summen liegt S in [0,1). Ein Zuwachs u liefert u/((1+s)(1+s+u)). Der zusätzliche Beitrag fällt mit s. | Aus der Größe eines Fehlers folgt keine proportionale Stromänderung. |
| `envelope`, `silent_inhibition`, `surprise_blocked` | Bei nichtnegativen Faktoren e,h,f liegt der direkte Strom zwischen −h−4f und e. Alleinige positive Fehlbeträge hemmen bei positivem h. Bei f·a ≥ e genügt Neuheit nicht für positiven Strom. | Diese Grenzen betreffen den kurzen Arm ohne langsame Nachwirkung. |
| `spatial_swap`, `suppressed_iff`, `unchanged_choice` | Ein Tausch zweier binärer Kontaktwerte erzeugt gleichzeitig beide Fehlersummen. An einer additiven Schwelle muss die Hemmung den vorherigen Überschuss strikt übertreffen, damit die Reaktion wegfällt. | Das vereinfachte Schwellenmodell berücksichtigt keine Refraktärzeit, Konkurrenz oder frühere Entladung. |

## 3. Kurzfristige und langsame Hemmung

[Comparison](../lean/Research/ActionChoice/Comparison.lean) beschreibt
die Summe am einzelnen Pol. [Slow](../lean/Research/ActionChoice/Slow.lean)
verwendet die endgültigen Versuchsfaktoren. Bei Kopie werden die
zusätzlichen und fehlenden Anteile als n und d über alle Adressen
summiert. Ohne Kopie sind beide null. Der gemeinsame Arm verwendet
`z′=7z/8 + S(d)/8`. Die folgenden Grenzen gelten jeweils vor der
neuronalen Antwort und unter identischen sonstigen Bedingungen.

| Sätze | Schluss und Beobachtungsgröße | Abgrenzung |
|---|---|---|
| `balance`, `exact_match`, `silent_return` | n−d ist der Summenüberschuss und n+d die gesamte absolute Abweichung. Bei genauem Treffer bleibt direkt nur Ermüdung, bei x=0 kommt Hemmung aus der Erwartungssumme hinzu. | Stille des sensorischen Eingangs ist von Stille im restlichen Gewebe zu unterscheiden. |
| `sat_mono`, `higher_expectation`, `blind_upper` | Kontaktweise höhere Erwartungen können den direkten Strom nicht erhöhen. Das gilt bei beliebigen nichtnegativen Erregungs- und Hemmfaktoren. | Ein über Takte freier Kontrollarm kann eine andere Vorgeschichte entwickeln. |
| `adapted_ceiling`, `triple_copy` | Ab einer aktuellen Adaptation von zwei ist bei den gewählten Faktoren der direkte Strom negativ. Nach drei aufeinanderfolgenden Kopien beträgt a ab null bereits 37/16. | Ein negativer Zusatzstrom kann mit einem weiter feuernden Motor zusammenfallen. |
| `slow_bound`, `effective`, `no_copy`, `persistence` | z bleibt im Einheitsintervall. Nach Einsetzen der Rekursion gelten die Koeffizienten −1,05 auf S(d) und −1,4 auf z. Ohne Zuführung klingt z nach k Takten um den Faktor (7/8)ᵏ ab. | Gegenüber dem kurzen Arm ändert sich schon die unmittelbare Hemmung. |
| `weakened`, `current_range`, `fresh_upper` | Beim gleichen lokalen Zustand kann der langsame Term nur zusätzlich hemmen. Bei Kopie ist −2,93 < I < 0,12. Nullsetzen von q kann auch unter der langsamen Regel nur zu gleichem oder höherem Strom führen. | Die alte langsame Spur muss bei der Probe gleich bleiben. |
| `equal_mass`, `blank_rotation` | Bei gleicher Erwartungssumme ändern sich n und d um denselben Betrag. Bei x=0 sind beide Summen unter jeder Permutation unverändert. | Im Auslassungszweig kann eine solche Probe räumliche Passung allein nicht feststellen. |
| `rotation_reversal` | Derselbe Zuwachs von eins auf beide Summen hat aus (0,0) und aus (0,16) entgegengesetzte Wirkung. | Der Satz bewertet Summenpaare. Für das zweite Paar genügt ein aktiver Eingang, dessen Erwartung unter 17 hohen Werten zunächst enthalten ist und durch die Permutation wegfällt. |

## 4. Kontrolle der gemessenen Auswahl

[Controls](../lean/Research/ActionChoice/Controls.lean) und
[Gates](../lean/Research/ActionChoice/Gates.lean) sind externe
Vergleichsrechnungen. Quotienten beziehen sich auf die dokumentierten
Gelegenheiten. Eine Zeitgrenze für den ersten wirksamen Wechsel
beschneidet die Beobachtungszeit am Phasenende. Solche Fälle müssen
als zensiert erhalten bleiben.

| Sätze | Messgröße und Folgerung | Grenze |
|---|---|---|
| `undefined_iff_zero`, `exact_rate_order`, `denominator_reversal` | Ein leerer Nenner bleibt undefiniert. Mit positiven Nennern entscheidet der Kreuzvergleich. Ein seltenerer Treffer je Takt kann häufiger je Ausgabe sein. | Eine Rate über erworbene Fälle braucht wenigstens einen erworbenen Fall. |
| `bias_cancels`, `two_preferences`, `positive_without_reversal` | Ein gekreuzter Kontrast entfernt additive Zeilen- und Spalteneffekte. Zwei entgegengesetzte strikte Präferenzen genügen für positiven Kontrast. Die Umkehrung versagt bei 80/20 und 60/40. | Diese optionale Diagnose ist keine Annahme der Primäranalyse. |
| `robust_preference`, `matched_difference`, `matched_effects` | Bei Vorsprung über zwei Fehlergrenzen bleibt die Rangfolge erhalten. Zwei Formen der Differenzbildung sind identisch. Derselbe Reizstrom kann aus verschiedenen Ausgaben stammen. | Gleiche Bilder belegen keine gleichen Handlungen. |
| `block_threshold`, `waits_alone`, `waiting_floor` | Drei Prozentpunkte je 400 Takte entsprechen zwölf vermiedenen Blockaden. Bei unveränderter bedingter Quote und 360 bis 400 statt 400 Befehlen setzt eine solche Differenz wenigstens 30 % blockierte Befehle voraus. | Die Zusatzprüfung je Ausgabe erkennt den reinen Warteeffekt. Unsicherheitsintervalle werden gesondert berechnet. |
| `scene_bound` | Bei zwei festgehaltenen Bits und fünf frei veränderlichen Bits sind je festem Ausgangszustand höchstens 32 Darstellungen erreichbar. | Diese Rechnung gilt je Blockphase der Kachelwelt, nicht für den Desktop. |

## 5. Beschränkte Skalierung und direkte Reichweite

[Scale](../lean/Research/ActionChoice/Scale.lean) zählt logische
Register und Kontaktmöglichkeiten. [Pilot](../lean/Research/ActionChoice/Pilot.lean),
[Relay](../lean/Research/ActionChoice/Relay.lean) und
[Triples](../lean/Research/ActionChoice/Triples.lean) untersuchen die
gesonderte kurze NDM-0-Studie mit fester Struktur. Diese Studie hat
keine NDM-1-Kontaktspuren. Sie sagt wenig über die Kosten eines
vollständigen großen Entwicklungsmodells aus.

| Sätze | Bedingte Aussage | Messgrenze |
|---|---|---|
| `regular_registers`, `joint_budget` | Für k Kontakte je Pol werden mit der Adaptation k+1 skalare Register je Pol gebraucht. Bei sieben Polen und 242 Kontakten sind das 1701, mit einer zusätzlichen langsamen Spur je Pol 1708. | Das beispielhafte gemeinsame Budget zählt Einträge bei Einheitskosten. Daraus folgen keine Bytes oder Laufzeiten. |
| `fixed_cost`, `limited_access`, `same_targets` | Bei gleichem vorher ausgeschöpftem Budget muss nach Wachstum irgendwo der Regelgrad unterschritten werden. Übersteigt der Adressraum die gesamte direkte Kontaktzahl, fehlt mindestens eine Adresse. Überlappungen können weitere fehlen lassen. | Indirekte Zugänge bleiben möglich. |
| `exposure_budget`, `untried` | Bei höchstens einer Kopie je Takt erfordern k Beobachtungen je Kanal mindestens k mal die Zahl der Kanäle an Takten. | Eine zuletzt ausgegebene Handlung hat möglicherweise noch keine sensorische Rückkehr. |
| `rounded`, `degree_accounting` | Die gerundete Kantenanzahl bei Dichte 64/65521 weicht um weniger als eine halbe Kante ab. Beim Regelgrad 64 zählen zusätzlich 448 Motor- und 112 Kopiekontakte. | Fester Grad und fester Dichteanteil fallen auf der größten Stufe zusammen. |
| `no_input`, `fixed_empty`, `sparse_small` | Bei B inneren Zellen und E inneren Kanten bleiben mindestens max(0,B−E) Ziele ohne inneren Eingang. | Solche Zellen können nach außen oder durch andere Eingangsarten gekoppelt bleiben. |
| `split_threshold`, `single_pulse_limit`, `repeat_dose` | Gleichmäßige Teilung auf mindestens zwei Empfänger bringt den Einzelanteil von höchstens 1,95 unter eins. Ungeteilte Wiederholung erhöht die Dosis bis zu 16-fach. | Die Einzelrechnung setzt Ruhe und keine Summation weiterer Beiträge voraus. |
| `three_contacts`, `residual_boundary`, `three_insufficient` | Bei positivem τ und nichtnegativen Impulsaltern trägt jede Ankunft höchstens 0,44 bei. Unter 0,12 Restanregung braucht Schwelle eins mindestens drei Kontakte, sofern jeder höchstens einmal beiträgt. Bei 0,12 genügen theoretisch zwei. Dreimal 0,3 genügt auch gleichzeitig nicht. | Vor der Anwendung müssen Direktreize, Kopien und Restzustände kontrolliert werden. Der Beweis verwendet das [Summenmodell](../lean/Research/LinkStudy/Coincidence.lean). |
| `response_cap`, `balanced_silence` | Bei der Drei-Kontakt-Voraussetzung sind höchstens ⌊E/3⌋ Ziele möglich. Haben alle höchstens zwei Kontakte, bleibt diese Menge leer. | Außerhalb dieser Voraussetzung ist damit keine vollständige Stille bewiesen. |
| `triple_bound` | Unter P möglichen Quellen mit m fest markierten Quellen gilt für die Zahl H günstiger d-Teilmengen mit mindestens drei markierten Quellen die Schranke H·C(P,3) ≤ C(P,d)·C(m,3)·C(d,3). | Mehrere aktive Tripel können zur selben günstigen Teilmenge gehören. Graphabhängige Aktivität erfordert eine eigene Messung. |

Für die letzte Aussage wird die Zahl der Ziehungen, die jeweils ein
bestimmtes markiertes Tripel enthalten, über alle solchen Tripel
summiert. Bei gleichverteilten Ziehungen, P ≥ 3 und d ≤ P ergibt
Division die Anteilsgrenze je Ziel. Mit P=B−1 und höchstens m markierten
Quellen je Ziel kann die obere Schranke für die erwartete Zielanzahl
durch Summieren über B Ziele gebildet werden. Die Linearität dieser
Erwartungsrechnung setzt keine Unabhängigkeit der Ziele voraus. In
Lean geprüft ist die ganzzahlige Aussage je Ziel.

| N | B | Innere Kanten bei fester Dichte | Kanten einschließlich Peripherie bei Grad 64 |
|---:|---:|---:|---:|
| 256 | 242 | 57 | 16.048 |
| 1.024 | 1.010 | 995 | 65.200 |
| 4.096 | 4.082 | 16.272 | 261.808 |
| 16.384 | 16.370 | 261.740 | 1.048.240 |
| 65.536 | 65.522 | 4.193.408 | 4.193.968 |

## Reproduzieren

Im Wurzelverzeichnis von NERVA_Math prüfen die ersten beiden Aufrufe
die neuen Module und Beispiele. Der dritte Aufruf umfasst die
Gesamtbibliothek und die Wissenskarte.

```sh
lake build Research.ActionChoice
lake env lean -DwarningAsError=true research/validation/CheckActionChoice.lean
LEAN_NUM_THREADS=3 bash check.sh
```

## Gemessene Zähler als Prämissen

[CheckChoiceData.lean](CheckChoiceData.lean) enthält zusätzlich 16
Rechenprüfungen für die beiden Rasterserien. Der Export
`python3 -m ndm_choice.evidence ../../NERVA_Math/research/validation/CheckChoiceData.lean`
aus `NERVA_Modell/research` rekonstruiert den Text aus den validierten
Einzelverläufen und vergleicht ihn mit der abgelegten Datei. Die
Rechenprüfungen betreffen die Mindestausgabe in jeder Sitzung, die
Gleichheit von Erwerbs- und Erhaltssumme, die Mindestdifferenz je Takt
und die Ordnung der ungewichteten Mittelwerte der Anteile je Befehl.
Aktivität, Exposition und Abruf stammen aus den jeweiligen Messungen.
Weder das zweiachsige Resampling noch der Simulator sind damit formal
verifiziert.
