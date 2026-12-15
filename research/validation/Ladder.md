# LR-0080 · Formale Reichweite und Messabgleich

[Bericht](../investigations/LR-0080.md) · [gemeinsamer Import](../lean/Research/Ladder.lean) · [Kleinsttests](CheckLadder.lean) · [Katalog](../KNOWLEDGE_MAP.md) KM-1432 bis KM-1465

Die 41 Sätze betreffen endliche Beobachtungen und Funktionsmodelle. Ein Merkmal ist eine natürliche Zahl. Ihre Bedeutung bleibt über alle verglichenen Masken gleich. Lernverhalten, Simulationstreue und Statistik sind gesonderte empirische Fragen. Die Namen in den folgenden Tabellen stehen im jeweils verlinkten Modul.

## [Exklusivität](../lean/Research/Ladder/Exclusivity.lean) und [Verlauf](../lean/Research/Ladder/Retention.lean)

| Sätze | Bedingung und Folgerung | Messbezug und Grenze |
|---|---|---|
| exclusive_iff, rivals | Aktiv für i und inaktiv für jeden Rivalen im Pool. Verschiedene Poolmitglieder haben disjunkte Träger. | Dieselbe Reizmenge fixieren. Andere Reize bleiben offen. |
| add_rivals, harder_gain | Bei unveränderten Antworten und gleicher Vorgeschichte können zusätzliche Rivalen Exklusivität und Erwerb nur beschneiden. | Der Versuch nutzt immer vier Rivalenkandidaten einschließlich Ziel. Änderungen der Dynamik sind davon unabhängig. |
| gain_iff, unchanged | Erwerb verlangt beidseitige Exklusivität und vorher beidseitige Abwesenheit auf i. Unveränderte Daten schließen ihn aus. | Die zwei Darstellungen sind sauber und gestört. Keine Garantie für beliebige Störungen. |
| no_common_witness, reuse | Gleiche Größe kann leeren Schnitt verdecken. Eine Kennung darf vorher auf ein anderes Motiv reagiert haben. | Erwerb pro Zielreiz von der strengeren Geschichte unterscheiden. |
| feature_budget, simultaneous_limit | Liegen alle erhaltenen Träger im selben endlichen Raum und sind aktuell robust exklusiv, begrenzt dessen Größe die Summe ihrer Anzahlen und damit k·m für k Mindestquoten m. | 256 Zellen abzüglich 64 Eingänge ergeben höchstens 192 Zellkennungen oder 3072 Zell-Zeit-Kennungen. Keine Aussage über die Erreichbarkeit dieses Maximums. |
| follow_iff, next_probe, extension, loss_balance | Der Startbestand wird mit allen robusten Antwortmengen geschnitten. Jeder Schritt zerlegt den Bestand in Erhalt und Verlust. | Ein einmal verlorener Träger kann später wieder reagieren, zählt aber weiterhin als verloren. |
| interrupted, finite_horizon | Das Auslassen einer Zwischenprobe kann Verlust verdecken. Zwei Prozesse können bis zu jedem endlichen Horizont übereinstimmen und danach auseinanderlaufen. | Ruheprobe am Ende begrenzt die Aussage zeitlich. |
| earlier_level, crossed_prefix | Nichtleere geschachtelte Anforderungen und schrumpfende Altbestände machen frühere Erfolge notwendig. Gleicher Start und gleiche Präfixe ergeben bei deterministischem Update denselben Zwischenzustand. | Der Zustand muss auch Verzögerungen und Zufall enthalten. Gleiche Hashes sind ein Prüfmittel mit Kollisionsrisiko. |

## [Zeit](../lean/Research/Ladder/Timing.lean) und [Kontrollen](../lean/Research/Ladder/Controls.lean)

| Sätze | Bedingung und Folgerung | Messbezug und Grenze |
|---|---|---|
| key_injective, key_bound | Für Zellnummer kleiner N codiert N·Bin + Zellnummer beide eindeutig. Bei B Fächern bleibt der Schlüssel unter N·B. | Breite 4096 bei 16 Fächern von je 2 ms. Exakter Abgleich ohne Nachbarfach. |
| one_cell_two_bins, timing_jitter, temporal_novelty | Getrennte Fächer können eine Zelle differenzieren, Versatz kann jedoch den Zeitschnitt leeren. Ein neues Fach kann zu einer bekannten Zelle gehören. | Zeit- und Zellerfolge sind nicht geordnet. Auslesen beweist keine interne Verwertung. |
| paired_gain, common_wins | Der Richtungsvorteil entspricht dem Vergleich der exklusiven Erfolge beider Arme. Die Zahl gemeinsamer Siege über zwei Kontrollen ist mindestens der positive Überschuss über die Summe ihrer Erfolgszahlen. | Sitzungskennungen müssen dieselben Paarungen repräsentieren. Kein Signifikanzsatz. |
| separate_advantages, marginal_trap, displaced_carrier | Unterschiede gegenüber jeder Kontrolle können auf getrennten Fällen beruhen. Viermal 3/4 Einzelrate erlauben 0/4 gemeinsam. Gleiche Erfolge vor und nach einem Block erlauben vollständigen Trägertausch. | Gleiche Sitzungen und Träger schneiden. |
| exposure_witness, transient_only | Verschiedene deterministische Ausgaben bei gleichem Start verlangen verschiedene Folgen und Endzustände. Eine flüchtige Komponente reicht trotz festem Speicherregister. | Der dauerhafte Speicherort bleibt offen. |
| stricter_history | Der Ausschluss einer größeren Vorbelegung kann die Menge neu erworbener Merkmale nur reduzieren. | Strenger Zusatzvergleich über alle früheren Motive und beide Darstellungen. |

## [Verkettung](../lean/Research/Ladder/Composition.lean)

Für die Sollzuordnungen f, g und die beobachteten Zuordnungen u, v setzt das Modell einen vermittelten Weg x → u(x) → v(u(x)) voraus. Gleiche Endwerte allein identifizieren ihn nicht.

| Sätze | Bedingung und Folgerung | Grenze |
|---|---|---|
| correct_chain, faithful_second | Ist der Zwischenwert richtig, wird der zweite Schritt am Sollwert geprüft. Der umgekehrte Schluss vom richtigen Endwert auf den richtigen Zwischenwert gilt, wenn v am tatsächlich erreichten Zwischenwert mit dem injektiven g übereinstimmt. | Ohne Injektivität können mehrere Zwischenwerte dasselbe Ergebnis liefern. |
| relabeling, double_error | Für jede Bijektion p ergibt die Verkettung von p ∘ f und g ∘ p⁻¹ dieselben Endwerte wie g ∘ f. Zweifaches Negieren trifft jedes Identitätsziel trotz zweier stets falscher Teilschritte. | Zwischenwert, Reihenfolge und kontrollierte Unterbrechung zusätzlich prüfen. Ein direkter Umgehungspfad fällt außerhalb des Funktionsmodells. |

## [Masken](../lean/Research/Ladder/Masks.lean) und Replay

Für feste Breite zeigen clear_eq, merge_eq und only_eq die Entsprechung von Bitoperationen zu Differenz, endlicher Vereinigung und Ausschluss aller Rivalen. stable_eq, gain_eq und retain_eq übertragen das auf Robustheit, Erwerb und den nächsten Erhaltungsschritt. Die Decodierung ignoriert höhere Bits. Der [Lean-Replay](ReplayLadder.lean) lehnt deshalb zu breite Eingaben schon vor der Rechnung ab.

Aus NERVA_Math mit benachbartem NERVA_Modell genügt folgender Aufruf. Der [Prüfer](check_ladder.py) akzeptiert als optionales Argument das Verzeichnis mit one und two.

```sh
lake build Research.Ladder
lake env lean -DwarningAsError=true research/validation/CheckLadder.lean
python3 research/validation/check_ladder.py
```

Beide Serien bestanden mit je 480 Sitzungen, zwei Auslesearten, sechs Zeitpunkten und vier Motiven. Lean rekonstruierte 46.080 Paare aus Erwerbs- und Erhaltungsmasken aus den exportierten sauberen und gestörten Antworten. Der unabhängige Python-Teil prüfte 11.520 Schrittbilanzen, Start- und Präfixgleichheit bei den vorgesehenen Paarungen, Ausschluss der Eingangszellen und Rückprojektion der Zeitmasken auf Zellmasken. Die Routine liest weder den Simulatorzustand noch Rohspikes. Sie beglaubigt keine Konfidenzintervalle, kausalen Wirkungen oder Daten der separaten Verkettungsversuche.
