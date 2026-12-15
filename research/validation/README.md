# Lean ↔ Rust — Abgleich und Validierung

Dieser Ordner dokumentiert den Abgleich zwischen der formalen Ebene (Lean)
und der Implementierungsebene (Rust). Er ist die einzige Stelle, an der
aus einem formalen Ergebnis eine Aussage über NERVA werden darf — und er
enthält auch die Fälle, in denen das **nicht** zulässig ist.

[Sensorische Auflösung und lokale Regulation](Perception.md) verknüpft die
zehn Wahrnehmungsmodelle mit den Eingriffen im Debian-Versuch.

## Automatisierte Prüfungen

In diesem Ordner liegen die Skripte, die die formale *Verknüpfung* prüfen
(SPEC §9, §11). Alle werden von `NERVA_lean/check.sh` aufgerufen:

| Skript | Prüft | Abbruch bei |
|---|---|---|
| `check_names.py` | jeder in der Dokumentation zitierte Lean-Name ist in Lean auflösbar | einem unauflösbaren Namen |
| `check_links.py` | jeder interne Markdown-Verweis zeigt auf eine existierende Datei | einem kaputten Verweis |
| `check_catalog.py` | die mathematische Wissenskarte stimmt mit dem Katalog und mit den Lean-Quellen überein | einer Abweichung |

### `check_catalog.py` — die Wissenskarte

Die Wissenskarte besteht aus zwei Teilen, die sich gegenseitig prüfen:
`../knowledge/catalog.yaml` (maschinenlesbar, die Quelle der Wahrheit) und
[`../KNOWLEDGE_MAP.md`](../KNOWLEDGE_MAP.md) (menschlich lesbar). Das Skript
prüft:

1. jeder zitierte Lean-Name ist in Lean auflösbar,
2. jede Annahme, jedes Ziel, jede Erkenntnis und jeder Mechanismus existiert,
3. jede Abhängigkeit — auch jede im Fließtext genannte `KM-###`-Kennung —
   zeigt auf einen existierenden Katalogeintrag,
4. alle sechs Ebenen und alle neun Kategorien sind belegt,
5. die Hilfssatz-Rechnung stimmt mit den Lean-Quellen überein (Satzzahlen je
   Modul, zitierte Sätze, Hilfssätze),
6. Karte und Katalog nennen genau dieselben Einträge,
7. der generierte Teil der Karte stimmt mit dem Katalog überein (er wird mit
   `research/knowledge/render_map.py --check` nachgerechnet).

Punkt 5 ist der Grund, warum die Karte nicht veralten kann: die Zahl der
Sätze wird je Modul aus den Lean-Quellen nachgerechnet, nicht aus der
Dokumentation übernommen. Weicht sie ab, schlägt die Prüfung fehl.

`check_names.py` liest die Namen aus allen Markdown-Dateien des
Forschungsbereichs und lässt sie von Lean auflösen. Berücksichtigt werden
drei Schreibweisen:

* der vollständige Name (`Research.G0_local_update_bound`),
* die modulqualifizierte Zitation der Bibliotheksdokumente
  (`NERVA.STDP.expectedUpdate_eq` → `NERVA.expectedUpdate_eq`),
* die Kurzform im Fließtext (`System.Separates` → `Research.System.Separates`).

Modulnamen (z. B. `Research.Framework`) und geplante, noch nicht existierende
Module sind über eine **begründete** Ausnahmeliste im Skript ausgenommen; die
Liste steht dort im Klartext, damit sie nicht zur bequemen Ausnahmestapelung
wird.

> **Fallstrick.** Lean bricht die Fehlerausgabe nach 100 Meldungen ab. Ohne
> `-DmaxErrors=…` würden *ungeprüfte* Namen wie aufgelöste aussehen. Das
> Skript setzt die Option deshalb explizit und prüft zusätzlich, ob Lean
> abgeschnitten hat.

## Prüfpunkte nach SPEC §12

| # | Prüfpunkt | Werkzeug |
|---|---|---|
| 1 | Entsprechen die mathematischen Definitionen der Implementierung? | Vergleich der Definitionen (`NERVA/*.lean` ↔ `main/NERVA/src/`) |
| 2 | Sind die notwendigen Annahmen in NERVA erfüllt? | Parameterabgleich (siehe unten) |
| 3 | Sind numerische Abweichungen relevant? | `f32` ↔ `ℝ` |
| 4 | Sind Wechselwirkungen mit anderen Mechanismen berücksichtigt? | `../interactions/` |
| 5 | Ist die erwartete funktionale Wirkung experimentell nachweisbar? | `../experiments/` |

## Abgleichstabelle

| Mechanismus | Rust-Ort | Lean-Definition | Prüfung 1 | Prüfung 2 | Prüfung 3 | Prüfung 4 | Prüfung 5 |
|---|---|---|---|---|---|---|---|
| weiche Landung | `learning/bounds.rs` | `NERVA.softUpdate` | ✓ | ✓ | **offen** | **offen** | **offen** |
| glattes Homöostase-Gate | `homeostasis.rs` | `NERVA.softUpdate` | ✓ | ✓ | **offen** | **offen** | **offen** |
| Gewichtsschranken | `learning/bounds.rs` | `NERVA.WeightBounds` | ✓ | ✓ | **offen** | **offen** | **offen** |
| effektives Budget / keine Revitalisierung | `competition.rs` | `Research.NERVALink.soft_landing_no_drive` | ✓ | ✓ | **offen** | **offen** | **offen** |
| maskierter STDP-Kern | `pair_stdp.rs` | `NERVA.windowMaskReal` | ✓ | ✓ | **offen** | **offen** | **offen** |
| Dämpfung | `decay.rs` | `NERVA.decayFactor` | ✓ | ✓ | **offen** | **offen** | **offen** |
| Lokal bestätigte Afferenzbildung | `development/confirmed.rs` | `Research.RecruitedForecastGrowth.source_range_iff_confirmation` | ✓ | ✓ | Ganzzahlige Zeit und Quoten geprüft | Gleitkomma-Gewichtslernen getrennt | vier Kontextfolgen im nativen Modell. [LR-0037](../investigations/LR-0037.md) |
| Ersatz bei voller Kontaktquote | `development/confirmed.rs` | `Research.RecruitedForecastReplacement.full_replacement_preserves_quota` | ✓ | ✓ | Ganzzahlige Quoten und Zähler geprüft | Beobachtungs- und Lernspuren getrennt | Kontextwechsel mit Kontrollarmen und Rückwechsel. [LR-0038](../investigations/LR-0038.md) |
| Exklusive Quell-Laufzeit-Bindung | `development/confirmed/exclusive.rs` | `Research.RecruitedExclusiveRelay.incumbent_observation_preserves_binding` | ✓ | ✓ | vollständiges Fenster und bestätigte Zielbeobachtung | laufender Abruf mit bestätigter Umleitung | Konkurrenz, Ausreißer, Wechsel und Rückwechsel. [LR-0045](../investigations/LR-0045.md) |
| Tausch voller Relaisplätze | `development/confirmed/exclusive.rs` | `Research.RecruitedRelayExchange.fits_iff_capacity` | ✓ | ✓ | bestätigte Ab- und Zugänge bei gleicher Laufzeit | aktiver Hin- und Rücktausch | freie Zielplätze als Standardregel und Widerruf von Evidenz als Kontrollen. [LR-0046](../investigations/LR-0046.md) |
| Geschlossener Relaiszyklus | `development/confirmed/exclusive.rs` | `Research.RecruitedRelayCycle.full_cycle_all_or_none` | ✓ | ✓ | eine belegte Umlaufbahn mit Kontaktbudget eins | aktiver Dreiertausch und Rückrotation | fehlende dritte Bestätigung und freie Zielplätze als Standardregel. [LR-0047](../investigations/LR-0047.md) |
| Gekoppelte Relaisdomänen | `runtime/simulation/tests/confirmed_growth.rs` | `Research.RecruitedRelayFeedback.marker_iff_coincidence` | ✓ | ✓ | Summe zweier unterschwelliger Pulse im lokalen Fenster | Rückwirkung eines gelernten Nachbarspikes | Hinweg, Rückweg und lokaler Takt einzeln unterbrochen. [LR-0048](../investigations/LR-0048.md) |
| Präfixspur statt separatem Takt | `runtime/simulation/tests/confirmed_growth.rs` | `Research.RecruitedPrefixFeedback.trace_and_feedback_reach_threshold` | ✓ | ✓ | frühe Präfixafferenz und Nachbarimpuls im gültigen Zeitfenster | aktiver Hin- und Rücktransfer | verspätete Marker feuern bei erhaltenen Kontakt-IDs. [LR-0049](../investigations/LR-0049.md) |
| Gewichtsschutz bei widersprüchlicher Rückmeldung | `learning/arrival_confirmation.rs` | `Research.RecruitedAmbiguousFeedback.repeated_ambiguity_preserves_weight` | ✓ | ✓ | zwei alternative Ziele ohne Bestätigung des Altziels | Erhalt des Abrufs und spätere Anpassung | bisherige Exklusivregel und stumme Kontrolle. [LR-0050](../investigations/LR-0050.md) |
| Überlappende Relaiszyklen | `runtime/simulation/tests/confirmed_growth.rs` | `Research.RecruitedSharedSlotCycle.one_revocation_unblocks_the_other` | ✓ | ✓ | zwei volle Zyklen und ein gemeinsam beanspruchter Abgang | aktiver Abruf nach einseitigem Widerruf | beide Widerrufsrichtungen und erneute Bestätigung im Kontrollarm. [LR-0051](../investigations/LR-0051.md) |
| Evidenz bei konkurrierenden Relaiszyklen | `runtime/simulation/tests/confirmed_growth.rs` | `Research.RecruitedRankedSlotCycle.settled_batches` | ✓ | ✓ | Vier volle Relais mit einer gemeinsamen Freigabe | 96 aktive Abrufe bei 384 Zellen je Seed und Arm | Beide Auswahlrichtungen, gleichzeitige Bestätigung und bisherige Regel bei gleichem Reiz. [LR-0052](../investigations/LR-0052.md) |
| Schläger-Ball mit nativer Rückkopplung | `research/src/scenarios/paddle_ball.rs` | `Research.PaddleBall.right_step_gains_iff`, `Research.PaddleBall.left_step_gains_iff` | ✓ | ✓ | Pixelbilder, nativer A/D-Port und paarweise gleiche Ballstarts | Aktionswirkung auf den Ballkontakt | Gegenfaktisches Stillhalten am Kontakt, eingefrorene Plastizität und Zufallsaktionen. [LR-0053](../investigations/LR-0053.md) |
| Plastizität und Regulation beim Ballabruf | `research/src/scenarios/paddle_ball/plasticity.rs`, `regulation.rs` | `Research.PaddlePlasticity.consistent_suppression`, `Research.PaddlePlasticity.negative_average_allows_increase` | ✓ | ✓ | 8 Mechanismenkombinationen und 7 Regulierungsarme | gepaarte Unterschiede bei Motorpulsen, Bewegungen und Treffern | Gleiche Startnetze und Angaben, deterministische Wiederholung und getrennte Seeds. [LR-0054](../investigations/LR-0054.md) |
| Gerichtete Vorhersage im Schläger-Ball-Feld | `research/src/scenarios/paddle_ball/forecast.rs` | `Research.PaddleForecast.current_view_ambiguous`, `Research.PaddleForecast.five_moves_cover` | ✓ | ✓ | Gleiche aktuelle Pixelbilder bei historisch unterschiedlichen Richtungen | Native Frühspikes und kausale A/D-Aktion | Einfrieren, vertauschte Geschichte, Pfadblockaden und unabhängige Seeds. [LR-0055](../investigations/LR-0055.md) |
| Lokal gelernter A/D-Port | `research/src/scenarios/paddle_ball/forecast/motor.rs` | `Research.PaddleMotor.observed_effect_is_sufficient`, `Research.PaddleMotor.timed_effect_confirms` | ✓ | ✓ | Vorhersage plus tatsächliche Aktionskopie | Native Motorpulse, Abfangen und Umlernen | Gegenlayout, blockierte Afferenzen, Zeitversatz, fehlende Kopie und eingefrorene Regel. [LR-0056](../investigations/LR-0056.md) |
| Gelernte Relaislaufzeit | `development/confirmed.rs`, `learning/arrival_confirmation.rs` | `Research.RecruitedLearnedRelay.separated_grid_identifies_arrival` | ✓ | ✓ | strikt getrenntes Raster und schwache Beobachtung und wirksame bestätigte Route | Nutzreize als Beobachtung, eingefrorene Läsion, aktive Querpfadkontrolle | Passende Verzögerung und Grenze bei wiederholtem Abruf. [LR-0044](../investigations/LR-0044.md) |
| Sammelstornierung und replizierter Kontaktwechsel | `runtime/simulation.rs`, `development/plan.rs` | `Research.RecruitedPoolScaling.batch_equals_individual` | ✓ | ✓ | Aufhebung an Kontakt-IDs und unabhängige Poolzustände | native Kontaktwechsel in 18.000 lokalen Schaltkreisen | Bereits geplante Ankünfte, Replay und CPU-Lasttest. [LR-0043](../investigations/LR-0043.md) |
| Kontaktwechsel bei voller Belegung | `development/coincident/replacement.rs` | `Research.RecruitedSaturatedCover.one_exchange_preserves_degree` | ✓ | ✓ | eindeutiger lokaler Kontaktwechsel und wiederholte Beobachtung | volle Verarbeitungs- und Motorpools | Kapazitätsgrenze, Wechsel und Rückwechsel, Erhalt anderer Kontaktidentitäten. [LR-0042](../investigations/LR-0042.md) |
| Abdeckung und Erwerb im laufenden Fenster | `runtime/recruitment.rs`, `development/coincident.rs` | `Research.RecruitedContinualCover.late_source_prevents_premature_reservation` | ✓ | ✓ | abgeschlossene Quellfenster, freie Kapazität | weiter aktive Paar-STDP, Formation und Abruf | Erhalt der alten Kontaktidentitäten bei neuem kontextabhängigem Erwerb. [LR-0041](../investigations/LR-0041.md) |
| Kontextgebundene vollständige Abdeckung | `runtime/recruitment.rs` | `Research.RecruitedContextualCover.eligible_in_context_iff` | ✓ | ✓ | Nutzreizstütze und anwesende Kontextquelle | eingefrorener Abruf mit verzögertem Sinnesreiz | Gleicher Nutzreiz, getrennte Kontextantworten und Relaiskontrolle. [LR-0040](../investigations/LR-0040.md) |
| Eindeutige Abdeckung im Zellpool | `runtime/recruitment.rs` | `Research.RecruitedUniqueCover.unique_irredundant_iff_forced_cover` | ✓ | ✓ | Endliche Quellmengen und Zählung | eingefrorener Zustand mit geprüften positiven Stützen | Überlappung, entbehrliche Stützen und Mehrdeutigkeit. [LR-0039](../investigations/LR-0039.md) |
| BCM-Regel des TAM-Modells | **nur Forschung** | `Research.Tam.State.delta` | n/a | **A2 offen** | **offen** | n/a | **offen** |
| postsynaptischer Antrieb (Kanalkopplung) | **nur Forschung** | `Research.Tam.State.drive`, `Research.Tam.State.deltaA` | n/a | n/a | n/a | **offen** | **offen** |

`✓` = geprüft und in der jeweiligen Zeile begründet; **offen** = noch nicht
geprüft.

## Die offenen Punkte im Einzelnen

### Numerische Abweichung (`f32` ↔ `ℝ`)

Alle Beweise des Forschungsbereichs rechnen in `ℝ`. Die Bibliothek rechnet in
`f32`. Das ist keine Kleinigkeit:

* `f32` hat 24 Bit Mantisse; bei Werten um `1` liegt die relative Auflösung
  bei etwa `10⁻⁷`. Die im Meilenstein auftretenden Abstände (`gap`) sind
  dagegen von der Größenordnung `0,1` bis `1` — das ist unkritisch.
* Kritisch wird es bei `gap ≪ 10⁻⁷` oder bei der Frage, ob eine Größe
  *exakt* null ist. `softUpdate_at_zero` behauptet `softUpdate b w 0 = w`
  **exakt**; in `f32` gilt das ebenfalls (Multiplikation mit `0`), aber
  `softUpdate b w δ` mit winzigem `δ` kann in `f32` zu `w` runden, während
  `ℝ` einen echten Zuwachs liefert.
* **Folge:** Schwellenaussagen der Form `≥ gap` sind in `f32` mit einem
  Rundungsfehler zu lesen. Eine *Präzisionsanlage* in den Beweisen (etwa
  `gap ≥ 10⁻⁶`) ist derzeit **nicht** formalisiert.

### Die Annahme A2 in der Rust-Konfiguration

`A2` (`rho · peak ≥ theta`) ist im Rust-Code **nicht** als Invariante
hinterlegt. Sie ist eine *Randbedingung der Parametrierung*. Das ist ein
konkreter, übertragbarer Befund: Wenn die aktuelle Konfiguration die Spur
nicht über die Depressionsschwelle hebt, dann ist die Erhaltung der zuerst
gelernten Assoziation in NERVA **nicht** zu erwarten — unabhängig davon, ob
der Meilenstein im Modell gelingt.

Die Prüfung der aktuellen Parameterwerte ist Teil des Experiments E-3/E-4.

### Die Annahme A9 in der Rust-Konfiguration

`A9` (`theta > 0`) ist im Rust-Code nicht als Invariante hinterlegt. `theta`
ist eine Konfigurationsgröße der BCM-artigen Regel. Der Grenzfall
`theta = 0` ist in der Modellparameterisierung (`Research.Tam.Params.Valid`)
zwar zugelassen, er ist aber ein **Entartungsfall**: ohne Depression kann der
Kanal nicht vergessen. Für die Übertragbarkeit von `LR-0011` ist deshalb
entscheidend, dass die produktive Konfiguration `theta > 0` verwendet.

### Die Kanalkopplung im Rust-Netzwerk

`Research.Model.Coupling` zeigt, dass die Lernkanäle in einem Modell mit
gemeinsamem postsynaptischem Antrieb gekoppelt sind. Für NERVA ist das die
naheliegendste Stelle, an der sich die Frage stellt, ob die Kanäle praktisch
unabhängig lernen: mehrere Neuronentypen, die auf gemeinsame postsynaptische
Ziele projizieren, zeigen genau diese Kopplung.

Diese Prüfung ist **offen** und gehört zum Experiment E-7/E-8. Sie ist
wichtig, weil `ChannelIndependence` derzeit *nicht* erfüllt ist — im Modell
wie möglicherweise auch in der Bibliothek. Ein positiver Befund wäre kein
Fehler der Bibliothek, sondern eine Klarstellung darüber, welche zusätzliche
Forderung (Kandidat M-9) für G3 und G5 nötig ist.

### Die Zuordnung Reiz → Gedächtniskanal

Das TAM-Modell ordnet den Reiz `.a` dem Kanal `wA` und `.b` dem Kanal `wB` zu
— strukturell, nicht gelernt. Das ist als *mathematisches Grundlagenmodell*
legitim, aber es ist ausdrücklich **keine** Aussage über NERVA: die Bibliothek
kennt keine Vorab-Zuordnung von Reiz zu Kanal. Die Stufe 04 der Leiter
(siehe [`../reachability/`](../reachability/)) untersucht genau diese
Zuordnung. Solange sie offen ist, gilt: **kein** Ergebnis dieses
Forschungsbereichs, das den Meilenstein betrifft, ist auf NERVA übertragbar —
nicht nur mangels Experiment, sondern auch mangels existierender
Zuordnungssemantik.

### Die harte Klemmung im Modell vs. die Produktivregel

Das TAM-Modell verwendet `clamp 0 wMax`; die Bibliothek verwendet die weiche
Landung. `Research.Model.SoftLanding` überbrückt genau diese Lücke *im
Modell*. Was dadurch **nicht** überbrückt ist: die vollständige Dynamik der
Bibliothek (Homöostase, Wettbewerb, Dämpfung, mehrere Neuronentypen).

### Kein Experiment vorhanden

Bis die Experimente E-1 bis E-8 aus [`../experiments/`](../experiments/)
vorliegen, ist **keine** Aussage dieses Forschungsbereichs als Aussage über
NERVA übertragbar. Die formalen Ergebnisse gelten für die formalisierten
Modelle.

## Konsequenz für die Bibliothek

Aus den bisherigen Ergebnissen folgt **keine** Änderung an der produktiven
Rust-Bibliothek (SPEC §12). Die mathematische Verbesserung — etwa die
Einführung der weichen Landung — ist nicht automatisch eine funktionale
Verbesserung; sie ist erst dann eine, wenn das entsprechende Experiment die
funktionale Wirkung bestätigt.

## Versionen

* Lean: `leanprover/lean4:v4.36.0`
* Mathlib: `v4.36.0` (siehe `lake-manifest.json`)
* Rust-Bibliothek: `main/NERVA/`, Git-Stand `455a1e4`

## Unabhängige Prüfung gelernter Programme

[Discovery](../lean/Research/Model/Discovery.lean) beweist aufgabenunabhängige
Aussagen über die Verkleinerung der Kandidatenmenge und den zeitlichen Code.
[FrozenPrograms](../lean/Research/Model/FrozenPrograms.lean) enthält den
einseitigen Export eines gespeicherten Versuchs. Die [Kontrolle](CheckDiscovery.lean)
beweist für diesen Export die Mengenregel, den logischen Schluss, das
Listenmaximum, die zusammengesetzte Aufgabe und die drei vorgeschlagenen
Gleichungen. Die Aussagen über Listen gelten einschließlich der leeren
Liste. Aus der Regelgültigkeit folgt keine Aussage über den Lernmechanismus.

Aus dem Repository-Stamm führt `python3 research/validation/check_discovery.py`
die Kontrolle aus. Der Test verändert fünf Kopien im Arbeitsspeicher und
verlangt, dass Lean alle fünf verwirft. Er schreibt nichts in den
Lernspeicher. Die Übersetzung aus der kleinen Programmsprache und die
Gleitkomma-Dynamik von NERVA sind nicht formal verifiziert.

## Korrekturen nach dem Neuladen

[CheckRevision](CheckRevision.lean) beschreibt die Bedingung, unter der
eine Ausleseschwelle genau die mit sämtlichen Beobachtungen verträglichen
Vorschläge erkennt. Wenn kein früherer Vorschlag mehr passt, muss ein
akzeptiertes Programm aus der Erweiterung stammen und trotzdem alle
früheren Beobachtungen erklären.

Der [eingefrorene Lauf](../lean/Research/Model/FrozenLab.lean) stammt
aus [vier Dateien im Modell-Repo](https://github.com/SirGator/NERVA_Modell/tree/da6967b/research/discovery/lab/frozen).
Ihr gemeinsamer Fingerabdruck steht im Kopf des Exports.
[CheckLab](CheckLab.lean) beweist die Rechteck- und Treppenformeln, alle
24 ausgegebenen Gleichungen einschließlich ihrer äquivalenten Varianten,
sechs Bedingungsketten, die beiden Scanrichtungen und die Stapelbildung.
Die Aussagen betreffen die exportierten Ausdrücke. Ob die Bedingungen
aus den Daten eindeutig identifizierbar waren und ob jede physische
Welt korrekt modelliert ist, muss separat untersucht werden.
