# Fixes V1 — was geändert wurde

| Feld | Angabe |
| --- | --- |
| Version | **V1.0** |
| Stand | 25.11.2026 |
| Bezug | [Bericht V1](../bericht/BERICHT_V1.md) |
| Umfang | Teil A: angelegte und geänderte Dateien · Teil B: Korrekturen an den Beweisen · Teil C: umgesetzte Korrekturen an der Rust-Library · Teil D: offene Punkte |
| Stand der Umsetzung | C1–C5 sind am **25.11.2026** in `NERVA` umgesetzt und in `NERVA_Modell` nachgezogen. |

Dieses Dokument hält fest, **was geändert wurde**. Teil A und B beschreiben den
tatsächlichen Stand dieser Arbeit. Teil C beschreibt die Korrekturen, die am
25.11.2026 in der Rust-Library **umgesetzt** wurden; Teil D nennt offene Punkte.

## Teil A — Angelegte und geänderte Dateien

### Neu: das Verifikationsprojekt

| Pfad | Art | Inhalt |
| --- | --- | --- |
| `NERVA_lean/lean-toolchain` | neu | feste Toolchain `leanprover/lean4:v4.36.0` |
| `NERVA_lean/lakefile.lean` | neu | Mathlib-Abhängigkeit (`v4.36.0`), Bibliothek `NERVA` mit Untermodulen |
| `NERVA_lean/lake-manifest.json` | neu, generiert | aufgelöste Abhängigkeitsstände |
| `NERVA_lean/NERVA.lean` | neu | Wurzelmodul; bindet alle zehn Module ein |
| `NERVA_lean/NERVA/Basic.lean` | neu | Zeit, Polarität, Gewichtsmagnitude, Grenzwerte, Konfigurationsaxiome (10 Sätze, 218 Zeilen) |
| `NERVA_lean/NERVA/Decay.lean` | neu | Abklingfaktor, LIF-Schritt, räumliche Dämpfung (14 Sätze, 186 Zeilen) |
| `NERVA_lean/NERVA/Dynamics.lean` | neu | Gleichgewicht, Membranfortschreibung, Schwelle, Refraktärzeit (10 Sätze, 231 Zeilen) |
| `NERVA_lean/NERVA/STDP.lean` | neu | STDP-Kern, stetige Fenstermaske, maskierte Ratenkorrektur samt Erwartungswertanalyse (36 Sätze, 662 Zeilen) |
| `NERVA_lean/NERVA/WeightUpdate.lean` | neu | Beschneidung, weiche Landung, Publikation mit Rest (14 Sätze, 261 Zeilen) |
| `NERVA_lean/NERVA/Utility.lean` | neu | Nutzbarkeitsgedächtnis, analytische Kreuzungszeit (8 Sätze, 134 Zeilen) |
| `NERVA_lean/NERVA/Homeostasis.lean` | neu | Zelluläre und strukturelle Wartung (9 Sätze, 250 Zeilen) |
| `NERVA_lean/NERVA/Competition.lean` | neu | Eingehendes Budget, Wettbewerbsprojektion (8 Sätze, 116 Zeilen) |
| `NERVA_lean/NERVA/Events.lean` | neu | Ereignisordnung, Kausalität, gleichzeitige Beiträge (10 Sätze, 139 Zeilen) |
| `NERVA_lean/NERVA/Improvements.lean` | neu | die formalisierten Verbesserungen (4 Sätze, 139 Zeilen) |
| `NERVA_lean/check.sh` | neu | übersetzt alle Module, meldet `sorry`/`admit`, bricht beim ersten Fehler ab |
| `NERVA_lean/README.md` | neu | technischer Überblick des Projekts |
| `NERVA_lean/docs/README.md` | neu | Übersicht dieses Dokumentationsordners |
| `NERVA_lean/docs/LEAN.md` | neu | maßgebliches Dokument: Aufbau, Theoremkatalog, Befunde, Verbesserungen, Vorgehen beim Erweitern |
| `NERVA_lean/docs/bericht/BERICHT_V1.md` | neu | dieser Berichtsstand |
| `NERVA_lean/docs/fixes/FIXES_V1.md` | neu | diese Änderungsübersicht |

### Geändert: bestehende Dokumente

| Pfad | Änderung |
| --- | --- |
| `main/README.md` | Zeile „Lean-Verifikation" in der Einstiegstabelle ergänzt; Zeile in der Projektaufbautabelle ergänzt; eigener Prüfabschnitt für `./NERVA_lean/check.sh` |
| `main/docs/Doku/README.md` | Zeile „Formale Prüfung der neuronalen Regeln" in der Anleitungsübersicht ergänzt |
| `NERVA_lean/docs/LEAN.md` | Verweise nach der Neuordnung auf die neuen Pfade korrigiert (`../../NERVA/`, `../../docs/Doku/`, `../README.md`) |

### Geändert: die Rust-Library und das Modell

| Pfad | Änderung |
| --- | --- |
| `main/NERVA/src/config/learning.rs` | neues Feld `transition_width` in `HomeostasisConfig` (Prüfung, Vorgabe `1.0`) |
| `main/NERVA/src/learning/bounds.rs` | `soft_update` (weiche Landung) als Regel; die harte Klemmung bleibt als `clamp` Vergleichsmaßstab |
| `main/NERVA/src/learning/weight_update.rs` | Publikation über die weiche Landung; der abgeschnittene Anteil erfasst jetzt auch die Dämpfung |
| `main/NERVA/src/learning/pair_stdp.rs` | bedingte Ratenkorrektur; stetige Fenstermaske (`window_mask`) |
| `main/NERVA/src/learning/homeostasis.rs` | geglätteter Übergang am Feuerratenziel (`smooth_gate`) |
| `main/NERVA/src/learning/competition.rs` | wirksames Budget (`effective_budget`) ohne Rückfallverteilung |
| `main/NERVA/src/runtime/simulation/tests.rs`, `main/NERVA/src/runtime/competition_tests.rs` | Testanpassungen an die neuen Erwartungswerte |
| `main/NERVA/tests/pair_stdp.rs`, `tests/compute_regression.rs` | Testanpassungen; `compute_regression` kann die Referenz mit `NERVA_UPDATE_REFERENCE=1` gezielt migrieren |
| `main/NERVA/tests/fixtures/cpu_reference.txt` | **Fixture-Migration** vom 25.11.2026 (geprüfte Differenz, siehe unten) |
| `main/NERVA/docs/neuromodulation-verification.json` | Migrationsvermerk `rule_change_migration` mit Vorher-/Nachher-Hashes der geänderten Dateien |
| `main/NERVA/NERVA_SLICE_ARCHITECTURE.md`, `main/NERVA/docs/architecture.md` | Beschreibung der geänderten Regeln |
| `main/NERVA_Modell/Modell/src/model.rs` | `transition_width` in der Homöostase-Konfiguration; eine einzige Quelle für die Gewichtsobergrenze (`weight_upper_bound`) und die Grenzen des strukturellen Antriebs |
| `main/NERVA_Modell/Modell/src/model/config.rs`, `src/model/topology.rs` | Nutzung der zentralen Grenzen statt eigener Kopien |

### Fixture-Migration der CPU-Referenz

Die Referenz `tests/fixtures/cpu_reference.txt` ist ein *eingefrorenes Orakel*. Die
Regeländerungen verändern zwangsläufig die numerischen Werte. Die Migration wurde
deshalb ausdrücklich durchgeführt und geprüft:

* Auslöser: die fünf Regeländerungen aus Teil C.
* Betroffene Werte: Gewichte, übertragene Amplituden, Eingangsspuren,
  Membranpotentiale und das neue Homostase-Feld.
* Unverändert: Struktur des Zustands, Ereignisreihenfolge, Spike-Zahlen, Berichte,
  Zeitmarken und Uhren.
* Nachvollziehbarkeit: Vorher- und Nachher-Hash stehen in
  `docs/neuromodulation-verification.json` unter `rule_change_migration`. Die Datei
  wird nur mit `NERVA_UPDATE_REFERENCE=1` geschrieben, damit eine Migration eine
  bewusste Handlung bleibt.

### Weitere migrierte Referenzen

| Referenz | Änderung |
| --- | --- |
| `NERVA_Modell/research/tests/sensorimotor.rs` —Netz-Digests nach dem Training | Die erwarteten Digests von `trained_network_digest` und `final_network_digest` wurden für beide Größen (17 und 256 Neuronen) neu bestimmt. Der `initial_network_digest` ist unverändert und belegt, dass der Netzaufbau von den Regeländerungen nicht betroffen ist. |
| `NERVA/src/learning/weight_update.rs` —Buchhaltung der Massen | Im Modus `DirectF32` wird der Anteil, der die Grenzen verlässt, weiterhin als `clipped_delta` geführt; der übrige nicht realisierte Anteil (Rundung und Dämpfung) zählt als `rounding_error`. Im Modus `Accumulated` bleibt die Dämpfung im Rest und wird erneut angeboten, sodass die Massenbilanz exakt erhalten bleibt. |

## Teil B — Korrekturen an den Beweisen

Beim Formulieren und Beweisen haben sich in dieser Mathlib-Version
(`v4.36.0`) einige Eigenheiten gezeigt, die die Beweise prägen. Sie sind hier
festgehalten, weil sie beim Fortschreiben erneut auftreten.

| Beobachtung | Folge in den Beweisen |
| --- | --- |
| `≤` auf `ℝ` ist intern eine Disjunktion (`a < b ∨ a = b`) | Die Schreibweise `⟨a, b⟩` für ein Paar schlägt fehl; Beweise verwenden `constructor` mit `exact`. Betrifft `WeightUpdate`, `Improvements`, `Events`. |
| `∑ x in s, f x` wird nicht erkannt | Durch `∑ x ∈ s, f x` ersetzt. Betrifft `Competition`, `Events`. |
| `min_eq_right` und `max_eq_right` erwarten die kleinere bzw. linke Seite zuerst | Die Argumentreihenfolge wurde in jedem Satz einzeln geprüft. |
| `omega` sieht durch `abbrev SimTime := Nat` nicht hindurch | Aussagen über die Simulationszeit werden mit `Nat`-Lemmen geführt (`Nat.le_of_not_lt`, `Nat.lt_add_of_pos_right`, `Nat.sub_pos_of_lt`) statt mit `omega`. Betrifft `Events`, `Homeostasis`. |
| `Continuous.max` und `Continuous.min` nehmen das *größere* Argument zuerst | In `Improvements` entsprechend `Continuous.max hconst hsub` statt der umgekehrten Reihenfolge. |
| `if_pos` und `if_neg` sind überholt | Die Bedingungen in `WeightUpdate`, `Homeostasis` und `Improvements` werden deshalb über die Disjunktionsform `¬ (a ≤ b)` geführt; die Überholt-Warnungen sind folgenlos. |
| `Real.exp` und `Real.log` sind nicht berechenbar | Alle Module mit Exponentialanteilen stehen in einer `noncomputable section`. |
| `div_le_div_iff_of_pos_left` erwartet dieselben Zähler | Für Vergleiche mit gleichem Nenner wurde `div_le_div_iff_of_pos_right` verwendet (`STDP`, `Improvements`). |

Zwei Sätze wurden während der Umsetzung **korrigiert**, weil die erste Fassung eine
stärkere Aussage behauptete als bewiesen:

| Satz | Erstfassung | Korrektur |
| --- | --- | --- |
| `NERVA.Homeostasis.maintainIntrinsic_split` |_split-Invarianz ohne Voraussetzung zur Lage des Startwerts_ | Die Startlage `min ≤ i ≤ max` wurde als Voraussetzung aufgenommen; die Klemmung kann den Wert sonst verlassen. |
| `NERVA.WeightUpdate.applyDelta_zero` | „ohne Lerndruck ändert sich das Gewicht nicht" | Die Voraussetzung `b.min ≤ w ∧ w ≤ b.max` wurde ergänzt; außerhalb des Intervalls greift die Klemmung. |

## Teil C — Umgesetzte Korrekturen an der Rust-Library

Diese Änderungen sind am **25.11.2026 umgesetzt**. Jede nennt Ort, Wirkung, den
Lean-Satz, der die Wirkung belegt, und die Vorsicht, die bei der Umsetzung zu
beachten war.

### C1 — Ratenkorrektur des Pair-STDP: bedingten Erwartungswert verwenden

| Feld | Angabe |
| --- | --- |
| Status | **umgesetzt** in `pair_stdp.rs`, `RateCorrection::expectation` |
| Ort | `NERVA/src/learning/pair_stdp.rs`, `RateCorrection::expectation` |
| Problem | Die Korrektur zieht den unbedingten Erwartungswert `K` ab. Erwartungstreu ist nur der bedingte Wert `K/P` mit `P = 1 - e^{-λW}`. |
| Änderung | Den berechneten Mittelwert zusätzlich durch `(1 - exp(-rate * window_us))` teilen. |
| Wirkung | Die erwartete Gewichtsänderung ohne Lernsignal sinkt von `A·K·e^{-λW}` auf `0`. |
| Beleg | `NERVA.STDP.expectedUpdate_eq`, `expectedUpdate_pos_of_pos`, `NERVA.Improvements.expectedUpdate_eq_zero_with_conditional_correction` |
| Vorsicht | Für kleines `λW` ist der Nenner klein. In `f32` wird `1-e^{-λW}` über `expm1` gebildet, damit die Division nicht unterfließt; der bedingte Erwartungswert wird auf `1` begrenzt (mathematisch ist er nie größer). |
| Zusatz | Der bisherige Wert ist als *ungewichteter* Erwartungswert korrekt und sollte im Quelltext als solcher benannt werden, damit die Unterscheidung sichtbar bleibt. |
| Nachbesserung | Die Division durch `1 - e^{-λW}` setzt voraus, dass die Korrektur nur bei gefundenem Partner berechnet wird. Die Regel zieht sie aber an **jedem** Ereignis ab; die Division überkorrigiert deshalb. Behoben durch C6. |

### C2 — Gewichtsänderung: weiche Landung statt harter Klemmung

| Feld | Angabe |
| --- | --- |
| Status | **umgesetzt** als `WeightBounds::soft_update`; `apply_delta` ruft sie auf |
| Ort | `NERVA/src/learning/bounds.rs`, `WeightBounds::apply_delta` |
| Problem | Die Klemmung bildet alle Schritte jenseits der Grenze auf denselben Wert ab; der Lerndruck geht als Information verloren. |
| Änderung | Den Schritt mit `room * (1 - exp(-δ / room))` dämpfen, wobei `room = max - w` (nach oben) bzw. `w - min` (nach unten). |
| Wirkung | Die Aktualisierung bleibt im Intervall, ist strikt monoton im Lerndruck, 1-Lipschitz und lässt eingefrorene Gewichte eingefroren. |
| Beleg | `NERVA.WeightUpdate.applyDelta_quantizes` (Mangel), `NERVA.Improvements.softUpdate_mem`, `softUpdate_strict_up`, `softStepUp_lipschitz`, `softUpdate_zero`, `softUpdate_le_clamp` |
| Vorsicht | `1 - exp(-x)` verliert für kleines `x` Genauigkeit. Die Umsetzung nutzt `expm1`. Eine Grenze wird jetzt **asymptotisch** erreicht; die Tests wurden entsprechend auf „innerhalb der Grenze" umgestellt. Im Modus `Accumulated` bleibt der gedämpfte Anteil im Rest und wird erneut angeboten, sodass das Gewicht die Grenze über viele Schritte erreicht. |

### C3 — Homöostase: stetiges Gate statt Sprung

| Feld | Angabe |
| --- | --- |
| Status | **umgesetzt** als `smooth_gate` mit dem neuen Feld `transition_width` |
| Ort | `NERVA/src/learning/homeostasis.rs`, der Zweig `firing_avg > target_rate_hz` |
| Problem | Die Überschussstrafe springt am Feuerratenziel von `0` auf `k·(i* - ī)`. |
| Änderung | Den Indikator durch ein stetiges Gate `max 0 (min 1 (Δ/ε + 1/2))` ersetzen; `ε` gegen die Spurenzeitkonstante `τ_A` wählen. |
| Wirkung | Die Wartungsrate ist stetig in den lokalen Schätzungen; der Zustand springt nicht mehr. |
| Beleg | `NERVA.Homeostasis.excessFiringPenalty_jump` (Mangel), `NERVA.Improvements.continuous_smoothedIntrinsicRate`, `smoothGate_mem` |
| Vorsicht | Das Gate glättet auch die Verzögerung der Reaktion. `ε` so wählen, dass die Wartung nicht schneller reagiert als die Feuerspur selbst. Der Schalter am **Eingangsziel** bleibt hart, weil „Eingang reicht" und „Eingang fehlt" zwei verschiedene Diagnosen sind; der entsprechende Sprung bleibt damit bestehen und ist in der Lean-Formalisierung als solcher benannt. |

### C4 — Wettbewerb: kein Rückfall auf tote Synapsen

| Feld | Angabe |
| --- | --- |
| Status | **umgesetzt** als `effective_budget`; die Rückfallverteilung entfällt |
| Ort | `NERVA/src/learning/competition.rs`, `project`, Zweig `budget > 2 * positive` |
| Problem | Der Überschuss wird auch auf Gewichte `0` verteilt; tote Synapsen werden wiederbelebt. |
| Änderung | Das wirksame Budget auf `min(budget, 2 * positive)` begrenzen und den Rückfall entfallen lassen. Das Budget wird dann nicht mehr exakt erhalten, wohl aber die Kapazität eingehalten. |
| Wirkung | Keine Wiederbelebung; die Projektion erhält Budget, Reihenfolge und Nichtnegativität. |
| Beleg | `NERVA.Competition.fallbackShare_pos` (Mangel), `effectiveBudget_no_fallback`, `projectLinear_sum`, `projectLinear_no_revival`, `projectLinear_order` |
| Vorsatz | Der Verzicht auf die exakte Budgeterhaltung ist eine **bewusste** Änderung der Zusage. Sie ist im Quelltext und in der Architekturdokumentation vermerkt. Die verbleibende Restdifferenz des Ereignisses bezieht sich jetzt auf das verteilte Budget. |

### C5 — STDP-Fenster: stetige Maske

| Feld | Angabe |
| --- | --- |
| Status | **umgesetzt** als `window_mask` (Taper über das letzte Sechzehntel des Fensters) |
| Ort | `NERVA/src/learning/pair_stdp.rs`, `within_window` und `pair_delta` |
| Problem | Die harte Fensterregel macht die Aktualisierung als Funktion des Zeitabstands unstetig. |
| Änderung | Die Maske `(max 0 (1 - Δt/W))²` verwenden und mit dem Kernel multiplizieren. |
| Wirkung | Die Aktualisierung ist stetig; sie ist nie stärker als die bisherige Regel. |
| Beleg | `NERVA.STDP.windowMaskReal`, `continuous_windowMaskReal`, `windowMaskReal_bounded`, `NERVA.Improvements.smoothedStdpDelta_le_hard` |
| Vorsatz | Für kleine Abstände sind beide Masken gleich; der Unterschied liegt am Fensterrand. Ein Wechsel ändert das Verhalten der bisherigen Versuche und ist mit den Ergebnissen abzugleichen. Die Ratenkorrektur bezog sich weiterhin auf den *ungeglätteten* Kern; im Taperbereich war sie deshalb zu groß. Das ist durch C6 behoben. |
| Korrektur | Die erste Fassung der Maske war am **Beginn des Taperbereichs** nicht stetig (Wert `1` sprang auf `0,0039`). Der Taper beginnt jetzt bei `1` und läuft auf `0` aus: `((W-Δt)/ε)²` mit `ε = W/16`. Damit stimmen die Zweige an beiden Grenzen überein (`windowTaper_start`, `windowTaper_end` in Lean). Der Fehler fiel beim Abgleich der Lean-Formalisierung mit der Implementierung auf. |

### C6 — Ratenkorrektur: derselbe Kernel wie die Regel

| Feld | Angabe |
| --- | --- |
| Status | **umgesetzt** als `masked_kernel_expectation` |
| Ort | `NERVA/src/learning/pair_stdp.rs`, `RateCorrection::expectation` |
| Problem | Die Regel wendet seit C5 den Kernel `M(t)·e^{-t/τ}` an; die Korrektur integrierte weiterhin den bloßen Kernel `e^{-t/τ}`. Zusätzlich teilte sie den Erwartungswert durch die Partnerwahrscheinlichkeit `1 - e^{-λW}`, obwohl die Regel die Korrektur an *jedem* Ereignis abzieht. |
| Änderung | Die Korrektur integriert den **maskierten** Kernel und wird nicht mehr durch die Partnerwahrscheinlichkeit geteilt. |
| Wirkung | Die erwartete Aktualisierung über den Hintergrund unabhängigen Feuern ist null. Vorher überkorrigierte die Korrektur: bei niedriger Rate (`λW` klein) um Größenordnungen, weil `K/P` bis `≈1` anwächst, während der Erwartungswert des maskierten Kerns klein bleibt. |
| Beleg | `NERVA.STDP.maskedKernelReal_le_kernel`, `maskedRateCorrection_le_unmasked`, `maskedRateCorrection_le_conditional`, `expectedUpdateMasked_eq_zero` |
| Vorsatz | Die Korrektur ist **optional** (`configure_pair_rate_correction`) und standardmäßig aus. Die normale STDP-Regel ist nicht betroffen. Der geschlossene Ausdruck (`masked_kernel_expectation`) nutzt die analytische Form des Tapers `∫₀¹ e^{-a·u}(1-u)² du`; für kleine `a` ist die Potenzreihe stabiler als die geschlossene Form. |
| Vorsatz | Die betroffenen Messergebnisse des Forschungs-Harness (Szenario `live_rate`, Politik „corrected") sind mit der neuen Korrektur neu zu erheben; die bisherigen Ergebnisse unter `research/results/**` beziehen sich auf die alte, überkorrigierende Korrektur. |

## Teil D — Offene Punkte

| Nr. | Punkt | Bezug |
| --- | --- | --- |
| 1 | Der **Schalter am Eingangsziel** der Homöostase springt weiterhin: „Eingang reicht" und „Eingang fehlt" sind zwei verschiedene Diagnosen. Eine Glättung würde beide Diagnosen vermischen und die dokumentierte Semantik aufweichen. Bewusst so belassen. | `NERVA/src/learning/homeostasis.rs` |
| 2 | ~~Die Ratenkorrektur bezieht sich auf den **ungeglätteten** Kern.~~ **Erledigt am 25.11.2026** durch C6: die Korrektur integriert jetzt den maskierten Kernel. | `NERVA/src/learning/pair_stdp.rs` |
| 3 | Die Neuordnung von `main/Doku` nach `main/docs/Doku` und von `main/Messungen` nach `main/docs/Messungen` hat Verweise in anderen Paket-READMEs zerstört. Die von dieser Arbeit betroffenen Verweise sind korrigiert; die übrigen betreffen `main/ARCHITECTURE.md`, `main/README.md`, `main/NERVA/README.md`, `main/NERVA_Modell/**` und sind noch zu bereinigen. Nach dem Stand vom 25.11.2026 meldet `python3 tools/check_links.py` noch 32 zerstörte Verweise in 14 Dateien; keiner davon liegt in diesem Projekt. | `python3 tools/check_links.py` |
| 4 | Die Wirkung der Regeländerungen auf das Modellverhalten ist **nicht gemessen**. Insbesondere der Abbau des Restdrifts aus Befund 1, die neue Korrektur aus Befund 5 und der Wegfall der Wiederbelebung im Wettbewerb gehören in kontrollierte Versuche. | [Bericht V1, nächste Schritte](../bericht/BERICHT_V1.md#nächste-schritte) |
| 5 | Die Prüfung gilt auf `ℝ`. Eine `f32`-nahe Formalisierung (etwa über einen Intervalltyp) steht aus. | [`../LEAN.md`](../LEAN.md#grenzen-der-aussagekraft) |
| 6 | Die Konfigurationsgrenzen aus `src/config/` sind als Axiome festgehalten, aber nicht als Sätze über die Rust-Konfiguration nachgewiesen. | `NERVA.Basic` |
| 7 | Die CUDA-Variante der Membranfortschreibung ist nicht formalisiert; sie ist im Projekt eine numerische Reimplementierung derselben Kerne. | `NERVA/docs/architecture.md` |
| 8 | Der **geschlossene Ausdruck** der Korrektur (`masked_kernel_expectation`) ist in Lean nicht als geschlossene Form bewiesen, sondern nur als Integral. Die Rust-Formel wird durch einen numerischen Vergleich gegen die Quadratur des maskierten Integrals geprüft. | `NERVA/src/learning/pair_stdp.rs` |

## Verwandte Dokumente

* [Bericht V1](../bericht/BERICHT_V1.md)
* [Maßgebliches Dokument der formalen Prüfung](../LEAN.md)
* [Komponenten-README](../../../main/README.md)
