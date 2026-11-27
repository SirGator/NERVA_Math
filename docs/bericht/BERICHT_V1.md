# Bericht V1 — formale Prüfung der NERVA-Regeln

| Feld | Angabe |
| --- | --- |
| Version | **V1.0** |
| Stand | 25.11.2026 |
| Gegenstand | Regeln der Rust-Library [`../../main/NERVA/`](../../../main/NERVA/README.md) |
| Umfang | 10 Lean-Module, 113 vollständig bewiesene Sätze, 0 unvollständige Beweise |
| Prüfbefehl | [`../../main/check.sh`](../../../main/check.sh) |
| Umsetzungsstand | Die vier Befunde sind am **25.11.2026** in der Rust-Library behoben ([Fixes V1](../fixes/FIXES_V1.md)). |
| Maßgebliches Dokument | [`../LEAN.md`](../LEAN.md) |
| Änderungen | [`../fixes/FIXES_V1.md`](../fixes/FIXES_V1.md) |

## Fragestellung

1. Sind die in der Rust-Bibliothek zugesicherten Eigenschaften der Lern-, Wartungs- und
   Dynamikregeln mathematisch haltbar?
2. Verhalten sich die Regeln so, wie die Dokumentation behauptet?
3. Lässt sich die Mathematik der Regeln verbessern, ohne die Randbedingungen des
   Projekts (nur lokale Information, kein globaler Verlust, keine Rückpropagation)
   aufzugeben?

## Aufbau

Die Prüfung ist ein eigenständiges Lean-4-Projekt unter
[`NERVA_lean/`](../../../main/README.md) mit Mathlib. Die Module folgen der Schichtung
der Rust-Bibliothek; jede Regel wurde zuerst als Definition übernommen, danach ihre
Zusicherungen als Lean'sche Sätze bewiesen.

| Modul | Rust-Gegenstück | Sätze |
| --- | --- | --- |
| `NERVA.Basic` | `src/primitives/*`, `src/config/*` | 10 |
| `NERVA.Decay` | `src/math/decay.rs` | 14 |
| `NERVA.Dynamics` | `src/core/dynamics.rs` | 10 |
| `NERVA.STDP` | `src/learning/pair_stdp.rs` | 18 |
| `NERVA.WeightUpdate` | `src/primitives/weight.rs`, `src/learning/bounds.rs`, `src/learning/weight_update.rs` | 10 |
| `NERVA.Utility` | `src/learning/utility.rs`, `src/development/pruning.rs` | 8 |
| `NERVA.Homeostasis` | `src/learning/homeostasis.rs` | 9 |
| `NERVA.Competition` | `src/learning/competition.rs` | 6 |
| `NERVA.Events` | `src/runtime/scheduler.rs`, `src/runtime/simulation.rs` | 10 |
| `NERVA.Improvements` | — | 18 |

Fließkommazahlen werden auf `ℝ` abstrahiert, Simulationszeit als `Nat` in
Mikrosekunden. Damit sind die diskreten Invarianten darstellungsunabhängig exakt
bewiesen; die analytischen Aussagen gelten auf der reellen Ebene.

## Kontrollen

| Kontrolle | Ergebnis |
| --- | --- |
| `lake build` (alle Module) | erfolgreich, ohne Fehler |
| Suche nach `sorry`/`admit` | keine Treffer |
| `#print axioms` der Kernsätze | nur `propext`, `Classical.choice`, `Quot.sound` |
| Gegentest: Annahme widerlegt | die vier Befunde sind je durch einen konstruktiven Widerspruch belegt |

Die Prüfung ist reproduzierbar: `lake update` holt die festgeschriebene
Mathlib-Version `v4.36.0`, danach arbeitet der Aufruf offline.

## Ergebnisse

### Bestätigte Zusicherungen

Die zugesicherten Eigenschaften der Bibliothek halten der Prüfung stand. Beispiele:

* **Analytische Fortschreibung** — Abklingfaktoren liegen in `(0,1]`, sind monoton in
  Zeit und Zeitkonstante, das Gleichgewicht des LIF-Schritts ist Fixpunkt, und der
  Zeitverlauf hängt nur von der verstrichenen Simulationszeit ab
  (`decayTowards_split`, `lifAdvance_split`). Damit ist die Zusage „2 oder 200
  Zwischenereignisse haben denselben Effekt" für die Neuronendynamik belegt.
* **Feuern** — während der Refraktärzeit wird nicht gefeuert, nach einem Spike ist die
  Zelle gesperrt, und der berechnete Überschreitungszeitpunkt bei konstanter Treibung
  ist exakt (`lifPotentialAt_crossing`).
* **Lernen** — LTP hebt an, LTD senkt ab, außerhalb des STDP-Fensters wird nicht
  gelernt, das Gewicht bleibt im erlaubten Intervall und nie negativ.
* **Publikation** — Erhaltungssatz: Gewicht, Rest und abgeschnittener Anteil
  ergeben zusammen die alte Masse; abgeschnittene Masse wird nicht zu späterer
  Schuld (`publish_conservation`, `publish_clipped_not_carried`).
* **Nutzbarkeit** — das Gedächtnis nimmt monoton ab, eine Probe, die den aktuellen
  Wert nicht übersteigt, erhöht ihn nicht, und die analytische Kreuzungszeit der
  Pruning-Regel ist exakt (`utilityAtReal_crossing`).
* **Ablauf** — die Scheduler-Ordnung ist strikt und total, die Simulationszeit steigt
  monoton, ein Impuls trifft strikt nach seiner Emission ein, und die Reihenfolge
  gleichzeitig eingetroffener Beiträge ist ohne Bedeutung.

Der vollständige Katalog steht in [`../LEAN.md`](../LEAN.md#theoremkatalog).

### Befunde

Vier Regeln erfüllen ihre dokumentierte Zusage nicht. Alle vier sind inzwischen
behoben ([Fixes V1](../fixes/FIXES_V1.md)); die folgenden Beschreibungen beziehen
sich auf den geprüften Stand *vor* der Korrektur.

| Nr. | Befund | Beweis | Auswirkung |
| --- | --- | --- | --- |
| 1 | Die Ratenkorrektur des Pair-STDP ist **nicht erwartungstreu** | `NERVA.STDP.expectedUpdate_eq`, `expectedUpdate_pos_of_pos` | Es bleibt ein Drift `A·K·e^{-λW}`; die Gewichte wachsen im Mittel auch ohne Lernsignal. |
| 2 | Die harte Beschneidung **quantisiert den Lerndruck** | `NERVA.WeightUpdate.applyDelta_quantizes` | Die Regel erfährt nicht mehr, wie stark der Druck war. |
| 3 | Die Homöostase **springt am Feuerratenziel** um `k·(i*−ī)` | `NERVA.Homeostasis.excessFiringPenalty_jump` | Der lokale Zustand kann unstetig springen. |
| 4 | Der Wettbewerbsrückfall **belebt tote Synapsen wieder** | `NERVA.Competition.fallbackShare_pos` | Ein auf `0` gesetztes Gewicht kann zurückgewonnen werden. |

Die Herleitung der Befunde mit Formeln steht in
[`../LEAN.md`](../LEAN.md#befunde), die konkreten Korrekturvorschläge in
[`../fixes/FIXES_V1.md`](../fixes/FIXES_V1.md#teil-c-vorgeschlagene-korrekturen-an-der-rust-library).

### Verbesserungen

Zu jedem Befund ist eine Verbesserung formalisiert und bewiesen
(`NERVA.Improvements`):

| Verbesserung | Nachgewiesene Eigenschaft | Satz |
| --- | --- | --- |
| weiche Landung der Gewichtsänderung | grenzenerhaltend, strikt monoton, 1-Lipschitz, einfrierend | `softUpdate_mem`, `softUpdate_strict_up`, `softStepUp_lipschitz`, `softUpdate_zero` |
| bedingte Ratenkorrektur | Erwartungswert der Aktualisierung exakt null | `expectedUpdate_eq_zero_with_conditional_correction` |
| stetiges STDP-Fenster | Aktualisierung stetig im Zeitabstand, höchstens so groß wie die harte Maske | `continuous_smoothedStdpDelta`, `smoothWindow_le_hard` |
| stetige Homöostase, wirksames Wettbewerbsbudget | Wartungsrate stetig, keine Wiederbelebung, Budgeterhaltung und Ordnungserhaltung | `continuous_smoothedIntrinsicRate`, `effectiveBudget_no_fallback`, `projectLinear_sum`, `projectLinear_order` |

## Aussagegrenzen

* Die Beweise gelten auf `ℝ`. Bitgenauigkeit, Rundung und Überlaufverhalten der
  `f32`-Rechnung sind damit **nicht** abgedeckt.
* Formalisiert sind Regeln, nicht die Implementierung: der Scheduler als
  Datenstruktur, die Schichtengrenzen zwischen `core` und `compute`, die
  CUDA-Variante und die Architekturtests sind nicht Teil dieser Prüfung.
* Konvergenz und Stabilität des Lernprozesses sind nicht formalisiert und im
  Projektaufbau auch nicht formalisierbar: das Lernen ist ausdrücklich lokal und ohne
  globales Verlust. Geprüft sind ausschließlich lokale Invarianten.
* Ein formaler Beweis ersetzt keinen Messbefund. Die Wirkung der Verbesserungsvorschläge
  auf das Verhalten des Modells ist experimentell zu prüfen, insbesondere der
  Abbau des Restdrifts aus Befund 1.

## Nächste Schritte

| Priorität | Schritt | Ort |
| --- | --- | --- |
| 1 | **erledigt**: bedingte Ratenkorrektur in `pair_stdp.rs` | `NERVA/src/learning/pair_stdp.rs` |
| 2 | **erledigt**: weiche Landung der Gewichtsänderung | `NERVA/src/learning/bounds.rs` |
| 3 | **erledigt**: geglätteter Homöstase-Übergang | `NERVA/src/learning/homeostasis.rs` |
| 4 | **erledigt**: wirksames Wettbewerbsbudget ohne Wiederbelebung | `NERVA/src/learning/competition.rs` |
| 5 | **erledigt**: stetige Fenstermaske | `NERVA/src/learning/pair_stdp.rs` |
| 6 | offen: Befund 1 im Modell messen (Gewichtsdrift ohne Lernsignal) | `NERVA_Modell/research/` |
| 7 | offen: Wirkung der Regeländerungen im kontrollierten Versuch abgleichen | `NERVA_Modell/research/` |
| 8 | offen: Formalisierung auf `f32`-nahe Bedingungen ausweiten | `NERVA_lean/NERVA/Basic.lean` |

## Verwandte Dokumente

* [Maßgebliches Dokument der formalen Prüfung](../LEAN.md)
* [Fixes und Änderungen](../fixes/FIXES_V1.md)
* [Rust-Library](../../../main/NERVA/README.md)
* [Projektstartseite](../../../main/README.md)
