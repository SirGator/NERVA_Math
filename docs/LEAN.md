# Formale Verifikation der neuronalen Regeln (Lean 4)

Dieses Dokument ist das maßgebliche Dokument für die formale Prüfung der NERVA-Regeln.
Es beschreibt Aufbau, Prüfablauf, Theoremkatalog, Befunde und Verbesserungsvorschläge.
Der Quellcode liegt in [`../`](../README.md).

Die Verifikation ersetzt keinen Versuch und keinen Messbefund. Sie prüft die
*Regeln* des neuronalen Akteurs auf ihre mathematischen Zusicherungen und benennt
Stellen, an denen die Implementierung hinter der behaupteten Eigenschaft
zurückbleibt.

## Zweck und Geltungsbereich

| Fragestellung | Antwort |
| --- | --- |
| Sind die in der Rust-Bibliothek zugesicherten Eigenschaften mathematisch haltbar? | Ja, soweit sie in [NERVA](https://github.com/SirGator/NERVA/blob/main/README.md) dokumentiert sind; die geprüften Sätze sind in [Theoremkatalog](#theoremkatalog) gelistet. |
| Verhalten sich die Regeln so, wie die Dokumentation behauptet? | Fünf Stellen wichen ab; sie sind in [Befunde](#befunde) mit Beweis und Konsequenz beschrieben. Vier davon sind am 25.11.2026 behoben, die fünfte (die Ratenkorrektur gegen die stetige Fenstermaske) ist am 25.11.2026 behoben worden. |
| Lässt sich die Mathematik verbessern? | Ja; vier belegte Verbesserungsvorschläge stehen in [Verbesserungen](#verbesserungen). |
| Wird das Lernen insgesamt konvergieren? | Das ist eine offene Netzwerkfrage. Der [Referenzbereich](../reference/reports/LR-0013.md) beweist die Konvergenz eines externen Scores für eine ausdrücklich spezifizierte Referenzdynamik. |

Nicht Bestandteil der Verifikation: die Bitgenauigkeit der `f32`-Rechnung, die
Schichten der Architektur (`compute` gegen `core`), der CUDA-Pfad sowie
Konvergenz- und Stabilitätsaussagen über das Gesamtsystem.

## Voraussetzungen und Prüfablauf

Benötigt wird die Lean-Toolchain `leanprover/lean4:v4.36.0` aus
[`elan`](https://elan.lean-lang.org/). Mathlib wird in der im Projekt
festgeschriebenen Version `v4.36.0` über Git bezogen.

```bash
# einmalig: Toolchain und Abhängigkeiten
elan toolchain install leanprover/lean4:v4.36.0
cd NERVA_Math
lake update

# laufend: alles übersetzen und prüfen
./check.sh
```

`check.sh` übersetzt die Regelbibliothek, die Wissensbibliothek, die Forschungsmodelle
und die mathematischen Referenzen.
Es führt die Beweistests aus, prüft das Vorkommen von `sorry` und `admit` und
bricht beim ersten Fehler ab. Der Aufruf erzeugt Builddateien im Verzeichnis
`.lake/` und verändert keine Messdaten. Die Lean-Prüfung läuft unabhängig von den
Rust-Tests in der getrennten NERVA-Bibliothek.

Zum Nachvollziehen einzelner Sätze:

```bash
cd NERVA_Math
lake env lean --stdin <<'LEAN'
import NERVA.Learning.STDP
#check NERVA.expectedUpdate_eq
#print axioms NERVA.expectedUpdate_eq
LEAN
```

`#print axioms` zeigt für jeden Satz nur `propext`, `Classical.choice` und
`Quot.sound`. Ein `sorryAx` würde einen unvollständigen Beweis verraten.

## Abstraktionsebene

Die Rust-Bibliothek rechnet in `f32`. Die Verifikation arbeitet auf `ℝ`:

* **Diskrete Invarianten** — Grenzwerte, Vorzeichen, Budgeterhaltung,
  Reihenfolgeunabhängigkeit, Determinismus — sind darstellungsunabhängig und
  werden exakt bewiesen.
* **Analytische Aussagen** — Abklingen, LIF-Lösung, STDP-Kernel, Nutzbarkeit,
  Kreuzungszeit — gelten auf der exakten reellen Ebene. Die endliche
  `f32`-Genauigkeit ist damit *nicht* abgedeckt; sie bleibt eine Eigenschaft der
  numerischen Schicht und ist mit den vorhandenen Regressions-Fixtures zu prüfen.

Weitere Festlegungen:

* Simulationszeit ist `Nat` in Mikrosekunden (`NERVA.SimTime`). Es gibt keinen
  globalen Tick, nur Zeitstempel auf Ereignissen.
* Zeitkonstanten werden in derselben Einheit angegeben wie in Rust (µs); die
  zeitkontinuierlichen Formulierungen (`lifPotentialAt`, `utilityAtReal`,
  `stdpKernelReal`) rechnen in reeller Zeit.
* Schwellen-, Grenzwert- und Vorzeichenaussagen nutzen `≤` auf `ℝ`. In dieser
  Mathlib-Version ist `ℝ.≤` intern eine Disjunktion; Beweise verwenden deshalb
  `exact` statt der `⟨…⟩`-Schreibweise.

## Aufbau der Module

Der produktive Bibliothekscode liegt unter [`src/NERVA/`](../src/NERVA/).
Die Sammlermodule `NERVA.Core`, `NERVA.Development`, `NERVA.Dynamics`,
`NERVA.Learning` und `NERVA.Runtime` erlauben gezielte Importe.
`import NERVA` bündelt alle fünf.

```mermaid
flowchart TD
    B[NERVA.Core.Basic] --> D[NERVA.Dynamics.Decay]
    D --> DY[NERVA.Dynamics.Membrane]
    D --> S[NERVA.Learning.STDP]
    B --> W[NERVA.Learning.WeightUpdate]
    D --> U[NERVA.Learning.Utility]
    D --> H[NERVA.Learning.Homeostasis]
    B --> C[NERVA.Learning.Competition]
    B --> E[NERVA.Runtime.Events]
    P[NERVA.Development.Ports] --> G[NERVA.Development]
    R[NERVA.Development.RelayPaths] --> G
    R --> A[NERVA.Development.EdgeInsertion]
    A --> G
    S --> I[NERVA.Learning.Improvements]
    W --> I
```

| Modul | Rust-Gegenstück | Inhalt |
| --- | --- | --- |
| `NERVA.Core.Basic` | `src/primitives/*`, `src/config/*` | Zeit, Polarität, Gewichtsmagnitude, Grenzwerte, Konfigurationsaxiome |
| `NERVA.Development.Ports` | Portbelegung im jeweiligen Modell | Mindestzahl vorhandener Zellen bei eindeutigen Port-IDs |
| `NERVA.Development.RelayPaths` | `src/training/neurogenesis.rs`, `src/training/pruning.rs` | Erreichbarkeit bei parallelen Relais und Kantenentfernung |
| `NERVA.Development.EdgeInsertion` | Abstraktes Graphmodell H104 | Erreichbarkeit beim Einfügen einer gerichteten Kante |
| `NERVA.Dynamics.Decay` | `src/math/decay.rs` | `exp(-Δt/τ)`, LIF-Schritt, räumliche Dämpfung |
| `NERVA.Dynamics.Membrane` | `src/core/dynamics.rs` | Gleichgewicht, Membranfortschreibung, Schwelle, Refraktärzeit |
| `NERVA.Learning.STDP` | `src/learning/pair_stdp.rs` | STDP-Kern, stetige Fenstermaske, maskierte Ratenkorrektur und ihre Erwartungswertanalyse |
| `NERVA.Learning.WeightUpdate` | `src/primitives/weight.rs`, `src/learning/bounds.rs`, `src/learning/weight_update.rs` | Beschneidung, Publikation mit Rest |
| `NERVA.Learning.Utility` | `src/learning/utility.rs`, `src/development/pruning.rs` | Nutzbarkeitsgedächtnis, analytische Kreuzungszeit |
| `NERVA.Learning.Homeostasis` | `src/learning/homeostasis.rs` | Zelluläre und strukturelle Wartung |
| `NERVA.Learning.Competition` | `src/learning/competition.rs` | Eingehendes Budget, Wettbewerbsprojektion |
| `NERVA.Runtime.Events` | `src/runtime/scheduler.rs`, `src/runtime/simulation.rs` | Ereignisordnung, Kausalität, gleichzeitige Beiträge |
| `NERVA.Learning.Improvements` | — | die Eigenschaften der umgesetzten Verbesserungen |

**Namenskonvention.** Die erste Spalte nennt die Module unter `src/NERVA/`.
Die bisherigen Grund-, Dynamik-, Lern- und Laufzeitregeln verwenden den
Namespace `NERVA`. Der Satz `expectedUpdate_eq` aus `NERVA.Learning.STDP`
heißt in Lean `NERVA.expectedUpdate_eq`. Die Strukturregeln verwenden
`NERVA.Development` sowie die Unterräume `RelayPaths` und `EdgeInsertion`.

Die Module bilden die **am 25.11.2026 umgesetzten** Regeln ab: die weiche Landung
(`NERVA.Learning.WeightUpdate.softUpdate`), die stetige Fenstermaske
(`NERVA.Learning.STDP.windowMaskReal`), die maskierte Ratenkorrektur
(`NERVA.Learning.STDP.maskedRateCorrection`), das geglättete Homöstase-Gate
(`NERVA.Learning.Homeostasis.smoothGate`) und das wirksame Wettbewerbsbudget
(`NERVA.Learning.Competition.effectiveBudget`).

## Theoremkatalog

Die Angabe `Datei:Satz` verweist auf die Fundstelle im Quellcode. Alle Sätze sind
vollständig bewiesen.

### Grundlagen (`NERVA.Core.Basic`)

| Satz | Aussage | Rust-Bezug |
| --- | --- | --- |
| `elapsedSince_none_iff` | Dauer ist genau dann `none`, wenn die Zeit rückwärts läuft | `primitives/time.rs` |
| `Polarity.sign_ne_zero` | Das Vorzeichen ist fest und nie null | Grundregel 8 |
| `Weight.magnitude_nonneg` | Ein Gewicht ist nie negativ | `primitives/weight.rs` |
| `WeightBounds.clamp_mem` | Die Beschneidung landet im Intervall | `learning/bounds.rs` |
| `WeightBounds.clamp_mono`, `clamp_idem` | Beschneidung ist monoton und idempotent | `learning/bounds.rs` |

### Abklingen und LIF (`NERVA.Dynamics.Decay`, `NERVA.Dynamics.Membrane`)

| Satz | Aussage | Rust-Bezug |
| --- | --- | --- |
| `decayFactor_le_one`, `decayFactor_lt_one` | Abklingfaktor in `(0,1]` | `math/decay.rs` |
| `decayFactor_antitone`, `decayFactor_mono_tau` | monoton in Zeit und Zeitkonstante | `math/decay.rs` |
| `decayTowards_fixed` | Das Gleichgewicht ist Fixpunkt des LIF-Schritts | `math/decay.rs` |
| `decayTowards_contract` | Der Abstand zum Gleichgewicht schrumpft um `exp(-Δt/τ)` | `math/decay.rs` |
| `decayTowards_split` | **Zeit-Splitting-Invarianz**: ein Schritt über `e₁+e₂` gleich zwei Schritte | `core/dynamics.rs` |
| `distanceAttenuation_eq_one_iff` | Dämpfung `1` genau bei Abstand `0` | `math/decay.rs` |
| `lifAdvance_fixed`, `lifAdvance_split`, `lifAdvance_between`, `lifAdvance_mono` | Membranfortschreibung: Fixpunkt, Splitting-Invarianz, Bewegung zum Gleichgewicht, Monotonie | `core/dynamics.rs` |
| `lifPotentialAt_crossing` | **Exakter Überschreitungszeitpunkt** bei konstanter Treibung | `dynamics.rs::predicted_intrinsic_spike_at` |
| `effectiveThreshold`, `willFire_threshold` | effektive Schwelle `θ + T` | `core/dynamics.rs` |
| `willFire_refractory_false` | während der Refraktärzeit wird nicht gefeuert | `core/dynamics.rs` |
| `applySpike_refractory`, `applySpike_no_refire` | nach einem Spike ist die Zelle gesperrt | `core/dynamics.rs` |
| `applySpike_below_threshold` | nach Reset liegt das Potential unter der Schwelle | `core/dynamics.rs` |

### Lernen (`NERVA.Learning.STDP`, `NERVA.Learning.WeightUpdate`, `NERVA.Learning.Utility`)

| Satz | Aussage | Rust-Bezug |
| --- | --- | --- |
| `stdpKernel_le_one`, `stdpKernel_eq_one_iff` | Kern in `(0,1]`, genau bei coincidenten Spikes maximal | `learning/pair_stdp.rs` |
| `stdpKernel_antitone` | Kern fällt mit dem Zeitabstand | `learning/pair_stdp.rs` |
| `ltpDelta_nonneg`, `ltpDelta_pos` | LTP hebt an | `learning/pair_stdp.rs` |
| `ltdDelta_nonpos`, `ltdDelta_neg` | LTD senkt ab | `learning/pair_stdp.rs` |
| `stdpUpdate_none_of_gt_window` | außerhalb des Fensters wird **nicht** gelernt | `pair_stdp.rs::within_window` |
| `windowMaskReal_bounded` | die Fenstermaske liegt für jeden Zeitabstand in `[0,1]` | `pair_stdp.rs::window_mask` |
| `continuous_windowMaskReal` | die Fenstermaske ist stetig in der Zeitdifferenz | `pair_stdp.rs::window_mask` |
| `maskedKernelReal_le_kernel` | die Regel wendet nie einen größeren Kernel an als `exp(-Δt/τ)` | siehe [Befund 5](#befund-5-die-ratenkorrektur-integriert-einen-anderen-kernel-als-die-regel-anwendet) |
| `rateCorrection_eq_expected_kernel` | die Ratenkorrektur **ist** der unbedingte Erwartungswert des **bloßen** Kerns | `pair_stdp.rs::expectation` |
| `poissonPartnerProbability` | Partnerwahrscheinlichkeit im Fenster `1 - e^{-λW}` | `pair_stdp.rs` |
| `expectedUpdate_eq`, `expectedUpdate_pos_of_pos` | Restdrift der NERVA-Korrektur | siehe [Befund 1](#befund-1-die-ratenkorrektur-ist-nicht-erwartungstreu) |
| `maskedRateCorrection` | **die Korrektur der Regel** ist der Erwartungswert des **maskierten** Kerns | `pair_stdp.rs::expectation` |
| `maskedRateCorrection_le_unmasked` | die Korrektur der Regel ist höchstens so groß wie die frühere | siehe [Befund 5](#befund-5-die-ratenkorrektur-integriert-einen-anderen-kernel-als-die-regel-anwendet) |
| `maskedRateCorrection_le_conditional` | die frühere bedingte Korrektur überkorrigierte | siehe [Befund 5](#befund-5-die-ratenkorrektur-integriert-einen-anderen-kernel-als-die-regel-anwendet) |
| `expectedUpdateMasked_eq_zero` | **die Regel ist erwartungstreu**: die Drift über den Hintergrund ist null | `pair_stdp.rs::pair_delta` |
| `applyDelta_mem`, `applyDelta_nonneg` | Gewicht bleibt im Intervall und nie negativ | `learning/bounds.rs` |
| `applyDelta_zero` | ohne Lerndruck ändert sich das Gewicht nicht | `learning/bounds.rs` |
| `applyDelta_quantizes` | **die harte Beschneidung quantisiert den Lerndruck** | siehe [Befund 2](#befund-2-die-harte-beschneidung-quantisiert-den-lerndruck) |
| `publish_mem`, `publish_change_in_bounds` | veröffentlichtes Gewicht und realisierter Schritt bleiben in den Grenzen | `learning/weight_update.rs` |
| `publish_conservation` | **Erhaltungssatz**: Gewicht + Rest + abgeschnittener Anteil = alte Masse | `learning/weight_update.rs` |
| `publish_clipped_not_carried` | abgeschnittene Masse wird **nicht** zu späterer Schuld | `weight_update.rs` (Test „clipped mass never becomes future debt“) |
| `utilityAt_nonneg`, `utilityAt_le` | Nutzbarkeit bleibt nichtnegativ und nimmt ab | `learning/utility.rs` |
| `utilityUpdate_eta_zero`, `utilityUpdate_eta_one` | Randfälle der Glättung | `learning/utility.rs` |
| `utilityUpdate_le_of_sample_le` | eine Probe, die den Wert nicht übersteigt, erhöht ihn nicht | `learning/utility.rs` |
| `utilityAtReal_crossing` | **die analytische Kreuzungszeit ist exakt** | `development/pruning.rs::below_threshold_crossing` |
| `crossingTime_pos`, `crossingTime_nonpos_of_le` | Lage der Kreuzungszeit relativ zur Evidenz | `development/pruning.rs` |

### Homöostase, Wettbewerb, Ereignisse (`NERVA.Learning.Homeostasis`, `NERVA.Learning.Competition`, `NERVA.Runtime.Events`)

| Satz | Aussage | Rust-Bezug |
| --- | --- | --- |
| `maintainIntrinsic_mem`, `maintainStructural_mem` | Klemmung erhält die Grenzwerte | `learning/homeostasis.rs` |
| `clamp_split_same_sign` | Projektionslemma hinter der Schrittunabhängigkeit | `learning/homeostasis.rs` |
| `maintainIntrinsic_split`, `maintainStructural_split` | **Schrittunabhängigkeit** bei eingefrorenen Schätzungen | `homeostasis.rs` („2 oder 200 Zwischenereignisse“) |
| `excessFiringPenalty_jump` | **Sprung der Wartungsrate am Feuerratenziel** | siehe [Befund 3](#befund-3-die-homöostase-springt-am-feuerratenziel) |
| `fallbackShare_pos` | **der Wettbewerbsrückfall belebt tote Synapsen wieder** | siehe [Befund 4](#befund-4-der-wettbewerb-belebt-tote-synapsen-wieder) |
| `effectiveBudget_le`, `effectiveBudget_no_fallback` | wirksames Budget bleibt in der Kapazität | Verbesserung zu Befund 4 |
| `projectLinear_sum` | **Budgeterhaltung** der proportionalen Projektion | `learning/competition.rs` |
| `projectLinear_no_revival` | **keine Wiederbelebung** | `learning/competition.rs` |
| `projectLinear_order` | **Ordnungserhaltung** | `learning/competition.rs` |
| `Event.lt_irrefl`, `lt_trans`, `lt_total` | Scheduler-Ordnung ist strikt und total | `runtime/scheduler.rs` |
| `Event.lt_time_le` | **Zeitmonotonie** der Verarbeitung | `runtime/scheduler.rs` |
| `arrivalTime_strict` | **Kausalität**: Ankunft strikt nach der Emission | `runtime/propagation.rs` |
| `batchSum_swap`, `batchSum_comm` | **Reihenfolge gleichzeitig eingetroffener Beiträge ist bedeutungslos** | `runtime/simulation.rs::process_batch` |

### Strukturänderungen (`NERVA.Development`)

`NERVA.Development.port_budget` gilt für beliebige Porttypen. Ordnet das
Modell jedem Port eine eigene vorhandene Zelle zu, gibt es mindestens so
viele Zellen wie Ports. Token wendet diesen Satz auf die disjunkte Summe
von Eingängen und Ausgängen an.

[`NERVA.Development.RelayPaths`](../src/NERVA/Development/RelayPaths.lean)
arbeitet mit gerichteten Kanten und festen IDs. Für ein bereits verbundenes
Paar $u\to v$ kommt ein frisches Relais $u\to r\to v$ hinzu. Start und Ziel
der betrachteten Wege sind bestehende Zellen.

| Satz | Aussage |
| --- | --- |
| `reachable_iff` | Erreichbarkeit entspricht einem Weg mit endlicher Kantenzahl. |
| `parallel_iff` | Bleiben die alten Kanten erhalten, ist die Erreichbarkeit über höchstens $k$ Kanten für jedes $k$ unverändert. |
| `Edit.no_shortcut`, `no_shorter_paths` | Bei zusätzlichem Pruning entstehen auch über mehrere Schritte keine kürzeren Wege. |
| `no_new_reachability` | Zuvor getrennte Ports bleiben in der betrachteten Richtung unerreichbar. |

[`NERVA.Development.EdgeInsertion`](../src/NERVA/Development/EdgeInsertion.lean)
untersucht in H104 das Einfügen genau einer gerichteten Kante $u\to v$.
Bleiben die bisherigen Kanten erhalten, ist $o$ von $i$ aus in höchstens
$k$ Kanten erreichbar, wenn und nur wenn eine der folgenden Bedingungen
gilt (`within_iff`).

* Schon der alte Graph enthält einen solchen Weg.
* Im alten Graphen gibt es Teilwege $i\leadsto u$ und $v\leadsto o$ mit
  höchstens $a$ und $b$ Kanten für ein Budget $a+1+b=k$. Ein Teilweg darf
  Länge null haben. Schleifen erfordern keine mehrfache Nutzung der neuen
  Kante, um das Ziel innerhalb des Budgets zu erreichen.

War $o$ vorher unerreichbar, sind die beiden Teilwege zusammen notwendig
und hinreichend für die neue Erreichbarkeit (`new_connection_iff`).
Selbst wenn gleichzeitig alte Kanten entfernt werden, muss jeder
Teilgraph, der die neue Verbindung ermöglicht, die zuvor fehlende Kante
$u\to v$ enthalten (`edge_required`). Das Entfernen eines Teilwegs kann
die Verbindung allerdings verhindern.

Token und Sensory können diese Sätze unter denselben Voraussetzungen
verwenden. Gezählt werden gerichtete Kanten. Signalstärken, Verzögerungen
und Aufgabenerfolg liegen außerhalb der beiden Graphmodelle.

## Befunde

Die folgenden Aussagen halten der Prüfung nicht stand. Jeder Befund nennt den
Beweis und die praktische Folge.

**Stand:** Die Befunde 1 bis 4 sind am 25.11.2026 in der Rust-Library behoben
([Fixes V1](fixes/FIXES_V1.md)). Befund 5 ist am 25.11.2026 bei der Prüfung der
stetigen Fenstermaske entstanden und ebenfalls behoben worden. Die Sätze zu den
befunden beschreiben deshalb jeweils den **Zustand vor** der Korrektur.

### Befund 1: Die Ratenkorrektur ist nicht erwartungstreu

NERVA zog in `RateCorrection::expectation` den Wert
`m = (λ/q)(1 - e^{-qW})` mit `q = λ + 1/τ` vom STDP-Kernel ab. Dieser Wert ist
laut `NERVA.Learning.STDP.rateCorrection_eq_expected_kernel` der **ungewichtete**
Erwartungswert des Kerns über das Fenster:

```
m = ∫₀^W λ·e^{-λt}·e^{-t/τ} dt
```

Der *bedingte* Erwartungswert — bedingt auf „Partner im Fenster gefunden" — ist
dagegen `m/P` mit der Partnerwahrscheinlichkeit `P = 1 - e^{-λW}`
(`NERVA.Learning.STDP.poissonPartnerProbability`). Weil Ereignisse ohne Partner im Fenster
gar kein Update auslösen, ergibt sich für die erwartete Gewichtsänderung:

```
E[Δw] = A·m·(1 - P) = A·m·e^{-λW} > 0
```

Beweis: `NERVA.Learning.STDP.expectedUpdate_eq` und
`NERVA.Learning.STDP.expectedUpdate_pos_of_pos`.

**Folge:** Die gelernten Verbindungen wuchsen im Mittel auch dann, wenn die
prä- und postsynaptischen Ereignisse unabhängig voneinander sind. Der Drift
verschwindet erst für ein unbegrenzt breites Fenster. Wer die Regel
unverändert einsetzt, muss mit einem permanent positiven Bias rechnen.

**Behoben:** Die Regel korrigiert inzwischen mit dem Erwartungswert genau des
Kernels, den sie anwendet (`NERVA.Learning.STDP.maskedRateCorrection`,
`NERVA.Learning.STDP.expectedUpdateMasked_eq_zero`).

### Befund 2: Die harte Beschneidung quantisiert den Lerndruck

`WeightBounds::apply_delta` schnitt jeden Schritt jenseits der Grenze auf
denselben Wert ab. Damit waren zwei verschiedene Lerndrücke nicht mehr
unterscheidbar (`NERVA.Learning.WeightUpdate.applyDelta_quantizes`).

**Folge:** Die Lernregel erfuhr nicht mehr, *wie stark* der Druck war. Ein
gesättigtes Gewicht und ein weit überschießender Lernimpuls waren für die
Regel gleichwertig; das Lernen „stößt" an der Grenze an, statt abzunehmen.

**Behoben:** Die Landung ist weich (`NERVA.Learning.WeightUpdate.softUpdate`); die harte
Klemmung bleibt nur als Vergleichsmaßstab.

### Befund 3: Die Homöostase springt am Feuerratenziel

Lag der Eingang unter dem Ziel, griff in `LocalHomeostasis::maintain` die
Überschussstrafe auf den intrinsischen Strom. Am Feuerratenziel war diese Strafe
exakt `0`; für jede noch so kleine Überschreitung sprang sie auf `k·(i* - ī)`
(`NERVA.Learning.Homeostasis.excessFiringPenalty_jump`).

**Folge:** Die Wartungsrate war am Ziel unstetig. Eine Zelle, deren
Feuerratenschätzung knapp über dem Ziel liegt, erhielt einen spürbar stärkeren
Abschlag als eine Zelle, die exakt am Ziel liegt. Der lokale Zustand konnte
dadurch springen.

**Behoben:** Der Übergang ist geglättet (`NERVA.Learning.Homeostasis.smoothGate`). Der
Schalter am *Eingangsziel* bleibt bewusst hart; er ist als solcher benannt.

### Befund 4: Der Wettbewerb belebt tote Synapsen wieder

Überstieg das Budget die Kapazität der positiven Gewichte, verteilte
`competition::project` den Überschuss **auch auf Gewichte `0`**. Der
Rückfallanteil war strikt positiv (`NERVA.Learning.Competition.fallbackShare_pos`).

**Folge:** Eine Synapse, die durch Pruning oder Depression auf `0` gesetzt wurde,
konnte durch den Wettbewerb wiedergewonnen werden. Das widersprach der
Absicht der Regel, tote Verbindungen tot zu lassen.

**Behoben:** Das wirksame Budget ist auf die Kapazität der positiven Gewichte
begrenzt (`NERVA.Learning.Competition.effectiveBudget`); tote Synapsen bleiben tot.

### Befund 5: Die Ratenkorrektur integriert einen anderen Kernel als die Regel anwendet

Seit der Umstellung auf die stetige Fenstermaske wendet die Regel
`PairStdp::pair_delta` den Kernel

```
K(t) = M(t)·e^{-t/τ}
```

an — die Fenstermaske `M` mal dem exponentiellen Timing-Kernel. Die
Ratenkorrektur in `RateCorrection::expectation` integrierte dagegen weiterhin den
**bloßen** exponentiellen Kernel:

```
m = ∫₀^W λ·e^{-λt}·e^{-t/τ} dt
```

Sie korrigierte also einen anderen Erwartungswert als den, den die Regel erzeugt.
Zwei weitere Eigenschaften kamen hinzu:

* Die Regel zieht die Korrektur an **jedem** Ereignis ab, auch an Ereignissen
  ohne Partner im Fenster. Der bedingte Erwartungswert `m/P` ist dafür zu groß:
  er überkorrigiert um den Faktor `1/P`. Bei niedriger Rate (`λW` klein) ist das
  um Größenordnungen zu viel — aus einem Hintergrund, der entfernt werden
  sollte, wird eine künstliche Depression.
* Die Regel wendet einen Kernel an, der **kleiner** ist als der bloße Kernel
  (`NERVA.Learning.STDP.maskedKernelReal_le_kernel`). Die Korrektur auf Basis des bloßen
  Kerns ist deshalb zu groß.

Beweis: `NERVA.Learning.STDP.maskedKernelReal_le_kernel`,
`NERVA.Learning.STDP.maskedRateCorrection_le_unmasked` (die Korrektur der Regel ist
höchstens so groß wie die frühere) und
`NERVA.Learning.STDP.maskedRateCorrection_le_conditional` (die bedingte Korrektur ist noch
größer).

**Folge:** Die optionale Ratenkorrektur (`configure_pair_rate_correction`) erzeugte
keine erwartungsfreie Aktualisierung, sondern eine künstliche Depression — und
die normale STDP-Regel ist davon nicht betroffen, weil die Korrektur
standardmäßig aus ist.

**Behoben:** Die Korrektur integriert inzwischen den **maskierten** Kernel
(`NERVA.Learning.STDP.maskedRateCorrection`, Rust: `masked_kernel_expectation`) und wird
nicht mehr durch die Partnerwahrscheinlichkeit geteilt. Die erwartete
Aktualisierung über den Hintergrund unabhängigen Feuern ist damit null
(`NERVA.Learning.STDP.expectedUpdateMasked_eq_zero`).

## Verbesserungen

Die vier Verbesserungen sind formalisiert und bewiesen. Sie sind am
**25.11.2026 in der Rust-Library umgesetzt** ([Fixes V1](fixes/FIXES_V1.md)); die
Module beschreiben damit den ausgeführten Code.

### 1. Weiche Landung der Gewichtsänderung

```lean
def softStepUp (room δ : ℝ) : ℝ := room * (1 - Real.exp (-(δ / room)))
```

Ersetzt die harte Beschneidung durch eine stetige, exponentielle Landung.
Nachgewiesene Eigenschaften:

| Eigenschaft | Satz |
| --- | --- |
| Grenzen bleiben erhalten | `softUpdate_mem` |
| **strikt** monoton im Lerndruck — keine Quantisierung | `softUpdate_strict_up`, `softStepUp_strict` |
| 1-Lipschitz: Zuwachs nie größer als der Druck | `softStepUp_lipschitz` |
| höchstens so stark wie die harte Beschneidung | `softUpdate_le_clamp` |
| eingefrorene Gewichte bleiben eingefroren | `softUpdate_zero` |
| streng unter dem verfügbaren Raum | `softStepUp_lt_room` |

Umsetzung: `WeightBounds::soft_update` bestimmt den verfügbaren Raum
`max - w` (bzw. `w - min`) und dämpft den Schritt mit
`room * (1 - exp(-δ / room))`. In `f32` wird `1 - exp(-δ/room)` über `expm1`
gebildet, damit kleine Schritte ihre Genauigkeit behalten.

### 2. Erwartungstreue Ratenkorrektur

```lean
def maskedRateCorrection (rate fastTauUs windowUs : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..windowUs, poissonAgeDensity rate t * maskedKernelReal t windowUs fastTauUs
```

Die Korrektur ist der Erwartungswert **genau des Kerns, den die Regel anwendet**
(`M(t)·e^{-t/τ}`). Die erwartete Aktualisierung eines Ereignisses über den
Hintergrund unabhängigen Feuern ist damit null
(`expectedUpdateMasked_eq_zero`). Der Erwartungswert ist nie größer als der des
bloßen Kerns (`maskedRateCorrection_le_unmasked`), und die frühere bedingte
Korrektur `K/P` überkorrigiert (`maskedRateCorrection_le_conditional`).

Umsetzung: `masked_kernel_expectation` in `src/learning/pair_stdp.rs` berechnet
den Erwartungswert des maskierten Kerns geschlossen: das Innere des Fensters
analytisch, der Taper über das letzte Sechzehntel mit dem geschlossenen Ausdruck
für `∫₀¹ e^{-a·u}(1-u)² du`. Die Division durch die Partnerwahrscheinlichkeit
entfällt.

### 3. Stetiges STDP-Fenster

```lean
def windowMaskReal (dtUs windowUs : ℝ) : ℝ :=
  if windowUs ≤ 0 then 0
  else min 1 (((max 0 (windowUs - dtUs)) / (windowUs * windowTaperFraction)) ^ 2)
```

Die Fenstermaske ist stetig (`continuous_windowMaskReal`), im Inneren des
Fensters `1`, fällt am Rand quadratisch auf `0` und ist für jeden Zeitabstand
durch `1` beschränkt (`windowMaskReal_bounded`). Die Aktualisierung ist dadurch
eine stetige Funktion des Zeitabstands und nie stärker als mit der harten Maske
(`smoothedStdpDelta_le_hard`).

Umsetzung: `PairStdp::window_mask` verwendet dieselbe Form; die harte Fensterregel
ist in Rust eine Verzweigung, die weiche Fassung eine Multiplikation. Beide
liefern für kleine Abstände denselben Wert; unterschiedlich sind sie nur nahe der
Fenstergrenze.

### 4. Stetige Homöostase und wirksames Wettbewerbsbudget

```lean
def smoothGate (width error : ℝ) : ℝ := max 0 (min 1 (error / width))
```

Ersetzt den Indikator am Feuerratenziel, sodass die Wartungsrate stetig in den
lokalen Schätzungen wird (`continuous_smoothGate`, `smoothGate_mem`). Für den
Wettbewerb ersetzt `effectiveBudget = min(budget, 2·positive)` den Rückfall,
sodass tote Synapsen tot bleiben (`effectiveBudget_no_fallback`); die
nachgewiesenen Invarianten der Projektion sind Budgeterhaltung, keine
Wiederbelebung und Ordnungserhaltung.

Umsetzung: `smooth_gate` in `src/learning/homeostasis.rs` braucht eine
Weichheitsbreite `transition_width`; sie ist gegen die Zeitkonstante der
Feuerspur (`τ_A`) zu wählen, damit die Überwachung nicht schneller reagiert als
die Schätzung selbst.

## Abgrenzung zum Forschungsbereich

Dieses Dokument beschreibt die Verifikation der *implementierten Regeln*. Die
mathematische Untersuchung von NERVA als *lernendem System* — die funktionalen
Sollzustände G0–G7, ihre notwendigen Bedingungen, die Erreichbarkeit des
ersten Meilensteins — liegt im eigenständigen Forschungsbereich unter
[`../research/`](../research/).

Die Abgrenzung ist inhaltlich, nicht nur organisatorisch:

* Die hier geprüften Sätze sind **lokale Invarianten** der konkreten Regeln.
  Sie sagen, dass eine Regel sich richtig verhält — nicht, dass das Netzwerk
  lernt.
* Der Forschungsbereich prüft **funktionale Fähigkeiten** mechanismusunabhängig
  und leitet notwendige Bedingungen *aus den Fähigkeiten* her. Sein Rahmen
  (`Research.System`) enthält strukturell keinen Platz für eine externe
  Bewertung; damit sind die lokalen Lernbedingungen dort nicht nachzuweisen,
  sondern nicht ausdrückbar.
* Der Forschungsbereich greift die Bibliothek auf: `Research.Model.SoftLanding`
  überträgt den ersten Meilenstein auf die weiche Landung aus
  `NERVA.Learning.WeightUpdate`, `Research.NERVALink` stellt den formalen Anschluss an
  `NERVA.decayFactor` her.

Einstiegspunkt: [`../research/README.md`](../research/README.md).

## Grenzen der Aussagekraft

* Die Beweise gelten auf `ℝ`, nicht auf `f32`. Bitgenauigkeit, Überlaufverhalten
  und Rundung bleiben Sache der numerischen Prüfung.
* Formalisiert sind *Regeln*, nicht der Scheduler als Datenstruktur, nicht die
  Schichtengrenzen zwischen `core` und `compute` und nicht die CUDA-Variante.
* Konvergenz und Stabilität des Lernprozesses sind nicht formalisiert und
  aus dem Projektaufbau heraus auch nicht formalisierbar: das Lernen ist
  ausdrücklich lokal und ohne globales Verlust. Die geprüften Sätze sind
  deshalb ausschließlich lokale Invarianten.
* Der Bezug zur Rust-Implementierung wird über die Dateizuordnung in der
  [Modulübersicht](#aufbau-der-module) hergestellt, nicht über eine
  mechanische Kopplung. Eine Änderung der Rust-Formeln verändert die
  Beweise nicht automatisch; sie muss im jeweiligen Modul nachgezogen werden.

## Erweitern

Beim Aufnehmen einer weiteren Regel gilt diese Reihenfolge:

1. **Regel lokalisieren.** Datei und Funktion in `../../NERVA/src/` bestimmen und
   die maßgebliche Formel notieren.
2. **Definition anlegen.** Eine `def` mit derselben Formel im passenden Modul.
   Für Fließkommaglieder `noncomputable section` verwenden, weil `Real.exp`
   und `Real.log` nicht berechenbar sind.
3. **Voraussagen zuerst.** Grenzwerte, Vorzeichen und Erhaltungssätze sind der
   einfachste und wertvollste Teil; danach Verhaltenseigenschaften wie
   Monotonie, Stetigkeit oder Erwartungswert.
4. **Beweis prüfen.** `lake build` muss ohne Warnung zu `sorry` durchlaufen.
5. **Axiome kontrollieren.** `#print axioms <Satz>` darf nur `propext`,
   `Classical.choice` und `Quot.sound` zeigen.
6. **Dokumentation ergänzen.** Theoremkatalog und gegebenenfalls
   [Befunde](#befunde) in diesem Dokument aktualisieren; das
   Komponenten-README verlinkt auf dieses Dokument.

Häufige Stolperstellen in dieser Toolchain- und Mathlib-Version:

| Beobachtung | Umgang |
| --- | --- |
| `≤` auf `ℝ` ist intern eine Disjunktion; `⟨a, b⟩` scheitert daran | `constructor` mit `exact` verwenden |
| `∑ x in s, f x` wird nicht erkannt | `∑ x ∈ s, f x` schreiben |
| `min_eq_right`/`max_eq_right` erwarten die kleinere/linke Seite zuerst | Argumentreihenfolge beachten, im Zweifel `rw` mit dem Ziel prüfen |
| `omega` sieht durch `abbrev SimTime := Nat` nicht hindurch | `Nat`-Lemmen (`Nat.le_of_not_lt`, `Nat.lt_add_of_pos_right`) direkt verwenden |
| `Continuous.max`/`Continuous.min` nehmen das *größere* Argument zuerst | `Continuous.max hconst hsub` ergibt `max 0 (...)` |
| `if_pos`/`if_neg` sind überholt | nur eine Warnung; `ite_eq_left`/`ite_eq_right` sind der aktuelle Name |
| `Real.exp` ist nicht berechenbar | `noncomputable section` im Model |

## Verwandte Dokumente

* [Modell und Versuche](https://github.com/SirGator/NERVA_Modell/blob/main/README.md)
* [Bibliotheksarchitektur](https://github.com/SirGator/NERVA/blob/main/docs/architecture.md)
* [Prüfungen](../research/validation/README.md)
* [Forschungsprotokolle](https://github.com/SirGator/NERVA_Modell/blob/main/research/dokumentation/README.md)
* [Rust-Library](https://github.com/SirGator/NERVA/blob/main/README.md)
* [Formale Verifikation, Quelldokumentation](../README.md)
* [Forschungsbereich (mathematische Untersuchung)](../research/README.md)
* [Bericht](bericht/BERICHT_V1.md) und [Fixes](fixes/FIXES_V1.md)
