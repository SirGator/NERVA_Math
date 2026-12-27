# NERVA_Math — formale Verifikation und mathematische Verbesserung der NERVA-Regeln

Lean-4-Projekt zur formalen Prüfung der Regeln aus [NERVA](https://github.com/SirGator/NERVA/blob/main/README.md).

> **Maßgebliches Dokument:** [`docs/LEAN.md`](docs/LEAN.md) beschreibt
> Aufbau, Theoremkatalog, Befunde, Verbesserungsvorschläge und das Vorgehen beim
> Erweitern. Dieses README enthält nur den technischen Überblick.

* Lean 4 `v4.36.0` mit Mathlib `v4.36.0`
* 138 öffentlich deklarierte Sätze und Lemmata in der NERVA-Regelbibliothek, alle ohne `sorry` oder `admit`
  (`#print axioms` zeigt nur `propext`, `Classical.choice`, `Quot.sound`)

## Bauen und Prüfen

```bash
cd NERVA_Math
lake update      # einmalig: Toolchain und Mathlib holen
./check.sh       # alles übersetzen, prüfen und auf unvollständige Beweise achten
```

Voraussetzung ist die Lean-Toolchain `leanprover/lean4:v4.36.0` aus
[`elan`](https://elan.lean-lang.org/). Der Aufruf braucht Netzwerk nur beim
ersten `lake update`; danach arbeitet er offline. `check.sh` erzeugt Builddateien
unter `.lake/` und verändert keine Messdaten.

Zum Nachvollziehen einzelner Sätze:

```bash
lake env lean --stdin <<'LEAN'
import NERVA.Learning.STDP
#check NERVA.expectedUpdate_eq
#print axioms NERVA.expectedUpdate_eq
LEAN
```

## Bibliotheksstruktur

| Quellpfad | Import | Inhalt |
| --- | --- | --- |
| [`src/NERVA/`](src/NERVA/) | `NERVA` | Formale Regeln und Invarianten |
| [`src/NERVAKnowledge/`](src/NERVAKnowledge/) | `NERVAKnowledge` | Beweise, die die Wissensbibliothek mit NERVA-Regeln verbinden |
| [`knowledge/lean/`](knowledge/lean/) | `Knowledge` | Kompilierbare Fachmodule, ergänzt durch den [Katalog](knowledge/INDEX.md) |
| [`research/lean/`](research/lean/) | `Research` | Forschungsmodelle, Ziele und Gegenbeispiele |
| [`Token/`](Token/) | `Token` | Diskrete Token-Verarbeitung und Lösungsraum des Forschungsplans |
| [`reference/lean/`](reference/lean/) | `Reference` | Von den NERVA-Regeln unabhängige mathematische Referenzmodelle |
| [`tests/lean/`](tests/lean/) | `lake test` | Beweistests |

`import NERVA` lädt die gesamte Regelbibliothek. Für engere Importe gibt es
`NERVA.Core`, `NERVA.Development`, `NERVA.Dynamics`, `NERVA.Learning` und `NERVA.Runtime`.
Auch einzelne Module sind direkt importierbar, zum Beispiel
`import NERVA.Learning.STDP`. Ältere Modulpfade wie `NERVA.STDP`
werden weiter unterstützt.

[`NERVA.Development`](src/NERVA/Development.lean) stellt Token und Sensory
gemeinsame Aussagen zu reservierten Neuronen und gerichteten Pfaden bereit.
Die [Voraussetzungen der Pfadsätze](docs/LEAN.md#strukturänderungen-nervadevelopment)
unterscheiden paralleles Relaiswachstum vom Einfügen einer neuen Kante.

## Wissensbibliothek und Beweistests

Die Sammlung unter [NERVA Knowledge](knowledge/README.md)
verwendet die Mathlib-Abhängigkeit dieses Projekts. `import Knowledge` lädt die
Module, die mit Lean und Mathlib 4.36.0 erfolgreich kompiliert wurden.
`import NERVAKnowledge` stellt die Verbindung zur formalen NERVA-Gewichtsregel her.

```bash
lake build Knowledge:elabArts NERVAKnowledge:elabArts
lake test
```

Die [Beispieltests](tests/lean/NERVAKnowledgeTests.lean) prüfen Gewichtsgrenzen
für beliebige endliche Lernfolgen, den Effekt eines Nullschritts, die Erhaltung
eines Nullgewichts unter der Wettbewerbsprojektion und positive Ereignisverzögerungen.
Ein Gegenbeispiel prüft, wann dieselbe lokale Beobachtung für unterschiedliche
Zielreaktionen nicht ausreicht.
Weitere Eigenschaften lassen sich als `example` oder `theorem` ergänzen.
Der Test prüft das Lean-Modell der Regeln. Rust-Arithmetik und Runtime benötigen
eigene Tests oder einen formalen Refinement-Nachweis.

## Mathematische Referenzmodelle

`lake build Reference` prüft die [Free-Energy-Spezifikation](reference/specifications/free-energy.md).
[LR-0013](reference/reports/LR-0013.md) beweist Schranken, das eindeutige Minimum
und die Konvergenz einer Referenzdynamik für feste Beobachtungen.
[LR-0014](reference/reports/LR-0014.md) vergleicht den externen Score mit der
weichen NERVA-Gewichtsaktualisierung in `NERVAKnowledge`.
[LR-0020](research/investigations/LR-0020.md) verwendet eine unabhängige
Referenz für die Beobachtung zeitgestempelter Ankünfte in geschlossenen
Intervallen und prüft das zugehörige Zeitfenster im nativen Netz.
[LR-0023](research/investigations/LR-0023.md) vergleicht den nativen Abruf
bis 256 Zellen mit einer unabhängigen Kapazitätsgrenze für endliche
Einzelzellantworten.
[LR-0024](research/investigations/LR-0024.md) prüft den Erwerb bei
verschachtelter Darbietung mit gemeinsamer Formation und begrenzter Probezeit.
[LR-0025](research/investigations/LR-0025.md) prüft dieselbe Formation
an nativen Spike-Batches bei variabler Reizphase.

## Module

| Modul | Rust-Gegenstück | Inhalt |
| --- | --- | --- |
| `NERVA.Core.Basic` | `src/primitives/*`, `src/config/*` | Zeit, Polarität, Gewichtsmagnitude, Grenzwerte, Konfigurationsaxiome |
| `NERVA.Dynamics.Decay` | `src/math/decay.rs` | `exp(-Δt/τ)`, LIF-Schritt, räumliche Dämpfung |
| `NERVA.Dynamics.Membrane` | `src/core/dynamics.rs` | Gleichgewicht, Membranfortschreibung, Schwelle, Refraktärzeit |
| `NERVA.Learning.STDP` | `src/learning/pair_stdp.rs` | STDP-Kern, stetige Fenstermaske, maskierte Ratenkorrektur |
| `NERVA.Learning.WeightUpdate` | `src/primitives/weight.rs`, `src/learning/bounds.rs`, `src/learning/weight_update.rs` | Beschneidung, Publikation mit Rest |
| `NERVA.Learning.Utility` | `src/learning/utility.rs`, `src/development/pruning.rs` | Nutzbarkeitsgedächtnis, analytische Kreuzungszeit |
| `NERVA.Learning.Homeostasis` | `src/learning/homeostasis.rs` | Zelluläre und strukturelle Wartung |
| `NERVA.Learning.Competition` | `src/learning/competition.rs` | Eingehendes Budget, Wettbewerbsprojektion |
| `NERVA.Runtime.Events` | `src/runtime/scheduler.rs`, `src/runtime/simulation.rs` | Ereignisordnung, Kausalität, gleichzeitige Beiträge |
| `NERVA.Learning.Improvements` | — | vier formalisierte Verbesserungsvorschläge |

**Namenskonvention.** Die erste Spalte nennt die *Module* (die Dateien unter
`src/NERVA/`). Die Deklarationen selbst liegen alle im *einen* Namespace `NERVA`.
Ein Zitat wie `NERVA.Learning.STDP.expectedUpdate_eq` bedeutet daher: die Deklaration
`expectedUpdate_eq` aus dem Modul `src/NERVA/Learning/STDP.lean`; der auflösbare
Lean-Name lautet `NERVA.expectedUpdate_eq`.

## Kurzfassung der Befunde

Die vollständige Beschreibung mit Beweisstellen steht in
[`docs/LEAN.md`](docs/LEAN.md#befunde).

1. **Die Ratenkorrektur des Pair-STDP ist nicht erwartungstreu.** Sie zieht den
   unbedingten Erwartungswert `K` ab; erwartungstreu wäre `K/(1-e^{-λW})`.
   Es verbleibt der Drift `A·K·e^{-λW}` (`NERVA.expectedUpdate_pos_of_pos`).
2. **Die harte Beschneidung quantisiert den Lerndruck** — alle Schritte jenseits
   der Grenze ergeben denselben Wert (`NERVA.applyDelta_quantizes`).
3. **Die Homöostase springt am Feuerratenziel** um `k·(i*−ī)`
   (`NERVA.excessFiringPenalty_jump`).
4. **Der Wettbewerbsrückfall belebt tote Synapsen wieder**
   (`NERVA.fallbackShare_pos`).
5. **Die Ratenkorrektur integriert einen anderen Kernel als die Regel anwendet.**
   Seit der stetigen Fenstermaske wendet die Regel `M(t)·e^{-t/τ}` an, die
   Korrektur aber weiterhin `e^{-t/τ}`; zusätzlich teilte sie durch die
   Partnerwahrscheinlichkeit und überkorrigierte damit
   (`NERVA.maskedKernelReal_le_kernel`, `NERVA.maskedRateCorrection_le_conditional`).

Dazu sind vier Verbesserungen formalisiert und bewiesen: weiche Landung der
Gewichtsänderung, erwartungstreue Ratenkorrektur, stetiges STDP-Fenster und
stetige Homöostase mit wirksamem Wettbewerbsbudget.

**Alle fünf Befunde sind am 25.11.2026 in der Rust-Library behoben**
([Fixes V1](docs/fixes/FIXES_V1.md)): weiche Landung statt harter Klemmung,
erwartungstreue Ratenkorrektur über den **maskierten** Kernel, stetige
Fenstermaske, geglätteter Homöstase-Übergang und ein Wettbewerbsbudget ohne
Wiederbelebung. Die Lean-Module beschreiben damit den umgesetzten Code.

## Forschungsbereich

Neben der Verifikation der *implementierten Regeln* enthält dieses Projekt einen
eigenständigen **Forschungsbereich** unter [`research/`](research/). Er
untersucht NERVA als mathematisches System: welche funktionalen Fähigkeiten
besitzt ein Netzwerk, das ausschließlich aus lokalen Regeln lernt?

Die beiden Bereiche sind getrennt:

| | Bibliotheksverifikation (`src/NERVA/`) | Forschungsbereich (`research/`) |
|---|---|---|
| Fragestellung | Ist die implementierte Regel richtig? | Welche Fähigkeiten sind möglich und notwendig? |
| Gegenstand | feste Regeln (STDP, Homöostase, Wettbewerb) | Sollzustände G0–G20, mechanismusunabhängig |
| Bibliothek | `NERVA` | `Research` (eigenes Quellverzeichnis `research/lean`) |
| Ergebnis | Sätze über die konkrete Regel | Notwendigkeits-, Unmöglichkeits- und Erreichbarkeitsaussagen |

Der Forschungsbereich enthält die formale Spezifikation der funktionalen
[Sollzustände G0–G20](research/GOALS.md), die Herleitung ihrer notwendigen Bedingungen, den ersten
Forschungsmeilenstein (zwei nacheinander erworbene und gemeinsam abgerufene
Assoziationen) sowie die Anknüpfung an die Bibliotheksverifikation.

Der Meilenstein ist in der verschärften Fassung bewiesen: beide Assoziationen
werden aus **einer** Lernhistorie erworben und gemeinsam abgerufen, und die
Erfolgsschwelle ist an eine Referenzskala gebunden, damit nicht jede
beliebig kleine Verbesserung als Erfolg zählt. Ebenso wichtig sind die
dokumentierten **Grenzen** des Modells: es speichert den ersten Inhalt unter
wiederholter Reizung *nicht dauerhaft*, und seine Lernkanäle sind über den
postsynaptischen Antrieb gekoppelt — Lokalität allein schließt das nicht aus.
Beide sind Unmöglichkeitssätze, keine Implementierungsfehler.

[LR-0061](research/investigations/LR-0061.md) prüft gemeinsamen Erwerb,
Erhalt und Korrektur. Für das Zwei-Assoziations-Modell ist die Grenze
exakt. G5 verlangt Schwelle null. Dann kann kein Gewicht sinken, wie es
G9 für eine Revision verlangt. Ein Modell mit zwei getrennt angesteuerten
Kontakten und vorübergehendem Schutz erfüllt beide Tests.

Weitere Ergebnisse stehen im [Forschungsbereich](research/README.md).

## Abstraktion

Die Rust-Bibliothek rechnet in `f32`; hier wird auf `ℝ` abstrahiert. Diskrete
Invarianten (Grenzwerte, Vorzeichen, Budget, Reihenfolgeunabhängigkeit) sind
darstellungsunabhängig und exakt bewiesen. Die analytischen Aussagen gelten auf
der exakten reellen Ebene; die `f32`-Genauigkeit bleibt Sache der numerischen
Prüfung. Simulationszeit ist `Nat` in Mikrosekunden.

## Verwandte Dokumente

* [Lean-Verifikation (maßgeblich)](docs/LEAN.md)
* [Forschungsbereich (mathematische Untersuchung)](research/README.md)
* [Dokumentationsübersicht](docs/README.md)
* [Bericht V1](docs/bericht/BERICHT_V1.md) und [Fixes V1](docs/fixes/FIXES_V1.md)
* [Modell und Versuche](https://github.com/SirGator/NERVA_Modell/blob/main/README.md)
* [Prüfung der gespeicherten Programme](research/validation/CheckDiscovery.lean)

## Unabhängige Prüfung der Regelentdeckung

Das [Labor](https://github.com/SirGator/NERVA_Modell/tree/main/research/discovery/lab)
speichert neue Programme, Schlussregeln und Gleichungen. In einem
[zweiten Versuch](https://github.com/SirGator/NERVA_Modell/tree/main/research/discovery/cycles)
setzt das Modell gelernte Operationen in selbst gewählter Reihenfolge ein.
Die Programme und Messprotokolle stehen vor der Prüfung fest.

* [CheckCycles](research/validation/CheckCycles.lean) beweist, wann
  eine Einzelmessung zur Korrektur ausreicht und unter welcher
  Voraussetzung Einigkeit auf alle Eingabefolgen übertragbar ist.
* [CheckLab](research/validation/CheckLab.lean) prüft die
  [Laborprogramme](research/lean/Research/Model/FrozenLab.lean)
  und die [60 ausgegebenen Folgen](research/lean/Research/Model/FrozenCycles.lean).
  Die Beweise gelten für beliebige Eingabelängen im mathematischen Modell.
  Eine aufgezeichnete Frage widerlegt zudem den vorherigen Entwurf.
* [Die Negativkontrollen](research/validation/check_discovery.py) verändern
  Kopien im Speicher. Eine falsche Treppenformel, eine ausgetauschte
  Operation und ein veränderter Messwert müssen die Prüfung scheitern lassen.

Lean erhält die exportierten Definitionen. Die Entstehung der Gewichte,
die Übergabe von Python an Lean und der Gerätesimulator werden durch
Wiederholung und Vergleich in NERVA_Modell getestet. Das Lernverfahren
erhält keine Rückmeldung aus der Prüfung.

## Vom Lerner geschriebenes Python

[CheckCoding](research/validation/CheckCoding.lean) prüft den
[Export der fünf gelernten Programme und der Reparatur](research/lean/Research/Model/FrozenCode.lean).
Die Referenz sammelt alle nichtleeren Fenster einer Zahlenliste.
Der Beweis zeigt für beliebige ganze Zahlen, dass die berechneten
Extremwerte in diesen Fenstern vorkommen und alle anderen Werte
begrenzen. Bei der reparierten Funktion wird zuvor der erste Messwert
von allen Messwerten abgezogen. Leere Listen haben ein eigenes Ergebnis.

Der [Versuch in NERVA_Modell](https://github.com/SirGator/NERVA_Modell/tree/main/research/discovery/coding)
prüft den ausführbaren Python-Code zusätzlich in einem neuen Prozess.
[CheckMotor](research/validation/CheckMotor.lean) beschreibt die
Voraussetzungen für die Auswahl der Tests über den ersten Motorimpuls.

Der zweite Reparaturversuch betrifft einen Pegelsensor. In
`gauge_correct` wird jeder Messwert mit allen bis dahin vorliegenden
Werten verglichen. Der Beweis zeigt, dass das wiederverwendete
Listenprogramm zusammen mit zwei Zustandsvariablen denselben größten
Abfall ermittelt. Ein vertauschtes Vorzeichen muss im Mutationstest
scheitern.
