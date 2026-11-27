# STATUS — Der aktuelle Forschungsstand

Stand: initialer Zustand des Forschungsbereichs. Alle Angaben beziehen sich
auf die Lean-Module unter [`lean/`](lean/) in diesem Repository sowie auf die
Rust-Bibliothek `main/NERVA/` (Git-Stand `455a1e4`).

> **Lesehinweis.** „Bewiesen" bedeutet: von Lean geprüft, ohne `sorry`,
> ohne `admit`, ohne zusätzliche Axiome. „Offen" bedeutet: als offenes
> Beweisziel gekennzeichnet, nicht als widerlegt.

## 1. Bewiesene Eigenschaften

### 1.1 Rahmen (`Research.Framework`, `LR-0001`)

| Satz | Inhalt |
|---|---|
| `abs_sub_le_sum` | `|a − b| ≤ |a| + |b|` — die Kopplung von Differenzen und Einzelgrenzen |
| `reachable_advance` | jeder von einem erreichbaren Zustand aus lokal erreichbare Zustand ist global erreichbar |
| `run_append` | `run (e₁ ++ e₂)` ist der Zustand nach `e₁`, fortgesetzt mit `e₂` |

Die letzte Zeile ist die formale Grundlage der gesamten Meilensteinformulierung:
„A **und danach** B" ist wörtlich die Zustandsfortsetzung, nicht zwei
unabhängige Läufe.

### 1.2 Notwendige Bedingungen (`Research.Necessary`, `LR-0004`)

| Satz | Aussage |
|---|---|
| `G0_G1_gap_le` | G0 ∧ G1 ⇒ `gap ≤ 2·B` |
| `G0_G2_gap_le` | G0 ∧ G2 ⇒ `d ≤ 2·B` |
| `G0_G5_gap_le` | G0 ∧ G5 ⇒ `gap ≤ 2·B` |
| `G0_local_update_bound` | G0 ⇒ ein lokaler Schritt ändert einen Kanal höchstens um `2·B` |
| `G0_local_readout_bound` | G0 ⇒ ein lokaler Schritt ändert die Ausgabe höchstens um `2·B` |
| `G4_reading_bound` | G0 ∧ G4 ⇒ `|reading next| ≤ B + err` |
| `G2_requires_reachable_change` | G2 ⇒ ein erreichter Zustand weicht vom Anfang ab |
| `Locality_no_cross_talk` | Lokalität ⇒ keine Kanalkreuzrede |
| `Locality_update_determined` | Lokalität ⇒ die Kanalaktualisierung ist vollständig bestimmt |
| `constant_response_no_G1` | konstante Antwort ⇒ kein G1 |
| `frozen_memory_no_G2` | eingefrorenes Gedächtnis ⇒ kein G2 |

### 1.3 Abhängigkeiten (`Research.Dependencies`, `LR-0006`)

`G5⇒G2`, `G5⇒G1`, `G3⇒G1`, `G3⇒G2` (existenziell), `G4⇒G1`, `G6⇒G1`,
`G7⇒G1`; `dependencyEdges` ist azyklisch. Die Richtung ist durchweg von den
reicheren zu den ärmeren Zielen.

### 1.4 Der erste Meilenstein (`Research.Model.TwoAssociation`, `LR-0005`)

Für das Modell `Research.Tam` (zwei Kanäle, zwei Reizklassen, ein
Gewichtspaar) ist bewiesen:

| Satz | Inhalt |
|---|---|
| `milestone_two_association` | `Acquisition(A) ∧ Acquisition(B) ∧ Retention(A after B) ∧ Selectivity ∧ Stability ∧ Locality` für alle zulässigen Parameter mit `rho · peak ≥ theta` |
| `milestone_concrete` | dasselbe für ein konkret angegebenes Parameterset |
| `run_ab_wA_lt` | **Gegenrichtung**: wenn `rho · peak < theta`, wird der zuerst gelernte Kanal beim Erwerb der zweiten Erfahrung *nicht* aufrechterhalten |
| `tam_locality` | die Lernregel ist lokal: eine Funktion `f` für alle Kanäle |

Die Aussage `run_ab_wA_lt` ist das erste **quantitative** Ergebnis des
Forschungsbereichs: die Erhaltung des zuerst gelernten Gedächtnisses ist an
eine explizite Bedingung der Reizstärke gekoppelt, nicht an „die Regel ist
vernünftig".

### 1.5 Übertragung auf die weiche Landung (`Research.Model.SoftLanding`, `LR-0008`)

Das TAM-Modell benutzt einen *harten* Klemm-Schritt. Die produktive Bibliothek
verwendet dagegen `NERVA.softUpdate`. Bewiesen ist:

| Satz | Inhalt |
|---|---|
| `softUpdate_up` / `softUpdate_down` | Vorzeichenrichtung der weichen Landung |
| `softUpdate_progress` | der Schritt bewegt das Gewicht in Richtung des Ziels |
| `softUpdate_mono` | Monotonie in der Lernrate |
| `softUpdate_lt_max` | die obere Schranke wird **nie** erreicht (im Gegensatz zum Klemm-Schritt) |
| `softBounds` / `advanceSoft_bounds` | die Schranken bleiben unter jedem Schritt erhalten |
| `soft_stability` | G0 gilt für das weich gelandete System |
| `soft_milestone` | der **gesamte Meilenstein** gilt auch mit der weichen Landung, unter derselben Einzelannahme `rho · peak ≥ theta` |
| `soft_locality` | Lokalität gilt auch für die weiche Landung |

`soft_milestone` ist das zentrale Ergebnis: der Meilenstein ist **nicht** ein
Artefakt des vereinfachten Klemm-Modells.

### 1.6 Brücke zur Bibliothek (`Research.NERVALink`, `LR-0009`)

| Satz | Inhalt |
|---|---|
| `decayFactor_range` | `decayFactor` liegt in `(0, 1]` |
| `decayFactor_mono` | `decayFactor` ist monoton in der verstrichenen Zeit |
| `decayFactor_half` | `decayFactor 1 (1 / log 2) = 1/2` — die Halbwertszeit ist exakt eine Mikrosekunde bei `τ = 1/log 2` |
| `hard_clamp_quantizes` | der Klemm-Schritt rundet auf die Schranken |
| `soft_landing_distinguishes` | die weiche Landung unterscheidet zwei verschiedene Lerndrücke |
| `soft_landing_never_reaches_bound` | die weiche Landung erreicht die Schranke nie |
| `soft_landing_preserves_bounds` | die Schranken bleiben erhalten |
| `soft_landing_no_drive` | ohne Lerndruck findet keine Bewegung statt |

## 2. Widerlegte Hypothesen

Widerlegt heißt: es existiert ein formalisiertes Gegenbeispiel.

| ID | Hypothese | Widerlegung |
|---|---|---|
| H-1 | „Jedes System ist stabil." | `growingSystem` — unbeschränktes Wachstum, G0 verletzt (`Research.Counterexamples`) |
| H-2 | „Jedes System hat irgendein Gedächtnis." | `frozen_memory_no_G2` — eingefrorenes Gedächtnis; `brittleSystem` — Änderung wird sofort zurückgenommen |
| H-3 | „Jedes System hat irgendeine Repräsentation." | `rigidSystem` — starr, G1 verletzt; `constant_response_no_G1` — konstante Antwort |
| H-4 | „Zwei Kanäle mit großem Gedächtniswert sind bereits selektiv." | `uniform_update_no_selectivity` — ein einziger skalarer Wert erfüllt die naive Fassung von `Selectivity`, nicht aber die verschärfte |
| H-5 | „Der Klemm-Schritt kann die obere Schranke erreichen." | `soft_landing_never_reaches_bound` — im Gegenteil: die weiche Landung erreicht sie *nie* |
| H-6 | „Retention ist eine Eigenschaft des Prinzips." | `run_ab_wA_lt` — Retention hängt an `rho · peak ≥ theta` und ist damit **bedingt**, nicht universell |

## 3. Offene Beweisziele

| ID | Ziel | Bezug | Zuständige Untersuchung |
|---|---|---|---|
| P-1 | G1 in der Form „unterscheidbar in *jedem* erreichbaren Zustand" | G1 | `LR-0007` |
| P-2 | Quantitative Mindestwerte für `gap`/`d`/`err` an eine Referenzskala binden | G1–G7 | `LR-0007` |
| P-3 | `Selectivity` ohne die `sep`-Klauseln — reicht der Kreuzrede-Ausschluss? | G3 | `LR-0006` |
| P-4 | Konstruktion eines Systems, das G4 (Vorhersage) erfüllt | G4 | `ROADMAP.md` M2 |
| P-5 | Konstruktion eines Systems, das G6 (Generalisierung) erfüllt | G6 | `ROADMAP.md` M2 |
| P-6 | Konstruktion eines Systems, das G7 (Rekombination) erfüllt | G7 | `ROADMAP.md` M2 |
| P-7 | Kopplung G4 ∧ G6 — Vorhersage *und* Generalisierung | G4, G6 | `ROADMAP.md` M2 |
| P-8 | Konvergenz statt nur Stabilität: strebt das System unter wiederholter Reizung einen Fixpunkt an? | G0 | `ROADMAP.md` M1 |
| P-9 | Strukturelle Anpassung (R7) formal abbilden: Kanalentstehung/-entfernung | alle | `ROADMAP.md` M3 |

## 4. Aktuelle Engpässe

1. **Die Schwellen sind frei wählbar.** `gap`, `d`, `err` sind in den Prädikaten
   Parameter. Die Beweise zeigen „es *gibt* ein `gap > 0`", nicht „das `gap`
   ist mindestens so groß". Für den Meilenstein ist das handhabbar (ein
   konkretes Parameterset liefert ein konkretes `gap`), für G6 (Generalisierung)
   ist es die entscheidende offene Frage: Generalisierung ist ohne *absolute*
   Mindestdistanz nicht von Nichtwissen unterscheidbar (`LR-0007`).
2. **Nur ein Kanalmodell.** Die Ziele quantifizieren über `System.Reachable`, aber
   die untersuchten Modelle sind winzig (zwei Kanäle). Aussagen über
   Skalierung, Interferenz zwischen vielen Kanälen und Kapazitätsgrenzen
   fehlen.
3. **Strukturelle Dynamik fehlt.** `advance : State → Obs → State` erlaubt
   formal bereits, dass der Zustand sich strukturell ändert (z. B. dass ein
   Kanal verschwindet). Kein untersuchtes Modell macht davon Gebrauch; R7
   (strukturelle Anpassungsfähigkeit) ist damit noch nicht untersucht.
4. **Wechselwirkungen.** Bisher ist jeweils eine Regel isoliert betrachtet. Die
   Bibliothek kombiniert STDP, Homöostase, Wettbewerb und Dämpfung — die
   *gemeinsame* Wirkung ist formal nicht analysiert (`ROADMAP.md` M3).

## 5. Laufende Untersuchungen

| ID | Thema | Zustand |
|---|---|---|
| `LR-0007` | stärkere Form von G1, Schwellenbindung | offen |
| — | Erreichbarkeit G4/G6/G7 | nicht begonnen |
| — | strukturelle Dynamik | nicht begonnen |

## 6. Relevante Erkenntnisse

Die folgenden Erkenntnisse sind der eigentliche Ertrag; sie sind in
[`findings/`](findings/) mit eigenen IDs `F-##` dokumentiert.

| ID | Erkenntnis | Begründung |
|---|---|---|
| F-1 | Der Rahmen selbst erzwingt R1–R4, R6, R8 | `advance` hat keinen Platz für eine externe Bewertung |
| F-2 | Retention ist **bedingt**, nicht universell | `run_ab_wA_lt` / `run_ab_wA_ge` |
| F-3 | Die harte Klemmung ist ein Artefakt; die weiche Landung trägt denselben Meilenstein | `soft_milestone` |
| F-4 | Die obere Schranke ist bei weicher Landung unerreichbar — Spielraum für strukturelle Plastizität | `softUpdate_lt_max` |
| F-5 | „Zwei große Kanäle" ist keine Assoziation | `uniform_update_no_selectivity` |
| F-6 | Stabilität ist global, aber *lokal prüfbar* | `G0_local_update_bound` |
| F-7 | Vorhersage setzt beschränkte Reizmessungen voraus | `G4_reading_bound` |
| F-8 | Lokalität impliziert die Abwesenheit von Kreuzrede | `Locality_no_cross_talk` |

## 7. Übereinstimmung zwischen Lean und Rust

Der Abgleich ist ausführlich in [`validation/`](validation/) dokumentiert.
Kurzfassung:

| Mechanismus | Rust-Ort | Lean | Übereinstimmung |
|---|---|---|---|
| weiche Landung | `learning/bounds.rs` | `NERVA.softUpdate`, `Research.NERVALink` | **inhaltlich gleich**; `soft_landing_preserves_bounds`, `soft_landing_never_reaches_bound` |
| glattes Homöostase-Gate | `homeostasis.rs` | `NERVA.softUpdate` (verwandte Form) | **inhaltlich gleich** |
| effektives Budget / keine Revitalisierung | `competition.rs` | `Research.NERVALink.soft_landing_no_drive` | **inhaltlich gleich** |
| maskierter STDP-Kern | `pair_stdp.rs` | `NERVA.windowMaskReal` | **inhaltlich gleich** |
| Dämpfung | `decay.rs` | `NERVA.decayFactor` | **inhaltlich gleich**; `decayFactor_range`, `decayFactor_mono` |
| Gewichtsschranken | `learning/bounds.rs` | `NERVA.WeightBounds` | **inhaltlich gleich** |

**Wichtige Einschränkungen.**

* Ein Lean-Beweis gilt zunächst **ausschließlich** für das formalisierte
  Modell. Das TAM-Modell ist eine *Abstraktion* der Bibliothek, keine
  Identität mit ihr.
* Numerische Abweichungen: Rust rechnet in `f32`, die Beweise in `ℝ`. Die
  Quantisierung und die Endlichkeit der Mantisse sind **nicht** formalisiert.
* Wechselwirkungen: die Bibliothek kombiniert mehrere Regeln. Die Beweise
  betrachten jeweils eine Regel isoliert.
* Die harte Klemmung des TAM-Modells ist in der Produktivbibliothek gerade
  *nicht* verwendet (dort gilt die weiche Landung) — die Übertragung ist in
  `LR-0008` formal hergestellt, aber nur für das *Modell*, nicht für die
  vollständige Bibliothek.

**Konsequenz:** Aus den bisherigen Ergebnissen folgt **keine** Änderung an der
produktiven Rust-Bibliothek. Änderungen erfordern zusätzlich experimentelle
Nachweise (`ROADMAP.md` M3) und eine dokumentierte Abweichungsanalyse.

## 8. Zusammenfassung

* **Bewiesen:** 8 Fachmodule mit 122 Sätzen und 65 Definitionen, kein `sorry`, kein `admit`, keine
  zusätzlichen Axiome; ein vollständig bewiesener erster Meilenstein, sowohl
  mit Klemm-Schritt als auch mit der weichen Landung der Produktivbibliothek.
* **Widerlegt:** sechs Hypothesen durch formale Gegenbeispiele.
* **Offen:** neun Beweisziele, davon vier mit verantwortlicher Untersuchung.
* **Engpässe:** freie Schwellen, ein Kanalmodell, keine strukturelle Dynamik,
  keine Wechselwirkungsanalyse.
* **Übereinstimmung Lean ↔ Rust:** in den geprüften Punkten inhaltlich gleich;
  die oben genannten Einschränkungen bleiben bestehen.

## 9. Automatisierte Prüfung

Der Zustand dieses Dokuments ist reproduzierbar überprüfbar:

```bash
cd NERVA_lean && ./check.sh
```

| # | Prüfung | Ergebnis |
|---|---|---|
| 1 | `lake build` (alle Module) | erfolgreich |
| 2 | `lake build NERVA` (Bibliotheksverifikation unbeschädigt) | erfolgreich |
| 3 | `lake build Research` (Forschungsbereich übersetzt) | erfolgreich |
| 4 | kein `sorry`, kein `admit` in `NERVA/` und `research/lean/` | erfüllt |
| 5 | keine zusätzlich deklarierten Axiome | erfüllt |
| 6 | alle 162 zitierten Lean-Namen auflösbar | erfüllt |
| 7 | alle 80 internen Dokumentverweise gültig | erfüllt |

Die Prüfungen 6 und 7 laufen über `research/validation/check_names.py` und
`research/validation/check_links.py`. Sie sichern die in SPEC §9 geforderte
eindeutige Verknüpfung von Beweisen und Erkenntnissen: ein Zitat, das auf
keinen Lean-Satz zeigt, wäre ein toter Verweis.
