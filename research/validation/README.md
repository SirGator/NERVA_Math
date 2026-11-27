# Lean ↔ Rust — Abgleich und Validierung

Dieser Ordner dokumentiert den Abgleich zwischen der formalen Ebene (Lean)
und der Implementierungsebene (Rust). Er ist die einzige Stelle, an der
aus einem formalen Ergebnis eine Aussage über NERVA werden darf — und er
enthält auch die Fälle, in denen das **nicht** zulässig ist.

## Automatisierte Prüfungen

In diesem Ordner liegen die beiden Skripte, die die formale *Verknüpfung*
prüfen (SPEC §9, §11). Beide werden von `NERVA_lean/check.sh` aufgerufen:

| Skript | Prüft | Abbruch bei |
|---|---|---|
| `check_names.py` | jeder in der Dokumentation zitierte Lean-Name ist in Lean auflösbar | einem unauflösbaren Namen |
| `check_links.py` | jeder interne Markdown-Verweis zeigt auf eine existierende Datei | einem kaputten Verweis |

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
| BCM-Regel des TAM-Modells | **nur Forschung** | `Research.Tam.State.delta` | n/a | **A2 offen** | **offen** | n/a | **offen** |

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

### Die harte Klemmung im Modell vs. die Produktivregel

Das TAM-Modell verwendet `clamp 0 wMax`; die Bibliothek verwendet die weiche
Landung. `Research.Model.SoftLanding` überbrückt genau diese Lücke *im
Modell*. Was dadurch **nicht** überbrückt ist: die vollständige Dynamik der
Bibliothek (Homöostase, Wettbewerb, Dämpfung, mehrere Neuronentypen).

### Kein Experiment vorhanden

Bis die Experimente E-1 bis E-5 aus [`../experiments/`](../experiments/)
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
