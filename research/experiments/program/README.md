# Versuchsumgebung für E-39 und E-40

Für das fortlaufende Netz gibt es eine [Anleitung zu E-40](Continual.md) mit Start, Zustandsübergabe und Auswertung.

## E-39 · Paralleles Programm

[Ergebnisse](../E-39-parallel-program.md) · [Prüfplan](Protocol.md) ·
[Sensory](Sensory.md) · [Token](Tokens.md)

Alle Befehle starten im gemeinsamen Verzeichnis über `NERVA`,
`NERVA_Math` und `Nerva_Tokens`. Benötigt werden Python 3.12 oder
neuer mit Standardbibliothek, das eingerichtete Lake-Projekt und
die lokalen Git-Objekte und Cargo-Abhängigkeiten für die jeweiligen
Versuche. Der Starter verwendet temporäre Kopien der Bibliotheken,
die Arbeitsdateien der Experimente und einen neuen Ergebnisordner.
Ein bestehender Ordner wird nicht überschrieben.

## Alle Bereiche

```bash
program=NERVA_Math/research/experiments/program
out=.nerva-runs/e39-repeat
python3 -B "$program/run.py" --out "$out" --jobs 4 --live
python3 -B "$program/view.py" "$out"
```

Die HTML-Datei `comparison.html` kann direkt im Browser geöffnet
werden. Ohne `--live` läuft D lokal auf dem Host. Mit `--live`
startet der [E-14-Launcher](../run_debian_continuity.py) einen
isolierten Debian-Gast. ISO und QEMU müssen lokal vorhanden sein.
Zur erneuten Auswertung einer vorhandenen Gastmessung ersetzt
`--guest-result PFAD/result.json` die Option `--live`.
Das Programm prüft die serielle Ausgabe, sofern sie daneben liegt.

## Unabhängige Versuche

```bash
program=NERVA_Math/research/experiments/program
python3 -B "$program/run.py" --tracks A --out .nerva-runs/e39-plan
python3 -B "$program/run.py" --tracks BC --out .nerva-runs/e39-cells
python3 -B "$program/run.py" --tracks D E --out .nerva-runs/e39-applications
python3 -B "$program/view.py" .nerva-runs/e39-cells
```

BC führt A automatisch aus. Die Messungen D und E benötigen das
Lean-Modul nicht. Die HTML-Ansicht setzt BC voraus und ergänzt D
und E, wenn deren Ergebnisse vorliegen. `--jobs` steuert die
Parallelität der Rust-Stapel. Die Bereiche laufen unabhängig davon
parallel. Im Fehlerfall bleiben fertiggestellte Teilmessungen erhalten.
Der Starter beendet sich mit Fehlerstatus und nennt die betroffenen
Bereiche in `summary.json`.

## Einzelne Einstellungen

Das Rust-Beispiel kann beliebig viele Zeilen über die Standardeingabe
lesen. Die fünf Felder sind Modell A bis F, Konsolidierung 2 oder 4,
Abschaltung 2 oder 4, Aufbau und Seed. Zulässige Aufbauten sind
`single`, `isolated`, `ring4`, `ring12` und `ring24`. Dieselbe Anfrage
erzeugt bei gleichem Code und gleichem Seed dieselben äußeren Reize.

```bash
printf '%s\n' 'A 2 2 ring4 101' 'F 2 2 ring4 101' |
  cargo run --manifest-path NERVA/Cargo.toml --release --example research_program --locked --offline
printf '%s\n' 'F 2 2 ring12 167' |
  cargo run --manifest-path NERVA/Cargo.toml --release --example research_program --locked --offline -- --protect
```

Die direkte Ausführung verwendet den lokalen Rust-Kern. Der gemeinsame
Starter fixiert dagegen den Kern für B und C auf `47e119c` und
protokolliert den Stand der jeweiligen Adapter per Prüfsumme.
`--cascade` erfordert mehrere Einheiten. `--protect` erfordert ein
intrinsisches Modell C bis F in einem Ring.

## Datenauswertung

| Dateien | Inhalt |
|---|---|
| `projection.txt`, `A.json` | aus Lean exportierte Projektion und verbleibende Achsen |
| `discovery.json`, `selection.json`, `holdout.json` | einzelne Läufe, vor der Bestätigung gespeicherte Auswahl und getrennte Bestätigung |
| `BC.json` | Mittelwerte je Modell, Aufbau und Auswahlwert je Seed |
| `cascade.json`, `protection.json` | Zeitreihen der beiden Ebenen und ihrer Kette, weitere getrennte Seeds |
| `D.json`, `E.json`, `tokens.tsv` | Gast- oder Hostdaten, Token-Ergebnisse und Einzelentscheidungen |
| `manifest.json`, `sources.json` | SHA-256 der Ergebnisdateien und zentralen Quelldateien |
| `summary.json` | gemeinsame Übersicht und Fehlerliste |

Die Mittelwerte der Hauptmessung gewichten jede Kombination aus
Aufbau und Seed gleich. Die 35 Kombinationen eines Modells teilen
sieben Seeds. Für die verketteten Aufgaben sind die getrennten Werte
unter `by_topology` maßgeblich. Eine Mittelung über alle Aufbauten mit
mehr als einer Einheit enthält auch die absichtlich isolierte Kontrolle.

## Tests

```bash
python3 -B -m unittest discover -s NERVA_Math/research/experiments/program
cargo test --manifest-path NERVA/Cargo.toml --release --example research_program --locked --offline
(cd NERVA_Math && lake build +Research.LocalDynamics)
```

Die Token- und Netzwerkadapter werden beim gemeinsamen Lauf auch auf
den fixierten Bibliotheksständen getestet. Alle E-39-Gastversuche
dieser Runde sind beendet. Es gibt keinen im Hintergrund fortlaufenden
VM-Prozess des Versuchsprogramms.
