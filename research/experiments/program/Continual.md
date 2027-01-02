# E-40 starten und fortsetzen

[Ergebnisse](../E-40-continual.md) · [Netz](../../../../NERVA/examples/continual/main.rs) ·
[Versuchssteuerung](continual.py) · [Auswertung](continual_view.py)

Alle Befehle beginnen im gemeinsamen Verzeichnis über `NERVA` und
`NERVA_Math`. Benötigt werden Python ab 3.12, Git, Rust mit Edition
2024 und die lokalen Cargo-Abhängigkeiten. Die mathematische Prüfung
verwendet das bestehende Lake-Projekt. Der Versuch startet keinen
Gast und verändert keine bisherigen Zustände.

## Reproduktion

```bash
program=NERVA_Math/research/experiments/program
out=.nerva-runs/e40/repeat
python3 -B "$program/continual.py" --out "$out" --jobs 8
python3 -B "$program/continual_view.py" "$out"
```

Der Starter erwartet einen neuen Ausgabeordner. Er baut den
NERVA-Kern von `e6da31c253fb6c6b8f4dffd0243071f2ced72299` mit
dem lokalen Beispiel `examples/continual` in einem temporären
Verzeichnis und führt zuerst dessen Rust-Tests aus. `--short`
überspringt die 32 zusätzlichen Phasen und die Kontrolle mit
seltenen Reizen. Die ersten acht Phasen, die Neustarts und die
Rundgänge bleiben enthalten.

Die HTML-Ansicht `continual.html` liest sich offline. Ihr Erzeuger
prüft die Dateien gegen `manifest.json`, die Zeitpunkte der
Zwischenstände und die Prüfsummen der beiden Endstände.
`sources.json` dokumentiert die verwendeten Adapter. Die Prüfsummen
dienen der Erkennung unbeabsichtigter Änderungen. Nur selbst
erzeugte, vertrauenswürdige Zustände laden.

| Datei | Bedeutung |
|---|---|
| `summary.json` | Kennzahlen, seltene Besuche, Wiederholungen und Übertragung |
| `records-SEED.json` | Verlauf aller Varianten pro Block |
| `feedback-SEED.json` | Tatsächlich übermittelte Beobachtungen des vollständigen Modells |
| `memory-SEED.json` | Fortsetzbarer Endstand des fortlaufenden Zeichenversuchs |
| `cut-SEED-TICK.json`, `resumed-SEED.json` | Zwischenstände und Endstand mit Neustarts |
| `after-walk-SEED.json` | Eigene Fortsetzung ohne Rückmeldung, einschließlich Kontextgegenprobe |
| `effects-SEED.json` | Zweite Fortsetzung nach Wechsel der Ausgänge mit Bewegungsrückmeldung |
| `world.json`, `effects.json` | Einzelne Episoden und Kennzahlen der Rundgänge |

## Einen vorhandenen Zustand weiterverwenden

Dieser direkte Aufruf verwendet den lokalen Rust-Kern. `--resume`
lädt einen Zustand einschließlich Zellpotenzialen, Spuren, Kontakten,
Zeiten und Zählern. Modus und Seed müssen stimmen. Ohne `--resume`
entsteht ein neues Netz. `--save` schreibt bei geschlossenem Eingang
nach der letzten vollständigen Beobachtung in eine neue Datei.

```bash
out=.nerva-runs/e40/repeat
printf '%s\n' '{"symbols":[0,1]}' '{"code":0,"motor":0}' |
  cargo run --quiet --manifest-path NERVA/Cargo.toml --release --example continual \
    --locked --offline --features checkpoint -- --seed 401 --mode full \
    --resume "$out/memory-401.json" --save "$out/next-401.json"
```

Ein Anschluss an eine eigene Umgebung kann [Session](stream.py)
oder die Standardein- und -ausgabe verwenden. Pro Schritt wechselt
die Richtung nach jeder JSON-Zeile.

1. Die Umgebung sendet `{"symbols":[3,1,0]}` mit zwei bis zwölf
   Zeichen aus 0 bis 3. Weitere Felder sind hier unzulässig.
2. Das Netz sendet `tick`, `code`, `motor`, `action`, `query`
   und `audit`. Eine Klassenvorhersage ist als Bitmaske 1, 2, 4
   oder 8 kodiert, eine Motorantwort als 1 oder 2. Null bedeutet
   keine eindeutige Prognose. `action` enthält bei fehlender
   Motorantwort den Probeimpuls am ersten Ausgang. `query` ist die
   tatsächliche Anfrage. `audit` zeigt nur den Spike der langsamen
   Prüfzelle an.
3. Die Umgebung sendet genau eine Beobachtung. Beispielsweise bedeutet
   `{"code":4,"motor":0,"progress":-1}`, dass der Farbsensor 2 aktiv
   war und die ausgeführte Handlung rückwärts führte. `progress`
   kann −1, 0 oder 1 sein. Statt eines Bewegungssignals ist eine
   Ausgangsreferenz in `motor` möglich. Ohne verfügbare Information
   folgt `{"code":0,"motor":0}`. Die normalen geschlossenen Versuche
   antworten ausschließlich auf Anfragen. Der Anschluss erlaubt
   zusätzlich ungefragte Evidenz für gepaarte Kontrollläufe.
4. Das Netz quittiert den Schritt mit `tick`, der Zahl der Spikes
   und kumulativen Zählern. Nun darf der nächste Reiz folgen.

Die Modi `no_audit`, `leaky`, `ungated` und `no_consolidation`
dienen als Kontrollen. Die zufällige Verteilung von Rückmeldungen
wird in der Versuchsumgebung bei unverändertem Modell `full`
vorgenommen.

## Prüfungen

```bash
python3 -B -m unittest discover -s NERVA_Math/research/experiments/program
cargo test --manifest-path NERVA/Cargo.toml --release --example continual --locked --offline --features checkpoint
(cd NERVA_Math && lake build +Research.LocalDynamics)
```
