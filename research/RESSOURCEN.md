# Ressourcenprotokoll der NERVA-Entwicklung

## Entwicklungsaufwand

Die Zielverwaltung meldet kumulierte Token und Laufzeit für das
Entwicklungsziel. Die Commit-Zahl bezieht sich jeweils auf den
angegebenen Git-Bereich. Geplante Commit-Einheiten im Forschungsfahrplan
beschreiben die Arbeitsaufteilung.

| Stichtag | Kumulierte Token | Gemeldete Ziel-Laufzeit | Git-Stände beim Ablesen |
| --- | ---: | ---: | --- |
| 10.12.2026, Beginn der Ressourcenaufzeichnung | 1 276 166 | 10 223 s | NERVA `6c69125`, NERVA_Math `02f8cb9`, NERVA_Modell `9bbf815` |

| Repository | Git-Bereich am Stichtag | Commits |
| --- | --- | ---: |
| NERVA | `455a1e4..6c69125` | 3 |
| NERVA_Math | `cf1b49b..02f8cb9` | 5 |
| NERVA_Modell | `e6386c6..9bbf815` | 5 |

## Messungen der CPU-Ausführung

Neue erfolgreiche native Harness-Aufrufe erfassen die Dauer des
gesamten Aufrufs und schreiben getrennte Messwerte für Cargo und den
Runner nach `resource-usage/`. CPU-Zeit ist die Summe aus User- und
System-Zeit. Der maximale Prozess-RSS wird in MiB angegeben.
Fortsetzungen haben eigene Messdateien. Der jeweilige Manifesthash
bindet die gemessene Ausführung an die Versuchsparameter.

Erste Messung am 10.12.2026 unter Linux. Der Aufruf nutzte den
Rust-Build `b048a036822d62e0` für die Cold-Validierung mit 40 Läufen
und deterministischen Wiederholungen.

| Phase | Wallclock-Zeit | CPU-Zeit | Max. Prozess-RSS |
| --- | ---: | ---: | ---: |
| Cargo-Build | 18,65 s | 83,42 s | 1 037,40 MiB |
| Nativer Runner | 21,54 s | 20,11 s | 19,88 MiB |
| Gesamter Harness-Aufruf | 40,36 s | — | — |

Das lokale Archiv liegt in
`NERVA_Modell/research/results/recruited_cold_resources_20261210/`.
Es enthält die Ressourcendatei, das Manifest, die Rohdaten und
SHA-256-Prüfsummen. Der Lauf lieferte dieselben Metriken und
Laufdetails wie die Cold-Validierung der [nativen Migration](investigations/LR-0029.md).

Vom Verzeichnis `DSVLM/main/NERVA_Modell/research` ausführen.

```bash
./run.sh run config/recruited_cold_validation.toml --output results/cold_messung
```
