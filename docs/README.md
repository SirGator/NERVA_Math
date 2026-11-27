# Dokumentation der formalen Verifikation

Dieser Ordner bündelt die Dokumente zur formalen Prüfung der NERVA-Regeln.

| Dokument | Inhalt |
| --- | --- |
| [LEAN.md](LEAN.md) | **Maßgebliches Dokument.** Zweck, Prüfablauf, Abstraktionsebene, Modulübersicht, vollständiger Theoremkatalog, Befunde, Verbesserungsvorschläge, Grenzen der Aussagekraft und Vorgehen beim Erweitern. |
| [bericht/BERICHT_V1.md](bericht/BERICHT_V1.md) | versionierter Berichtsstand: Fragestellung, Aufbau, Kontrollen, Ergebnisse, Aussagegrenzen, nächste Schritte |
| [fixes/FIXES_V1.md](fixes/FIXES_V1.md) | was geändert wurde: angelegte und geänderte Dateien, Beweisregeln dieser Toolchain-Version, vorgeschlagene Korrekturen an der Rust-Library, offene Punkte |

## Versionierung

Berichte und Fixes werden versioniert und nicht überschrieben. Eine neue
Prüfrunde erzeugt `bericht/BERICHT_V2.md` und `fixes/FIXES_V2.md`; die
vorherigen Stände bleiben als Vergleichspunkt erhalten. `LEAN.md` ist das
laufende Dokument und wird fortgeschrieben.

## Ergänzung

Neue Befunde oder Verbesserungen gehören in den jeweiligen Bericht, Änderungen an
den Dateien in die jeweilige Fixes-Datei. Nach jeder Ergänzung gilt:

```bash
cd main
python3 tools/check_links.py
cd NERVA_lean && ./check.sh
```

## Verwandte Dokumente

* [Komponenten-README](../README.md)
* [Projektstartseite](../../main/README.md)
* [Rust-Library](../../main/NERVA/README.md)
