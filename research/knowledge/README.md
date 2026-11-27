# Die mathematische Wissenskarte — Quellen

Dieser Ordner enthält die **maschinenlesbare** Fassung der Wissenskarte.
Die menschlich lesbare Fassung ist [`../KNOWLEDGE_MAP.md`](../KNOWLEDGE_MAP.md).

| Datei | Rolle |
|---|---|
| [`catalog.yaml`](catalog.yaml) | die Quelle der Wahrheit: 104 Einträge mit Art, Geltungsbereich, Annahmen, Abhängigkeiten und NERVA-Bedeutung |
| [`render_map.py`](render_map.py) | erzeugt den generierten Teil von `../KNOWLEDGE_MAP.md` aus dem Katalog |

Beide Fassungen werden von [`../validation/check_catalog.py`](../validation/check_catalog.py)
gegeneinander geprüft und gegen die Lean-Quellen nachgerechnet. Deshalb kann
die Karte nicht veralten, ohne dass die Prüfung fehlschlägt.

## Warum eine Datei und nicht die Lean-Quellen

Der Katalog ist bewusst **nicht** nach Dateien gegliedert, sondern nach der Art
der Aussage. Ein Hilfssatz ist kein gleichwertiger Beitrag neben einer
Unmöglichkeitsaussage — er ist ihr Träger. Wäre die Karte an den Quellcode
gebunden, würde sie genau die Unterscheidung verdecken, die sie herstellen
soll.

## Aufbau von `catalog.yaml`

```yaml
meta:              # Zählwerte und Herkunft der Zahlen
lemma_accounting:  # je Modul: Sätze, zitierte Sätze, Hilfssätze
levels:            # die sechs Ebenen 1 … 6
entries:           # die 104 Einträge
```

### Felder eines Eintrags

| Feld | Bedeutung |
|---|---|
| `id` | stabile Kennung `KM-###` |
| `level` | 1 … 6 — siehe `levels` |
| `category` | `DEF` · `ASM` · `LAW` · `NEC` · `SUF` · `IMP` · `HYP` · `MEC` · `LEM` |
| `title` | Kurzbezeichnung |
| `claim` | die Aussage selbst, in einem Satz |
| `lean` | der bewiesene Lean-Name (bei Ergebnissen) |
| `finding` | Kennung einer Erkenntnis `F-#` |
| `mechanism` | Kennung eines Mechanismus `M-#` |
| `scope` | Gültigkeitsbereich: für welche Systeme gilt die Aussage? |
| `assumptions` | Kennungen der Annahmen `A1` … `A9` |
| `goals` | betroffene Sollzustände `G0` … `G7` |
| `depends_on` | Kennungen anderer Katalogeinträge (`KM-###`) |
| `nerva` | Bedeutung für NERVA — was ändert sich, wenn das gilt? |
| `status` | `proved` · `open` · `refuted` |
| `support` | Anzahl der Hilfssätze, die diese Aussage tragen |

### Kategorien

`DEF` Definition · `ASM` Annahme · `LAW` Allgemeines Gesetz ·
`NEC` Notwendige Bedingung · `SUF` Hinreichende Bedingung ·
`IMP` Unmöglichkeitsnachweis · `HYP` Offene Hypothese ·
`MEC` Mechanismus · `LEM` Hilfssatz.

`LEM` wird **nicht** einzeln geführt, sondern je Modul gezählt — sonst
dominiert die Zahl der Zwischenschritte die Zahl der Erkenntnisse.

## Der generierte Teil der Karte

Der Abschnitt 5 der Karte — die Auflistung aller Einträge je Ebene — ist
abgeleitet und steht zwischen zwei Markierungen:

```text
<!-- BEGIN: generierter Teil — nicht von Hand bearbeiten -->
…
<!-- END: generierter Teil -->
```

Er wird ausschließlich aus dem Katalog erzeugt:

```bash
python3 research/knowledge/render_map.py          # neu erzeugen
python3 research/knowledge/render_map.py --check  # nur prüfen
```

Die Prüfung ist Teil von `../validation/check_catalog.py` und damit Teil von
`NERVA_lean/check.sh`. Wird der generierte Teil von Hand verändert oder der
Katalog geändert, ohne die Karte neu zu erzeugen, schlägt die Prüfung fehl.
Die übrigen Abschnitte der Karte — die Ketten in §6, die Lücken in §7 — sind
handgeschrieben und liegen außerhalb der Markierungen.

## Pflege

Neue Aussagen entstehen zuerst hier und erscheinen danach in
`../KNOWLEDGE_MAP.md`. Die Reihenfolge ist in `../ROADMAP.md` → „Pflege der
Wissenskarte" beschrieben.
