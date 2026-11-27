# Archiv

Dieser Ordner enthält abgeschlossene Forschungsarbeiten, die **nicht** weiter
verfolgt werden.

## Aufnahmekriterien

Ein Gegenstand kommt hierher, wenn

* die Fragestellung beantwortet ist,
* der Befund in [`../findings/`](../findings/) oder
  [`../counterexamples/`](../counterexamples/) dokumentiert ist,
* die zugehörige Untersuchung in [`../investigations/`](../investigations/)
  abgeschlossen ist,
* und die Richtung bewusst aufgegeben wurde — mit Begründung.

## Was hierher gehört

* **Widerlegte Ansätze**, deren Widerlegung endgültig ist und deren Gegenteil
  nicht weiterverfolgt wird.
* **Verworfene Modellvarianten** mit dokumentierter Begründung.
* **Abgeschlossene Einzeluntersuchungen** ohne Anschluss.

## Was hierher *nicht* gehört

* Offene Beweisziele — die stehen in [`../STATUS.md`](../STATUS.md) §3.
* Noch nicht begonnene Arbeiten — die stehen in [`../ROADMAP.md`](../ROADMAP.md).
* Widersprüchliche oder unvollständige Beweise — das sind Arbeitsstände und
  gehören in die laufende Untersuchung.

## Inhalt

### A-1 — Die „Erhaltung über einen Schritt" als dauerhafte Speicherung

* **Gegenstand:** die Lesart des Meilensteins, `Retention(A after B)` als
  Aussage über *dauerhafte* Speicherung.
* **Abschließende Untersuchung:** `LR-0011`
* **Befund:** [`../findings/F-10.md`](../findings/F-10.md) — die Erhaltung über
  einen B-Schritt ist eine Aussage über *einen* Zeitschritt. Unter `theta > 0`
  fällt der Inhalt von A nach endlich vielen B-Schritten exakt auf Null
  (`Research.Tam.tam_no_durable_retention_A`).
* **Grund der Nichtverfolgung:** Die Richtung „ein Schritt genügt" ist
  widerlegt und wird nicht weiterverfolgt. An ihre Stelle tritt die
  offene Frage nach einem Mechanismus für dauerhafte Erhaltung
  (Kandidat M-8 in [`../mechanisms/`](../mechanisms/)).
* **Datum:** 27. November 2026

### A-2 — Lokalität als Kanalunabhängigkeit

* **Gegenstand:** die Lesart von `Locality` als Zusicherung, die Lernkanäle
  seien unabhängig voneinander.
* **Abschließende Untersuchung:** `LR-0012`
* **Befund:** [`../findings/F-11.md`](../findings/F-11.md) und die Korrektur in
  [`../findings/F-8.md`](../findings/F-8.md) — `Locality` schließt nur
  *direkte* Kreuzrede aus; die Kopplung über den postsynaptischen Antrieb
  bleibt möglich (`Research.Tam.locality_not_sufficient`).
* **Grund der Nichtverfolgung:** Die Gleichsetzung ist widerlegt. Die
  *gültige* Forderung — `Research.ChannelIndependence` — ist als eigener
  Sollzustand in `Research.Goals` festgehalten und wird in
  [`../reachability/`](../reachability/) weiterverfolgt.
* **Datum:** 27. November 2026

## Protokoll für die Aufnahme

| Feld | Inhalt |
|---|---|
| Gegenstand | Was wird archiviert? |
| Abschließende Untersuchung | `LR-####` |
| Befund | Wo steht das Ergebnis? |
| Grund der Nichtverfolgung | inhaltlich, nicht nur „Zeit“ |
| Datum | |
