# Anforderungen an die Forschung

Dieser Ordner hält die **Anforderungen an die Forschungstätigkeit** fest —
also daran, *wie* geforscht wird, im Gegensatz zu den Rahmenbedingungen R1–R8
des [`../SPEC.md`](../SPEC.md), die einschränken, *was* untersucht werden darf.

Die verbindliche Fassung steht in [`../SPEC.md`](../SPEC.md). Dieser Ordner
macht die Anforderungen operable und verweist auf die Stelle, an der sie
jeweils geprüft werden.

## Anforderungen an eine Untersuchung

| ID | Anforderung | Prüfpunkt |
|---|---|---|
| F-01 | Jede Untersuchung erhält eine ID `LR-####` und einen Bericht | `investigations/` |
| F-02 | Der Bericht enthält alle 15 geforderten Angaben (SPEC §6) | Vorlage in `investigations/README.md` |
| F-03 | Die verwendeten Annahmen werden mit ihrer ID zitiert | `assumptions/` |
| F-04 | Lean-Definitionen und Beweise werden benannt (Modul, Satzname) | `proofs/` |
| F-05 | Gegenbeispiele werden formalisiert, nicht nur beschrieben | `counterexamples/` |
| F-06 | Negative Ergebnisse werden genauso dokumentiert wie positive | Abschnitt „Fehlgeschlagene Ansätze" |
| F-07 | Offene Beweisziele sind als solche gekennzeichnet | `../STATUS.md` §3 |
| F-08 | Jede Erkenntnis erhält eine ID `F-##` | `findings/` |
| F-09 | Die Lean↔Rust-Übertragbarkeit wird je Ergebnis geprüft | `validation/` |
| F-10 | Vor neuen Definitionen werden bestehende Ergebnisse und Mathlib geprüft | Code-Review |

## Anforderungen an den Beweis

| ID | Anforderung | Mechanismus |
|---|---|---|
| B-01 | Kein `sorry`, kein `admit` in abgeschlossenen Modulen | `check.sh` |
| B-02 | Keine zusätzlichen Axiome | `#print axioms` |
| B-03 | Der Beweis ist mit der verwendeten Toolchain reproduzierbar | `lean-toolchain`, `lake-manifest.json` |
| B-04 | Definition, Hypothese und bewiesene Aussage sind getrennt | Modulstruktur |
| B-05 | Offene Ziele sind getrennt von abgeschlossenen Beweisen | `../STATUS.md` §3 |
| B-06 | Die gewünschte Systemeigenschaft wird nicht als Annahme vorausgesetzt | Review der Annahmen (`assumptions/`) |

## Anforderungen an die Priorisierung

| ID | Anforderung | Begründung |
|---|---|---|
| P-01 | Erkenntnisgewinn vor Beweisanzahl | SPEC §8 |
| P-02 | Keine redundanten Beweise | SPEC §8 |
| P-03 | Keine unbegründete Parameteroptimierung | SPEC §8 |
| P-04 | Keine umfangreichen Implementierungen ohne Forschungsfrage | SPEC §8 |
| P-05 | Keine rein lokalen Invarianten ohne Bezug zu G0–G7 | SPEC §8 |
| P-06 | Erfolgskriterien werden nicht an beobachtete Ergebnisse angepaßt | SPEC §8 |
| P-07 | Keine Änderung der Rust-Bibliothek allein aufgrund eines isolierten Beweises | SPEC §12 |

## Checkliste vor der Veröffentlichung einer Untersuchung

- [ ] Bericht mit ID `LR-####` angelegt, alle 15 Abschnitte gefüllt
- [ ] Annahmen mit IDs zitiert
- [ ] Lean-Sätze benannt (Modul + Name), `lake build` läuft
- [ ] `sorry`/`admit`-Suche über `research/` negativ
- [ ] Gegenbeispiele formalisiert (falls welche behauptet werden)
- [ ] Fehlgeschlagene Ansätze festgehalten
- [ ] Erkenntnisse mit `F-##` verlinkt
- [ ] Bezug zu G0–G7 angegeben
- [ ] Lean↔Rust-Übertragbarkeit geprüft und vermerkt
- [ ] `../STATUS.md` und `../ROADMAP.md` aktualisiert
