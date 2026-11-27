# Erreichbarkeit

Dieser Ordner behandelt die Frage: **Kann** ein Sollzustand überhaupt
hergestellt werden — und wenn ja, durch welche Regeln?

## Zwei Arten von Erreichbarkeit

1. **Mechanismus-Erreichbarkeit.** Existiert ein konkretes System (also eine
   Instantiierung von `Research.System`), das den Sollzustand erfüllt? Der
   erste Meilenstein ist in dieser Hinsicht bereits beantwortet:
   `Research.Tam.milestone_two_association` und
   `Research.Tam.soft_milestone`.
2. **Notwendigkeits-Erreichbarkeit.** Ist der Sollzustand *überhaupt* erfüllbar,
   unabhängig von der konkreten Konstruktion? Das ist die stärkere Frage und
   für G4, G6, G7 offen.

## Stand je Sollzustand

| ID | Erreichbarkeit | Zeuge | Bemerkung |
|---|---|---|---|
| G0 | **ja** | `Research.Tam.soft_stability` | gilt unter `Tam.Params.Valid` |
| G1 | **ja** | `Research.Tam.milestone_two_association` | die Reize A und B sind unterscheidbar |
| G2 | **ja** | `Research.Tam.milestone_two_association` | Kanal A bzw. B trägt die Erfahrung |
| G3 | **ja** (teilweise) | `Research.Tam.milestone_two_association` | die `Selectivity`-Klauseln; eine volle `G3`-Instanz ist noch nicht konstruiert |
| G4 | **offen** | — | kein System formal konstruiert |
| G5 | **ja** (teilweise) | `Research.Tam.milestone_two_association` | `Acquisition`/`Retention` implizieren G5-Klauseln, aber eine `G5Witness`-Instanz ist nicht explizit |
| G6 | **offen** | — | kein System formal konstruiert |
| G7 | **offen** | — | kein System formal konstruiert |

Der Eintrag „teilweise" ist wichtig: der Meilenstein beweist *konkrete
Meilenstein-Prädikate*, nicht die vollen Sollzustände G3 und G5. Die
vollständigen `G3`- und `G5`-Zeugen zu konstruieren ist eine offene, kleine
Arbeit — sie ist in [`../ROADMAP.md`](../ROADMAP.md) unter M2 vermerkt.

## Erreichbarkeit vs. Erhaltung

Ein Sollzustand kann erreichbar sein, ohne *erhalten* zu sein. Beide Fragen
sind getrennt zu behandeln:

* **Erreichbarkeit** ist eine Existenzaussage über ein System.
* **Erhaltung** ist eine Universalaussage über alle Fortsetzungen.

Für G2 und G5 ist die Erhaltung bereits in die Definition eingebaut
(`persists`). Für G0 ist die Erhaltung durch `G0.local_step` gegeben. Für G1,
G3, G4, G6, G7 ist die Erhaltung noch nicht formalisiert — das ist eine
offene Frage (siehe `LR-0007` für G1).

## Werkzeuge

Der Rahmen liefert `System.Reachable`, `System.ReachableFrom` und
`reachable_advance`. Der letzte Satz ist das Werkzeug der Erreichbarkeitsanalyse:
*jeder* lokal erreichbare Zustand ist global erreichbar. Damit genügt es,
Eigenschaften an lokalen Schritten zu zeigen, um sie über alle Reizfolgen
auszuweisen — ohne Enumeration des Zustandsraums.
