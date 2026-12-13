# Wann braucht die nächste Korrektur einen zusätzlichen Platz?

[Lean-Modul](../lean/Research/Model/Allocation.lean) · KM-630 bis KM-649
in der [Wissenskarte](../KNOWLEDGE_MAP.md) · Bezug zu G5, G6, G8 und G9

## Zwei Arten des Lernens

Die erste Stufe liest eine Summe gewichteter aktiver Eingänge.
Beim Unterricht werden Beiträge zum Ziel erhöht und gleich viele
Beiträge zum stärksten Rivalen vermindert. Die Idee des Schrittes
stammt vom [passiv-aggressiven Lernen](https://www.jmlr.org/papers/v7/crammer06a.html).
Bei n aktiven Eingängen und bisherigem Abstand d erhält jede Seite
pro Eingang den Betrag max(0, 1−d)/(2n). `own_gap` beweist für
rationale Summen den neuen Abstand max(1, d) gegenüber diesem
Rivalen. Drei mögliche Antworten genügen für ein Gegenbeispiel
zur Garantie eines richtigen Abrufs nach einer Lektion. Bei den
Werten 0, 4 und 3 entstehen 2,5, 1,5 und 3. Der dritte Ausgang
war am Schritt unbeteiligt und gewinnt nun (`third_winner`).

Ein alter Reiz mit k gemeinsamen Eingängen erfährt am selben
Ausgangspaar eine Verschiebung von 2kδ (`interference`). Ein
größerer alter Vorsprung genügt für den Erhalt der Rangfolge
(`protected_winner`). Bei voneinander abweichenden Lernstärken
genügt der mittlere Faktor, um auf dem gerade unterrichteten
Reiz die gleiche Summenänderung zu erhalten (`matched_gain`).
Schon zwei Eingänge erlauben auf Teilreizen andere Änderungen
(`redistribution`). Die Gleichheit bezieht sich auf denselben
Ausgangszustand und genau einen Schritt. Im weiteren Verlauf
können sich schon die ausgewählten Rivalen unterscheiden.

## Feste allgemeine Antwort und exakte Korrekturen

Ein Schlüssel bezeichnet eine Menge aktiver Eingangskanäle.
Für zwei nicht leere Mengen ist der Dice-Wert genau eins, wenn
die Mengen übereinstimmen (`full_match`). Mehrere Texte können
auf denselben Schlüssel fallen. Ein identischer vollständiger
Eingang kann bei demselben deterministischen Leser nicht zwei
widersprechende Ziele erfüllen (`collision`). Weitere Eingänge
oder ein anderer Kontext ändern diese Voraussetzung.

Ohne Speichereintrag entscheidet die Basis (`absent`). Eine
Korrektur schreibt den Zielwert am betroffenen Schlüssel. Bei
Übereinstimmung der Basis mit dem Ziel genügt das Löschen.
`teach`, `preserve` und `admission` präzisieren die Garantien
der gezielten Aktualisierung ohne Verdrängung.

Sind auf einer endlichen Menge verschiedener Schlüssel E
Basisantworten falsch und B Plätze belegt, bleiben mindestens
max(0, E−B) Fehler (`faults`). Alle Ziele sind genau dann
darstellbar, wenn das Budget mindestens E beträgt (`capacity`).
Es genügt, jedem abweichenden Schlüssel genau einen Eintrag zu
geben. Enthaltung kann als eigener Wert im Antworttyp auftreten.
Zellen mit mehreren Schlüsseln, unscharfer Ähnlichkeit oder
veränderlicher Basis fallen nicht unter diese Fehlerschranke.

## Wann die Endgröße täuscht

`peak_iff` betrachtet die maximale Größe der ideal benötigten
Ausnahmemenge über alle Anfangsstücke einer Folge. `stream_budget`
verbindet diese Größe mit der Darstellbarkeit nach jedem
Anfangsstück auf einem festen Gebiet. Im Binärcode bedeutet
wahr eine Ausnahme zur konstant falschen Basis. Die passende
Belegung darf für jedes Anfangsstück neu gewählt werden. Das
ist noch keine Garantie für eine bestimmte Online-Regel.

Ein neuer und ein bisher belegter Schlüssel genügen für einen
Unterschied von einem Platz. Zuerst löschen und dann aufnehmen
benötigt nur die anfängliche Kapazität. In umgekehrter Reihenfolge
steigt der Bedarf vorübergehend um eins (`release_first`).
Die idealen Endmengen sind gleich (`same_final`). Ein durch
Überlauf verlorener Schlüssel kommt in einer Folge ohne erneute
Ansprache nicht von selbst zurück (`lost_until_relearned`).
Bei zwei weiterhin gültigen Kandidaten und nur einem Platz ist
mindestens einer ungeschützt (`eviction_dilemma`).

Im zugehörigen NERVA-Versuch steht diese Vorhersage neben einer
Prüfung der wirklichen Belegung für jeden Lehrschritt. Die
Ergebnisse gelten für den beschriebenen Abruf. Lean prüft hier
die Mathematik mit rationalen Zahlen und endlichen Mengen.
Die Rust-Implementierung, Gleitkommaarithmetik und das Lernen
aus realen Texten haben eigene empirische Kontrollen.
