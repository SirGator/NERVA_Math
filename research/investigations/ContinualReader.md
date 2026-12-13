# Wann schützt das Weiterlernen eine frühere Antwort?

[Lean-Modul](../lean/Research/Model/ContinualReader.lean) ·
[Nachzählung](../validation/ReplayContinualReader.lean) ·
KM-800 bis KM-829 · [Korrektur ganzer Pfade](PathUpdate.md) ·
[Wortgruppen](CategoryMemory.md)

## Eine Korrektur

Ein NERVA-Leser vergleicht den gezeigten Pfad mit seinem derzeitigen
Konkurrenten. Der Vektor d enthält die Differenz der Kontaktzählungen
für beide Pfade. Mehrfache Vorkommen gehen mit Vorzeichen ein.
Die Differenz der beiden Bewertungen beträgt ⟨w,d⟩. Die aktuelle
Lücke g ≥ 0 misst den noch fehlenden Abstand. Im Modell rechnen
wir mit rationalen Zahlen und betrachten den gewählten Konkurrenten
als fest. Ein neuer Konkurrent kann im nächsten Schritt gewinnen.

Für einen Eingang mit k Nutzungen während eines früheren Durchgangs
wählen wir mᵢ = 1/(1+k). Alle Kontakte desselben Eingangs erhalten
denselben Faktor. Für die starre Sperre sind auch Nullen erlaubt.

    B = Σᵢ mᵢ dᵢ²
    t = min(1, g/B)
    Δᵢ = t mᵢ dᵢ

Bei B = 0 bleibt der Zustand stehen. Für nichtnegative Faktoren ist
dies genau dann der Fall, wenn sämtliche von null verschiedenen
Differenzkomponenten gesperrt sind (`blocked_iff`). Schon eine
erfüllte Lücke kann ebenfalls einen Schritt verhindern.

* `local_distance` ergibt ⟨Δ,d⟩ = min(g,B). Die Lücke wird genau
  für g ≤ B geschlossen (`sufficient_room`).
* `equal_progress` vergleicht denselben Schritt mit einer gleichmäßigen
  Verteilung Δ′ = d min(g,B)/Σᵢ dᵢ². Beide erzielen denselben Fortschritt.
  Dieser Vergleich gilt aus demselben Zustand. Der nächste Zustand
  und alle späteren Konkurrenten können sich unterscheiden.
* Bei strikt positiven Faktoren hat der lokale Schritt unter allen
  Änderungen v mit ⟨v,d⟩ ≥ min(g,B) die geringsten Kosten
  C(v) = Σᵢ vᵢ²/mᵢ. Genauer gilt C(Δ) + C(v−Δ) ≤ C(v)
  (`least_cost`). Der Minimierer ist eindeutig (`unique_move`).
  Das gewählte Maß bewertet Änderungen an oft genutzten Eingängen
  teurer. Ob Nutzung die Wichtigkeit für eine alte Aufgabe erfasst,
  bleibt eine empirische Frage.

Die Konstruktion knüpft an die Online-Korrektur mit einem Mindestabstand
von [Crammer et al.](https://www.jmlr.org/papers/v7/crammer06a.html)
an. Die Zählregel und die Wahl der Kosten sind hier Modellannahmen.

## Zwei verschiedene Grenzen

Eine frühere lineare Messung v ändert sich um t Σᵢ mᵢ dᵢ vᵢ.
Für d = (1,1), m = (1/3,1), g = 1 ergibt die lokale Lösung (1/4,3/4),
die gleichförmige (1/2,1/2). Die erste Komponente ändert sich weniger,
die zweite mehr (`unequal_old_effect`). In Gegenrichtung −d sinkt
der Abstand bei jeder erfolgreichen Korrektur (`competing_directions`).

Eine Garantie unter **allen** möglichen Differenzen und nichtnegativen
Lücken besteht bei m ≥ 0 genau dann, wenn v ausschließlich gesperrte
Kontakte liest (`universal_guard`). Für die Notwendigkeit genügt d = v
und g = B. Bei eingeschränkten realen Lehrpfaden kann schon weniger
Schutz ausreichen. Für beliebige endliche Lernfolgen und ein Mittel
mit Koeffizientensumme eins bleibt eine geschützte Messung erhalten
(`guarded_stream`, `guarded_mixture`).

Sind alle Messungen der Absicht und die Messungen der Pfade bei dieser
Absicht geschützt, bleibt auch die zweistufige deterministische Antwort
erhalten (`two_stage_reading`). Erforderlich sind die **gleichen
Eingänge** bei beiden Abrufen für diesen Schluss. Schon bei w = (0,0),
m = (0,1), d = (1,1) und g = 1 trennt der Schritt die beiden zunächst
äquivalenten Eingänge (1,0) und (1,1) (`changed_input_counterexample`).
Ein erweitertes Wörterbuch kann genau diesen Zusatz erzeugen.

## Abgleich mit dem Versuch

Im Versuch `NERVA_Modell/research/continual_reader` prüft die starre
Kontrolle alle alten Eingänge. Bei den 1 720 deutschen und den 2 724
englischen früheren Testsätzen mit gleicher aktiver Adressfolge blieb
jede Antwort erhalten. Auf den übrigen früheren Sätzen änderten sich
85 bzw. 31 Antworten. In beiden Richtungen schützt die weichere Regel
die erste Sprache im Mittel deutlich besser als direktes Weiterlernen.
Bei einzelnen Fragen verliert sie trotzdem zuvor richtige Antworten.

Die ausführbare Prüfung liest je Satz die Gleichheitsklassen von Ziel
und neun Antworten, eine Paarungsnummer und das Kennzeichen für gleiche
Eingänge. Sie verwirft doppelte Kennungen oder Änderungen unter der
Sperre auf den so gekennzeichneten Sätzen. Sie zählt alle Gewinne,
Verluste, Antwortänderungen und beidseitigen Treffer unabhängig nach.
Die Zuordnung der Klassen, die Adressvergleiche und die Datenaufbereitung
bleiben Aufgaben des Exporteurs. Die Beweise erfassen die rationale
Regel. Die Rust-Gleitkommarechnung, die Korpusqualität, die konkrete
Trefferquote und die umfassenden Ziele G5 und G9 sind damit offen.
