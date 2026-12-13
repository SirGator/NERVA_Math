# Wann reicht die Wiederverwendung von Teilaufträgen?

[Lean-Modul](../lean/Research/Model/TreeAssembly.lean) ·
[Nachrechnung](../validation/ReplayTreeAssembly.lean) ·
KM-760 bis KM-769 · [Kopiergrenzen](SegmentMemory.md)

Ein Leser kann einen Teilauftrag wie „Oma anrufen“ als Ganzes abrufen
oder seine Struktur aus kleineren Entscheidungen zusammensetzen.
Beide Mechanismen haben verschiedene notwendige Voraussetzungen.

## Abruf als Ganzes

Der Speicher liefert für einen Schlüssel einen vollständigen Kindbaum
oder keinen Teilauftrag. Bei beliebiger freier Wahl und Wiederholung
der Schlüssel genügt es, dass jedes gewünschte Kind im Wertebereich
liegt. Das ist auch notwendig (`cover_iff`). In der Anwendung
beschränken die erkannten Wörter und Rollen die wählbaren Schlüssel
weiter. Fehlt ein benötigtes Kind bereits unter **allen** inneren
Trainingsbäumen, kann kein Schlüssel zum vollständigen Ziel führen
(`missing_child`). Dabei dürfen andere Kinder beliebig gut passen.

## Lokale Regeln

Ein Knoten steht für eine Absicht. Seine Regelnummer kennzeichnet
die Absicht und die Multimenge der unmittelbaren Rollen samt Typ der
folgenden Absicht oder Blattzeichen. Eine Ebene wird je Absicht
verbraucht. Alle Kinder erhalten die gleiche Resttiefe.

`build_iff` trennt zwei Bedingungen, die für einen gegebenen,
bereits typisierten Kandidaten zusammen notwendig und hinreichend sind.

1. Alle Äste passen in die verfügbare Tiefe.
2. Alle darin benutzten Regeln stehen zur Verfügung.

`untrained` schließt den Aufbau bei jeder Tiefe aus, wenn eine
benötigte Regel fehlt und der Vorrat fest bleibt. `recombination`
gibt ein Gegenbeispiel zur Annahme, man könne nur vollständige
Trainingsbäume bilden. Zwei verschiedene übergeordnete Absichten
verwenden dieselbe innere Absicht mit verschiedenen Argumenten.
Die zweite Variante des Kindes kann auch unter der ersten
übergeordneten Absicht auftreten.

## Nachrechnung und Geltung

`ReplayTreeAssembly.lean` liest die 13 424 deutschen MTOP-Trainingsbäume
und 3 549 Testbäume in Postorder. Die Nummern für ganze Bäume,
Formen und Regeln stammen aus der kanonischen Darstellung in
`NERVA_Modell/research/segment_memory/verify_tree.py`. Das Programm
rekonstruiert die Kinderlisten, sammelt das Inventar auf Training
und zählt die Treffer anhand der Ziel- und Ausgabenummern.
Die technische Grenze von 16 Ebenen wird durch die Knotenzahl
gegen Abschneiden abgesichert. Die gelernte Anwendung erlaubt vier.

Von 264 verschachtelten Zielen enthielten 161 mindestens ein
direktes Kind, das als vollständiger innerer Baum im Training fehlte.
Der Speicher traf dort null, der gelernte Leser 54. Von 33 Anfragen
mit neuer verschachtelter Form bestanden 19 nur aus bekannten
Regeln. Davon traf der Leser vier. In den übrigen 14 Anfragen
fehlte mindestens eine Regel und der Leser traf fünf. Er darf
Rollen einzeln vorhersagen und ist dadurch keinem festen Inventar
ganzer lokaler Regeln unterworfen. Bei diesem Vergleich zählen
Wörter für die vollständigen Treffer und für die Identität eines
gespeicherten Kindes. Die Form und die Regelnummer lassen Wörter weg.

Die Prüfung beanstandet einen behaupteten Speichertreffer mit
unbekanntem Kind, eine bekannte Form mit unbekannter Regel und
fehlende Kinder im Eingabestrom. Sie setzt die Identitäten und die
Zuordnung vom Rohtext zu Bäumen voraus. Weder das Erlernen der
Regeln noch die Zuverlässigkeit auf neuen Daten folgt aus den Sätzen.
