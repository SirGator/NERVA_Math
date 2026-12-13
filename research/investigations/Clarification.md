# Erkennen einer Wissenslücke und Wert einer Rückfrage

[Beweise](../lean/Research/Model/Clarification.lean) ·
[Ziel G19](../lean/Research/Cognitive/Metacognition.lean) ·
[KM-650 bis KM-674](../KNOWLEDGE_MAP.md)

## 1 · Was sich vom ersten Signal ablesen lässt

G19 verlangt in einem erreichbaren Zustand einen internen
Meldekanal. Bei hinreichend kleiner Abweichung bleibt er still.
Bei ausreichend großer Abweichung erreicht er die vorgegebene
Marge. Beide Fälle müssen im selben Gebiet auftreten.

Das Prüfmodell `audit` stellt für jede frühe Beobachtung den
Vorhersagefehler als null oder eins dar. Die äußere Beobachtung
und der interne Abruf sind verschiedene Eingänge. Das Fehlerbit
ist der Messwert der Umgebung. Den internen Abruf bestimmt allein
eine Funktion des frühen Codes. Der Zustand ist fest und
erreichbar. Es gibt keine Lernschritte in dieser Abstraktion.

Bei Toleranz null und Marge eins ist G19 genau dann erfüllt,
wenn der Meldekanal das Fehlerbit in jedem Fall trifft
(`exact_flag`). Es existiert genau dann ein solcher Leser, wenn
Beobachtungen mit gleichem Code immer denselben Fehlerstatus
haben (`observable`). Für die Rückrichtung genügt ein Leser, der
einen Code markiert, sobald es darunter einen Fehler gibt. Dieser
Existenzzeuge darf die gesamte Verteilung der Fehler kennen.
Der Beweis zeigt keinen Weg zum selbstständigen Erwerb.

Bei gleichem Code für einen richtigen und einen falschen Fall
ist perfekte Trennung unmöglich (`identical_code`). Mit
perfekter Trennung ist die Meldemenge auf jedem endlichen
Ausschnitt genau die Fehlermenge (`perfect_still_asks`).
Wenn jede Meldung eine Frage auslöst, begrenzt ein kleineres
Budget zwangsläufig die Vollständigkeit. Ein System könnte
seine internen Meldungen auch unabhängig von den nach außen
gestellten Fragen verwenden.

## 2 · Was eine zweite Beobachtung ändert

Für einen Fall sind a und b die Richtigkeitswerte vor und nach
der zusätzlichen Beobachtung. Der Ertrag ist b−a. Er ist +1
für eine Berichtigung, −1 für den Verlust einer richtigen
Antwort und sonst null (`events`, `useful_only_after`).
Er kann höchstens so groß sein wie der anfängliche Fehler
(`risk_bound`). Die Gruppe mit den meisten Fehlern kann dennoch
die schlechtere Wahl für eine Rückfrage sein (`risk_insufficient`).
Zwei nicht reparierbare Fehler liefern keinen Gewinn. Ein einziger
reparierbarer Fehler in einer gleich großen Gruppe kann genügen.

Die lokale Schaltung normiert Berichtigungen und Verschlechterungen
je aktivem Eingang mit demselben positiven Nenner. Das Vorzeichen
des jeweiligen Beitrags bleibt dadurch erhalten (`normalized_sign`).
Es folgt keine Kalibrierung der Summe mehrerer abhängiger Eingänge.

Seien u und v die Erträge bei passenden und falsch zugeordneten
Antworten mit u > v. Unter einem Mischanteil p passender Antworten
ist die Bilanz genau dann positiv, wenn p > −v / (u−v)
(`reliability_threshold`). Die Aussage setzt voraus, dass die
beiden bedingten Erträge in dieser Mischung gelten. Die Schätzung
auf einer endlichen Versuchsanordnung bestimmt keine allgemeine
Zuverlässigkeit von Menschen im Dialog.

## 3 · Welche Fälle bei gleichem Aufwand Vorrang haben

Bei einer festen Folgeentscheidung für jeden Fall ist die
abschließende Trefferzahl gleich der ursprünglichen plus der
Summe der Erträge auf der ausgewählten Teilmenge (`net`).
`repair_limit`, `repeated` und `one_more` beschreiben die
Fehlerobergrenze der möglichen Verbesserung, die Wiederholung
und den zusätzlichen Ertrag einer einzelnen weiteren Wahl.
Die Differenz zwischen der Annahme aller und nur einiger
Antworten ist die Bilanz der abgewiesenen Fälle (`guarding`).

Für zwei gleich große Auswahlen genügt es, die nur in jeweils
einer Menge enthaltenen Werte an einer gemeinsamen Schwelle zu
trennen. Dann ist die obere Auswahl mindestens so gut wie die
andere (`same_cost`). Für geschätzte Erträge gilt eine
quantitative Variante (`proxy_regret`). Wenn die gewählten
Erträge jeweils um höchstens ε überschätzt und die der
Alternative um höchstens ε unterschätzt werden, beträgt der
Verlust höchstens 2kε für k Fragen. Der Nachweis verwendet die
Summe dieser einseitigen Schranken. Diese Voraussetzung ist
weder für die Modellmarge noch für die erlernte Bewertung der
deutschen Anfragen empirisch gesichert.

`perfect_can_waste` gibt ein Beispiel, in dem das Abfragen
genau des einzigen Fehlers die Trefferzahl unverändert lässt.
Die Auswertung von G19 und die Prüfung der Wirksamkeit einer
Interaktion haben deshalb unterschiedliche Erfolgskriterien.

## 4 · Wortverbindungen

Die untersuchte Regel zieht von der gemeinsamen Anzahl die
bei produktförmigen Häufigkeiten erwartete Anzahl ab und
behält den positiven Teil. Ein immer aktives erstes Wort
liefert dann keinen Beitrag (`no_contrast`). Ein positiver
Beitrag ist genau bei einer gemeinsamen Anzahl über der
Grundrate möglich (`above_chance`). Es geht um Häufigkeiten,
die keine Ursache oder semantische Gleichheit nachweisen.

## 5 · Mehr Plätze oder eine bessere Unterscheidung

Ein Gedächtnis speichert für jeden belegten Code eine Antwort.
Unbesetzte Codes lassen die Anfrage offen. Für jede Kombination
aus Code und Ziel zählen wir die beobachteten Fälle. Die Zahl
der Treffer ist dann genau die Summe dieser Häufigkeiten für
die belegten Codes und ihre Antworten (`group_recall`).
Bei einer endlichen nichtleeren Zielmenge kann man für jeden
Code eine häufigste Klasse wählen (`modal_exists`).

Damit bekommt ein Platz den Wert der größten Häufigkeit zu
seinem Code. Bei gleichem Platzbedarf ist es optimal, die
höchsten Werte mit der zugehörigen Klasse zu belegen
(`optimal_keys`). Das folgt aus dem früheren Rangvergleich
`same_cost`. Freie Plätze kann man zum Vergleich auffüllen,
da kein Häufigkeitswert negativ ist. Die Schranke verwendet
alle Zielwerte. Die zeitliche Lernregel kann dahinter bleiben.

Die Wiederholung eines Codes erhält seine Häufigkeiten
(`duplicate_frequency`). Perfekter Abruf ist genau dann
möglich, wenn alle verschiedenen Codes in den Speicher passen
und jeder beobachtete Code ein eindeutiges Ziel hat
(`exact_recall_iff`). Ein zusätzlicher Hinweis kann mehr
Codes erzeugen und dadurch gleichzeitig Widersprüche auflösen
und den Platzbedarf erhöhen. Im Versuch prüft eine getrennte
Wiederholung mit stummem Grundausgang diese beiden Effekte.

Die empirischen Gegenstücke stehen in `NERVA_Modell/research/clarification`.
Die Lean-Aussagen betreffen mathematische Modelle. Die numerische
Ausführung, der Zugriffszeitpunkt von Hinweisen und die
Datenaufteilung werden mit separaten Tests kontrolliert.
