# Wann gilt eine Korrektur für beide Verwendungen?

[Lean-Modul](../lean/Research/Model/RoleMemory.lean) · KM-675 bis KM-699 ·
[Projektziele](../GOALS.md)

Das Experiment liegt im Schwesterprojekt unter
`NERVA_Modell/research/role_memory`.

## Die fehlende Beobachtung

Ein Wort hat im ersten Zusammenhang zunächst die Rolle 0. Im zweiten
beobachten wir nun die Rolle 1. Zwei Erklärungen sind verträglich.
Entweder soll das Wort künftig überall die Rolle 1 tragen oder die
alte Verwendung bleibt bei 0. Beide liefern dieselbe Folge beliebig
vieler richtiger Beobachtungen im zweiten Zusammenhang. Daraus kann kein
deterministischer Leser beide alten Antworten rekonstruieren
(`identical_new`, `impossible`). Unter den beiden Einzelabfragen
entscheidet genau die nach der alten Verwendung (`informative_iff`).

Bei gleicher Gewichtung beider Welten und beider Verwendungen sind
selbst mit zwei sicheren neuen Treffern höchstens drei von vier
Antworten im Erwartungswert richtig, sofern die alte Antwortverteilung
in beiden Welten dieselbe ist. Die Wahrscheinlichkeit der einen alten
Antwort plus der der anderen ist höchstens eins (`balanced_ceiling`).
Andere Hinweise wie die Reihenfolge der Wörter oder Signale über
vorherige Platzfreigaben können diese Voraussetzung aufheben.

## Erhalten und umlernen

Der Speicher beginnt leer. Nach der ersten allgemeinen Zuordnung
löst ein abweichender Wert am zweiten Eingang einen Konflikt aus.
Der alte Eingang bleibt bis zur Klärung offen. Weitere gleiche
Beobachtungen am zweiten Eingang bestätigen nur das schon Bekannte.
Eine richtige Beobachtung am alten Eingang genügt. Bleibt die
Differenz bestehen, trennen sich die Speicherplätze, sonst wird
wieder einer frei (`no_confirmation`, `recheck`, `release`).

Die Folge links 1, rechts 0, links 1 baut aus dem leeren Zustand
ein getrenntes Paar auf. `retained` zeigt per Induktion über alle
weiteren zulässigen Geschichten aus Pausen und Schreibvorgängen
rechts, dass links 1 erhalten bleibt. `revisable` beweist danach
das bestehende Prädikat `G9 net 0 1 write none 1 1`. Ein Schritt
rechts genügt zum Setzen und zum Löschen bei Abstand eins. Leere
Schritte ändern auch nach beliebig langer Pause keinen Wert.

Die garantierte Stabilität setzt diese Unterrichtsfolge, korrekte
Rückmeldungen und die Trennung im Modell voraus. Sie gilt weder
für beliebige neue Lektionen links noch automatisch für den
mehrwertigen Rust-Speicher, den Absichtsleser oder ein Spiking-Netz.

## Wie viele Zusatzplätze genügen?

Alle Wörter besitzen anfangs einen Grundplatz. Vor dem jeweils
nächsten Konflikt wurde der vorige bereits geprüft. Die dauerhafte
Zusatzbelegung `kept` zählt verbliebene Unterschiede. Der vorläufige
Eintrag benötigt immer einen freien Platz. Für jede nichtleere
Folge gilt deshalb exakt

```
reserve (xs ++ [b]) = kept xs + 1
fits k xs ↔ reserve xs ≤ k
```

Der Zusatzbedarf übersteigt den Endbedarf um höchstens eins.
Ein Wechsel vor einem bleibenden Unterschied passt in einen freien
Platz, die umgekehrte Reihenfolge benötigt zwei. Diese Grenze
betrifft die Annahme aller vorläufigen Einträge. Wird einer abgewiesen,
kann eine weitere Lektion trotzdem einen richtigen Endwert herstellen.
Gleichzeitig ausstehende Konflikte auf mehreren Wörtern fallen aus dem
Modell heraus.

## Vom Wort zum Auftrag

`safe_elsewhere` und `shared_damage` trennen den Schutz durch
unterschiedliche Adressen von der Nebenwirkung bei gleicher Adresse.
Sie betreffen den direkt überschriebenen Wert. Die Eindeutigkeit
eines endlichen Hashs ist keine Annahme über reale Texte.
Bei unveränderter Absicht gewinnt die ganze Anfrage genau dann
einen Treffer, wenn die Absicht schon stimmt und die Argumente
erst durch die Änderung vollständig richtig werden.

Eine konvexe Mischung behält eine gemeinsame Rangfolge zweier
Kandidaten bei. Bei gegensätzlichen strikten Präferenzen mit
Vorsprüngen u und v kippt die Wahl genau bei p = u / (u + v).
Das gilt für dieselben Kandidaten mit denselben Nebenbedingungen
und bereits eingerechneten Zuschlägen. Die Sätze begründen keine
optimale Lernrate oder Mischungswahl auf zukünftigen Daten.
