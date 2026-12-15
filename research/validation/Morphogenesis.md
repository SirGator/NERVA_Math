# Abgleich zu LR-0072

[Untersuchung](../investigations/LR-0072.md) und
[Einsetzungsprüfungen](CheckMorphogenesis.lean) verwenden die
Ausgangsstände NERVA_Math `1eb4627`, NERVA `24b8b89` und NERVA_Modell
`4b167dd` zusammen mit den jeweiligen Ergänzungen für LR-0072.
Die Versuchsquellen stehen in NERVA_Modell unter
`research/examples/morphogenesis.rs` und `research/morphogenesis/`.
Der Bericht enthält die elf Ergebnistabellen und die Eingangsfolgen.
Die mathematische Prüfung verwendet keine Rohdaten des Gastes.

| Modell | Rust und Messung | Einschränkung |
|---|---|---|
| DevelopmentField | `NERVA/src/system/supply.rs` berechnet den Abstand zum Ziel in drei Dimensionen. Die beiden Vorräte sind im Hauptversuch gespiegelt. Die Einsetzungsprüfung deckt den Würfel ab. Kein Antrag im Hauptversuch verfehlte beide Quellen. | Reelle Gleichungen beschreiben ideale Anteile. Rust verwendet Koordinaten als f32, Abstände und Lose als f64. Eine konkrete Folge pseudorandomisierter Entscheidungen wird dadurch nicht verifiziert. |
| GrowthBudget | `NERVA/src/system/growth.rs` sammelt zunächst erfolgreiche Vorschläge, prüft die Vorräte und übernimmt die Mutation gemeinsam mit den Zählern. Bei 56 Fenstern ergibt sich 285 + 57 = 342 als Grenze. Der beobachtete Höchstwert in beiden Hauptserien war 334. | Lean rechnet über natürlichen Zahlen mit letzter Nachfüllung. Rust füllt vor der nächsten beobachteten Grenze auf. Gleiche Ausgaben, gegebenenfalls unterschiedlicher Endbestand. Die Berichtszähler sättigen bei der größten vorzeichenlosen 64-Bit-Zahl. Eine Lernpause sammelt keine Nachfüllungen an. |
| ReturnPath | Die neuen 64 Zellen beginnen ohne Kontakt zurück. Die Prüfung setzt die Trennung bei Kennung 512 ein. Der Versuch zählt direkte Rückkontakte und prüft schwachen Zusammenhang ohne Orientierung. | Es wird keine vollständige gerichtete Erreichbarkeit behauptet. Ein Rückkontakt kann bei der Auswertung stumm bleiben. Versorgungs- und Lernkonkurrenz vor dem Eingriff werden nicht rückgängig gemacht. |
| EffectOnset | Binäre Zellmengen aus nativen Impulsen. Motorische Eingabe bei 1.100 µs, Verzögerung pro Kontakt 1.000 µs, erste Grenze einschließlich 2.100 µs. Langes Fenster unter 16.000 µs. Das Vergleichsmuster enthält 24 Zellen. | Die Laufzeitgrenze bezieht sich nur auf den neuen Impuls. Eine Auslassung wiederholt jede Vorgeschichte bis zur geprüften Handlung separat. Die Rangberechnung gehört allein zur Messung. |

Die Kontrollläufe prüfen gleiche Ausgangsgraphen je Startwert. Nach B
verwenden die Läsionsarme denselben Graphen vor dem Eingriff. Der
Gewichtsabzug ist innerhalb der Rundung je Kontaktpaar abgestimmt.
Gruppenbezeichnungen, richtige Antworten und die Auswertung fließen
nicht in die lokale Lernregel ein. Die Form der Reizelektroden und die
zeitliche Paarung sind äußere Versuchsbedingungen.
