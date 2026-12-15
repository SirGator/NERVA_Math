# Abgleich zu LR-0073

Ausgangspunkt sind die lokalen Git-Stände `NERVA` 3a17056,
`NERVA_Modell` f53cffb und `NERVA_Math` ae84654 mit den Ergänzungen zu
[LR-0073](../investigations/LR-0073.md). Die nachstehenden Vergleiche
beziehen sich auf die neuen Dateien `src/development/retina.rs` und
`relay.rs`, `research/examples/sensory_field.rs` sowie auf die Begleitdaten
unter `NERVA_Modell/research/sensory_field/results/`. Die
[Lean-Prüfung](CheckPerception.lean) setzt Parameter des Versuchs ein.

| Aussage | Rust oder Messung | Grenze |
|---|---|---|
| Rekonstruktion aus Anfangsbild und Änderungen | Adressierte vorzeichenbehaftete Differenzen in i16. Ein erneutes Einspielen vergleicht jeden RGB-Wert mit dem zweiten Bild. | Der erste Frame dient der Adaptation. Das Netz sieht Änderungen. Zwischen zwei Messzeitpunkten fehlen Zwischenbilder. |
| Positive Rezeptorantwort | Zwei Radien und vier Nachbarn pro Radius. Lateral höchstens 0,96 Abzug. | Ein positiver Kontakt kann unter der Schwelle bleiben. |
| Komplementäre Stromteilung | Vier aufeinanderfolgende Teilungen vor den getrennten lokalen Gewichten. | Exakte Gleichheit über reellen Zahlen. Im Rust-Test numerische Toleranz. Wiederholte Endpunkte sind eine vorgegebene räumliche Symmetrie. |
| Lokaler Faktor | Positive Eingänge nach Abklingen der alten Spannung und Aktivität, vor Integration des aktuellen Pakets. | Der Rechner verwendet f64 für den Faktor und f32 für Ströme und Zustände. Rundung, Sättigung, Refraktärzeit und Rückkopplung sind im skalaren Satz nicht enthalten. |
| Langsame Angleichung | Drei Ruhefenster zu 64 ms je Lernblock, wahlweise ohne Gewichtsangleichung. | Die Invariante gilt allein für die beiden Register eines ruhenden Kontakts. Eine affine Dynamik für das ganze Netz wurde nicht angenommen. |
| Präferenz und Unterbrechung | Gleicher Empfänger, gleiches Vorzeichen und ähnliche Gewichte der paarweise entfernten Kanten. | Verschiedene Quellen können verschieden aktiv sein. Die Gewebetiefe kennzeichnet keine erwiesene Funktion. |
| Weiterlernen | Abruf nach A, B und C im selben Gewebe. Gleiche Paaridentität für den Erhalt. | Sechs Motor-Bild-Paarungen, kein Nachweis der korrekten Ausführung allgemeiner Befehle. |

In der letzten Vergleichsserie wurden bei ruhendem Cursor 123 von 432
Zuordnungen für wiederholte Verzweigung ohne Zusatzregulation und 48 mit
Regulation gemessen. Mit Cursorbewegung waren es 46 und 44. Die jeweils
zwölf Startwerte teilen dieselben Bildschirmaufnahmen. Bei zwei Reizen
wechselte die Präferenz unter reguliertem Eingang 21 von 144 Mal, nach
vertauschter Kopplung 20 Mal. Diese Werte betreffen die Versuchsbedingungen.
Sie belegen weder thalamische Spezialisierung noch gelernte Aufmerksamkeit.

Die Tests `retinal_field`, `sensory_field` und der Wiederholungslauf
`sensory_field/verify.sh` prüfen verschiedene Ebenen. Eine
Verfeinerungsrelation zwischen Rust und Lean liegt nicht vor.
