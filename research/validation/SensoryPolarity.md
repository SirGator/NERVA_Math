# Welche Kernkontakte kann die Abbauregel entfernen?

Im rekurrenten [Sensory-Modell](https://github.com/SirGator/NERVA_Modell/blob/d0ca145852d4fa0fd34d2052ebef78fcedecb2ca/Modell/src/model.rs#L508-L517)
bewertet [ExcitatoryCausalUtility](https://github.com/SirGator/NERVA/blob/4f2a8de084ebab9c90eb8ce10b8d6f9ae9946d51/src/learning/excitatory_utility.rs#L62-L77)
nur Verbindungen mit erregender Quelle. Bei einer hemmenden Quelle
[entfernt die Abbauregel den Eintrag aus der Beobachtungsliste](https://github.com/SirGator/NERVA/blob/4f2a8de084ebab9c90eb8ce10b8d6f9ae9946d51/src/development/pruning.rs#L269-L295).
Nur Einträge dieser Liste können anschließend
[zum Abbau vorgeschlagen werden](https://github.com/SirGator/NERVA/blob/4f2a8de084ebab9c90eb8ce10b8d6f9ae9946d51/src/development/pruning.rs#L350-L386).

Der [Lean-Nachweis](CheckSensoryPolarity.lean) betrachtet Kontakte zwischen
Kernzellen bei fester Zellzuordnung und Polarität. Er setzt voraus, dass
alle Abgänge dieser Regel unterliegen. Für beliebig viele erfolgreiche
Entwicklungsschritte mit anfänglich $I$ hemmenden und $E$ erregenden
Kontakten, Neubildungen $B_I,B_E$ und erregenden Abgängen $D_E$ gilt

$$
I'=I+B_I,\qquad E'+D_E=E+B_E.
$$

Die **absolute Zahl hemmender Kontakte kann nicht sinken**. Ihr Anteil
kann dagegen sinken, wenn ausreichend viele erregende Kontakte hinzukommen.
Bei positiven Gesamtzahlen gilt genau

$$
\frac{I'}{I'+E'}>\frac{I}{I+E}
\quad\Longleftrightarrow\quad
I B_E < E B_I + I D_E.
$$

Für die beobachteten Bestände $(390,1654)$ und $(650,133)$ steigt der
Anteil von 19,08 auf 83,01 %. Daraus folgen 260 neue hemmende Kontakte
und 1.521 mehr erregende Abgänge als Zugänge. Die gesamte Zahl der
erregenden Abgänge bleibt aus den beiden Beständen allein unbestimmt.

Ein höherer Anteil belegt keine stärkere Hemmwirkung. Schon zwei
ankommende Impulse mit Betrag je 0,25 liefern zusammen weniger als
ein Impuls mit Betrag 1. Um eine Wirkung zu prüfen, braucht man etwa
die zeitlich aufgelösten Ankünfte und gepaarte Eingriffe auf Modellkopien.

Die Prüfung läuft im eingerichteten Projekt mit `lake env lean -DwarningAsError=true research/validation/CheckSensoryPolarity.lean`.
