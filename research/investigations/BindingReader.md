# Wann hängt der Anfang vom Ende ab?

Zum [Lean-Modul](../lean/Research/Model/BindingReader.lean) gehört
der Versuch `NERVA_Modell/research/binding_reader`. Er setzt
voraus, dass die Frage und der gelesene Abschnitt bereits in
lokale Ströme umgesetzt sind. Jede Textposition bezeichnet ein
Unterwort. Ein mögliches Zitat beginnt bei i und endet bei j,
mit i ≤ j. Nur Kombinationen innerhalb desselben Fensters werden
direkt gegeneinander bewertet.

## Ein überprüfbarer Unterschied

Für eine Tabelle f aus möglichen Anfängen und Enden sei

```text
D = f(a,c) + f(b,d) − f(a,d) − f(b,c).
```

Dazu müssen alle vier Ausschnitte zulässig sein. Wenn ein Leser
nur den Anfangsstrom und den Endstrom addiert, ist D null.
Umgekehrt reicht das Verschwinden aller Differenzen zu einer
gemeinsamen Ecke, um die Tabelle in genau dieser Form darzustellen
(`additive_iff`). Jede gleichmäßige Annäherung durch getrennte
Werte hat mindestens den Fehler |D|/4 (`uniform_error`). Das
beschränkt den letzten Rechenschritt auch dann, wenn dessen
Eingabewerte aus einem komplexen Sprachmodell stammen.

Eine direkte Folge ist `no_switch`. Bevorzugt die gemeinsame
Auswertung beim Ende c den Anfang a gegenüber b, muss ein rein
additives Modell dieselbe Reihenfolge auch beim Ende d einhalten.
Das gilt für feste Eingänge und überschneidende Kandidaten.
Ändert man die Frage, kann bereits der Encoder andere Ströme
liefern. Auch eine Verschiebung der Fenstergrenze kann die
verfügbare Auswahl verändern.

Bei zwei aufeinanderfolgenden Anfängen und zwei anschließenden
Enden treibt die erste Position eine NERVA-Zelle mit +1, die
zweite eine eigene Zelle mit −1 an. Pro Zeitschritt bleibt der
Anteil r erhalten. Der erste Endpunkt gewichtet das Potenzial
mit g, der zweite mit −g. Bei Anfangsströmen a und b folgt aus
`switch_iff` die exakte Bedingung für die Umkehr der Rangfolge

```text
−g (r² + r) < a − b < g (r³ + r²).
```

Bei vollständiger Löschung ist das Intervall leer. Für gleiche
Anfangsströme und g, r größer null gelingt der Wechsel in exakter
Rechnung. Schon a = 1, b = 49/50, g = 1/4 und r = 3/4 ergeben
ein Beispiel mit verschiedenen Anfangsströmen. Der Satz zeigt
Darstellbarkeit. Ob eine gelernte Gewichtung diese Möglichkeit
bei realen Fragen ausnutzt, bedarf einer Messung.

## Messung und Grenzwerte

Im Versuch stehen pro Anfang 16 NERVA-Zellen mit vier
Zeitkonstanten bereit. Die Auswertung rundet die abgelesenen
Zellpotenziale und Endgewichte auf dem Gitter mit Einheit
Q = 2²⁰. Die ungekoppelten Randwerte werden mit S = 4 Q²
skaliert. Bei den ganzzahligen Werten x des Anfangs, z des
abgeklungenen Zustands und y des Endes prüft der Code
|zᵢ| ≤ |xᵢ| ≤ Q sowie |yᵢ| ≤ Q. Somit gilt nach `bounded`

```text
|∑ zᵢ yᵢ| ≤ Q min(∑ |xᵢ|, ∑ |yᵢ|) ≤ 4 S.
```

Liegt schon die Summe aus den Randströmen und dieser oberen
Schranke unter dem aktuellen zweiten Platz, kann diese Kombination
keinen der beiden besten Plätze erreichen (`skip`). Bei Gleichheit
wird nachgerechnet. Die Schleifen in Rust und ihre
Gleichstandsregel werden separat getestet. Die lokale Schranke
allein ist kein formaler Nachweis für das Gesamtergebnis einer
Implementierung.

Bei Randbeträgen bis zu 1 024 S ist der vollständige Betrag
bis 2 052 S begrenzt. Die Differenz zweier solcher Werte passt
in ein vorzeichenbehaftetes 64-Bit-Wort (`safe_score`, `safe_gap`).
Zwischen zwei Fenstern wird je Kandidat auch der Wert einer
leeren Alternative abgezogen. `across_windows` zeigt, dass selbst
die vier zusätzlichen Beiträge zusammen eine strikte Differenz
von mehr als 16 S nicht umkehren können.

Die Sätze rechnen über rationalen Zahlen beziehungsweise
ganzen Zahlen. Die Funktion der Zeitkonstanten im Neuron, die
Gleitkommaauswertung, die Tokenisierung, die Vorhersage des
Encoders und die semantische Korrektheit einer Antwort bleiben
außerhalb dieser Beweise.

## Wenn zwei Quellen konkurrieren

Für jede Quelle ist der Wert der beste Zitatwert nach Abzug
des Werts der leeren Alternative im selben Fenster. Gegenüber
einer gemeinsamen Verschiebung aller Quellenwerte ist eine
Entscheidung über den Abstand invariant (`common_shift`).
Der stärkste Konkurrent genügt (`passes_iff`). Streng mehr
Vorsprung als eine nichtnegative Schwelle k kann höchstens
eine Quelle haben (`exclusive`). Ist der Vorsprung größer als
k + 2ε, hält die Entscheidung jeder Störung der einzelnen
Quellenwerte um höchstens ε stand (`resistant`).

Was bedeutet es, wenn erst das Entfernen eines Textes eine
Antwort auslöst? Seien p der Wert dieses Textes und a ≥ b
die zwei besten verbleibenden Werte. Vor der Entfernung ist
der Vorsprung

```text
max(p,a) − max(b,min(p,a)).
```

Nach der Entfernung beträgt er a − b. Der Satz `release_iff`
zeigt, dass genau dann eine neue Antwort ausgelöst wird, wenn
a − b > k und gleichzeitig a − k ≤ p ≤ a + k. Die Endpunkte
sind eingeschlossen, denn Gleichstand mit der Schwelle führt
zur Ablehnung. Das Auswerteprogramm prüft diese Äquivalenz für
jede Dreiergruppe und die um eine Quelle erweiterte Vierergruppe.
Eine feste Schwelle auf dem höchsten Einzelwert bewahrt jede
Ablehnung beim Entfernen einer Quelle (`absolute_deletion`).

Der Konflikt verallgemeinert sich über diese spezielle Regel
hinaus. Angenommen, eine Entscheidung soll bei Gleichstand der
beiden höchsten Werte immer ausbleiben. Wenn außerdem eine
Ablehnung bei jedem Quellenentzug erhalten bleiben muss, kann
die Regel auf keiner geordneten Dreiergruppe eine Antwort geben
(`tie_obstruction`). Zu jeder solchen Gruppe könnte man eine
vierte Quelle mit demselben höchsten Wert hinzufügen. Der Beweis
setzt voraus, dass solche Eingaben möglich sind und die übrigen
Quellenwerte beim Entfernen unverändert bleiben. Die Häufigkeit
dieser Fälle in realen Daten ist eine eigene Messfrage.

## Ein kurzer Zustand zwischen zwei Entscheidungen

Ein einfaches Gegenmittel merkt sich, ob der erste Vergleich
die Antwort freigab. Die zweite Entscheidung erzeugt bei
Freigabe einen Strom von 1,5. Eine frühere Ablehnung hinterlässt
im Modell einen negativen Beitrag mit Betrag r. Bei Schwelle
eins verhindert er den Impuls genau für r > 0,5
(`inhibition_cutoff`). Jede exakte Realisierung in diesem
Bereich braucht mindestens zwei unterscheidbare Zustände
(`history_separation`). Eine einzige binäre Information
reicht dafür aus. Bei schwächerer Hemmung genügt die aktuelle
Anfrage allein.

Bei jeder zusätzlichen Störung e mit |e| ≤ ε soll ein identischer
Anfrageimpuls g nach Freigabe zur Antwort führen und nach
Ablehnung stumm bleiben. Dann muss

```text
1 + ε ≤ g < 1 + r − ε
```

gelten. Diese Bedingung ist auch hinreichend (`gain_interval`).
Ein solches g existiert genau für 2ε < r (`robust_history_iff`).
Die Prüfung im Neuron verwendet einen festen Eingang. Lean setzt die
Resthemmung am zweiten Zeitpunkt als gegeben voraus. Den Abfall in
der Simulation und die tatsächlichen Impulse prüft das Rust-Beispiel
`binding_gate`. Die Unterscheidung der beiden Vorgeschichten löst
nicht die Frage, ob der entfernte Text sachlich relevant war.
