# Token/ – mathematische Grundlage für NERVA Token

Lean-Bibliothek `Token` (registriert in `lakefile.lean`, gebaut mit `lake build Token`,
geprüft von `check.sh`). Sie ergänzt die bestehende Bibliothek `NERVA` um die
**diskrete** Sicht auf die Token-Verarbeitung und um den Lösungsraum des
Forschungsplans.

Grundsatz: **keine zweite Neuronenphysik, keine eigene Iteration.** Verwendet werden
`NERVA.decayTowards`, `NERVA.decayFactor`, `NERVA.Weight`, das gated Aggregat aus
`Token.Routing.Gating`, `execute` aus `Token.Execution.Termination` und
`Function.iterate` aus Mathlib. Neue Module bauen auf diesen Definitionen auf, statt
sie zu wiederholen.

| Datei | Inhalt |
| --- | --- |
| `Token.lean` | Wurzelmodul, importiert alle Teilmodule |
| `Foundations/MetaModel.lean` | `M = (G, S, F, R, P, L, D, H)`, allgemeine Neuronengleichung, Determinismus bei `σ = 0`, statisches Routing, Zustandslosigkeit, Rauschschranke, garantierte Terminierung |
| `Foundations/Goal.lean` | die Zieldefinition als Modellvertrag: Kontextfenster → nächstes Token, begrenzte interne Berechnung, keine autonome Aktivität, kein Lernen und keine Strukturänderung während der Inferenz |
| `Neurons/StateTransitions.lean` | `transition` = `decayTowards`; Fixpunkt, Kontraktion, Zeit-Splitting, `unroll_contract` über `k` Schritte, Stabilität |
| `Routing/Gating.lean` | weiche Gates in `[0,1]`, gated Aggregat, termweise Schranke, statisches Routing als Spezialfall |
| `Execution/Termination.lean` | hartes Schrittlimit in allen Modi (`execute_steps_le`), Fixed-Modus exakt am Limit |
| [Memory/ContinuousDynamics.lean](Memory/ContinuousDynamics.lean) | H75–H81, fortlaufende interne Schritte, reine Beobachtung, Pfadstabilität und zeitlich verteilte Reize |
| [Memory/LocalWrite.lean](Memory/LocalWrite.lean) | H82, lokale Schreibfreigabe nach einem Aktivitätswechsel und Grenzen für die Zahl der Freigaben |
| [Memory/WriteStability.lean](Memory/WriteStability.lean) | [Lokale Nichtausdehnung, Abweichungen zwischen Reizfolgen und ein expandierendes Gegenbeispiel](../docs/trace-stability.md) |
| [Memory/PredictedWrite.lean](Memory/PredictedWrite.lean) | H83, prognoseabhängige Schreibstärke vom letzten lokalen Spitzenwert |
| [Memory/SilentTrace.lean](Memory/SilentTrace.lean) | H84, multiplikative Spuren in Ruhe und Grenzen der Auslese aus Restaktivität |
| [Memory/ContextualGeneration.lean](Memory/ContextualGeneration.lean) | H85, erster Einfluss eines früheren Kontexts auf eine autoregressive Fortsetzung |
| [Memory/IntegratedOutput.lean](Memory/IntegratedOutput.lean) | H99, integrierte Ausgabeneuronen, reine Auslese und synchroner Rückkopplungspfad |
| [Memory/FixedInput.lean](Memory/FixedInput.lean) | H100, eindeutige Eingabemuster, Energie und Rekonstruktion aus ON/OFF-Paaren |
| [Memory/DirectPorts.lean](Memory/DirectPorts.lean) | H101, feste Ein- und Ausgabezellen, Taktfolge und obere Grenze für direkte Softmax-Werte |
| [Memory/RelayPaths.lean](Memory/RelayPaths.lean) | H102, Reexport der gemeinsamen Pfadsätze und statische Token-Referenz für bedingte Verteilungen |
| [Memory/AnswerDelay.lean](Memory/AnswerDelay.lean) | Gleiche Frühantworten, höchstens ein Treffer und Mindestverlust bei verschiedenen Zielen |
| `Complexity/Parameters.lean` | Neuronen-, Verbindungs- und Parameterzahl; Parameterzahl unabhängig von der Schrittzahl |
| `Complexity/Operations.lean` | Neuron-Updates und Signaloperationen pro Token; Zahlen aus Plan §13 und §7; quadratisches Wachstum bei dichter Vernetzung |
| `Scaling/LoopGain.lean` | Budget der eingehenden Gewichte, Linearität der gemeinsamen Gewichtsskala, Schranke des Aggregats |
| `Scaling/ModelSize.lean` | die Grundvariablen `M(N, L, d, K, C, V)`, `P_synapses = O(N·d)`, `C_backbone = O(N·d·K)`, Kostentabelle für `d = 64` und `K = 4` |
| [Scaling/DirectBudget.lean](Scaling/DirectBudget.lean) | Direkte Token-Ports. `minimum_le_iff` leitet die exakte Untergrenze aus den Kontaktbedingungen ab. `limit_spec` beweist die Budgetgrenze mit gemeinsamem oder individuellem Zellbias. `training_within` erhält beide Grenzen über beliebig viele Schritte mit Relaiswachstum und Pruning. |
| [Scaling/BridgeBudget.lean](Scaling/BridgeBudget.lean) | Bei festem Eingangsgrad erzwingen kleine Hemisphären einen Mindestanteil äußerer Kontakte. `feasible_iff` charakterisiert die möglichen Anzahlen je Zielzelle, `budget` summiert die Schranken über alle Gruppen. [Beispiele und Grenzen](../docs/bridge-budget.md) |
| [Scaling/VocabularyBudget.lean](Scaling/VocabularyBudget.lean) | `maximumVocabulary_spec` gibt die größte zulässige Zahl direkter Token-Paare an. `merge_limit` sichert den Platz für das Grundalphabet bei zusätzlichen BPE-Regeln. |
| [Scaling/NeuronBudget.lean](Scaling/NeuronBudget.lean) | Binäre Suche für das zyklische Token-Modell. `fitNeuronBudget_spec` beweist Maximalität oder Unlösbarkeit bei festen Parameter- und Kantenbudgets. |
| [Scaling/TrainingBudget.lean](Scaling/TrainingBudget.lean) | Speicher- und Pruning-Kosten sowie H96, Strukturänderungen im dreiphasigen Training |
| [Stability/RestLogits.lean](Stability/RestLogits.lean) | H107, Streuung der Ruhelogits, Gradient und Schutz der stärksten Reizantwort |
| `Stability/Contraction.lean` | Kontraktion der ganzen Schleife, geometrische Schranke über `k` Schritte, Konvergenz, Eindeutigkeit des Fixpunkts, `L_φ · ‖W‖ < 1` in der skalaren Fassung, Brücke zur bestehenden NERVA-Zelle |
| `Optimization/Pareto.lean` | Mehrziel-Bewertung (Plan §5): Dominanz, Pareto-Optimalität, Nichtleere der Pareto-Front |
| `Research/Variants.lean` | Variantenraum A–I (Plan §2) als Katalog mit `decide`-Beweisen für Länge, Vollständigkeit und Duplikatfreiheit |
| `Research/Series.lean` | Forschungsreihen R01–R15, Testaufgaben und mathematische Forschungsbereiche (Plan §4, §6) |
| [Research/GroupRetention.lean](Research/GroupRetention.lean) | Scharfe Grenzen für vollständig erhaltene Gruppen bei gegebener Zahl richtiger Einzelantworten. Bei 840 von 896 Treffern können zwischen 0 und 52 der 56 Gruppen vollständig sein. |

## H75–H81 · Fortlaufende Verarbeitung

Im Modell `NERVA.Token.ContinuousDynamics` bedeutet „fortlaufend“, dass der
vollständige Zustand $Z=(H,S,A,M)$ von einem diskreten Schritt zum nächsten
erhalten bleibt. Ein `tick` führt $Z' = F_θ(Z,X)$ aus. Ein `observe` gibt
$R_θ(Z)$ aus und lässt $Z$ unverändert. Die Parameter bleiben fest.
Alle für die Fortsetzung relevanten Größen, auch Zähler und Zufallszustand,
gehören zu $Z$. Schreibvorgänge, Pausen mit Eigendynamik und Rücksetzungen
müssen in der Übergangsfolge berücksichtigt werden.

- **H75 und H79.** `System.segmented` erhält bei beliebiger Aufteilung derselben
  Ereignisfolge den Endzustand und alle Ausgaben. `observe_at_cut` und
  `same_path` erlauben zusätzliche Abfragen ohne Änderung des Zustandspfads.
  Führt eine Grenzoperation zwei Zustände zusammen, lassen sich zwei verschiedene
  Zielwerte nach identischer Fortsetzung nicht mehr beide treffen (`merged_no_recall`).
- **H76 und H80.** Bei gemeinsamem Eingang und Lipschitz-Konstanten $q$ für
  die Übergänge und $L$ für das Auslesen begrenzt `path_bound` den
  Ausgabeabstand durch $L q^k d(Z_1,Z_2)$. Für $q<1$ schrumpft auch die
  erreichbare Trennung früherer Kontexte. Liegt der Abstand zur Schwelle
  an jedem Schritt über der Schranke, bleiben alle aktiven Zeitpunkte und
  damit die erste mögliche Abfrage gleich (`activeTicks_stable`).
- **H77 und H78.** Für die lineare Kontrolle $z'=rz+u$ mit $0≤r≤1$ zählt
  `Scalar.equal_budget` die gesamte Reizstärke. Gleichmäßiges Verteilen kann
  die Spitze senken und gleichzeitig den Endabstand zur ungestörten Bahn
  erhöhen. Für $r=1/2$ liefert ein früher Einheitsimpuls die Abstände
  $1,1/2$, zwei halbe Impulse liefern $1/2,3/4$ (`two_ticks`). Um nach
  $K≥1$ Schritten genau die Wirkung eines einzelnen **späten** Beitrags $u$
  zu erreichen, genügt pro Schritt $u/(1+r+⋯+r^{K-1})$ (`match_late_write`).
  Diese Rechnung setzt additive Beiträge ohne Begrenzung oder Rückkopplung
  der Spur auf die Schreibstärke voraus.
- **H81.** `cost_eq` zählt Schritte und Abfragen zu festen Einzelkosten.
  Laufzeit, Speicherbedarf und Abrufqualität sind separat zu messen.

Die Sätze geben Bedingungen für die Experimente an. Ob die Rust-Ausführung
sie erfüllt und welche Variante besser abschneidet, bleibt empirisch zu prüfen.

## H82 · Lokale Schreibfreigabe

Jede Quelle misst nach jedem internen Schritt $d=|h_t-h_{t-1}|$ und
aktualisiert ihren Spitzenwert auf $p'=\max(d,ρp)$ mit $0<ρ≤1$.
Bei $d>ε>0$ und $d=p'$ wird sie schreibbereit. Eine bereits bereite Quelle
gibt bei $d≤αp'$ mit $0<α<1$ genau einmal frei und verliert ihre Bereitschaft.
Der Spitzenwert bleibt erhalten. Kleinere Änderungen können deshalb trotz
Überschreitens von $ε$ zum erneuten Aktivieren zu schwach sein (`blocked`).

- Ein ausreichend großer neuer Spitzenwert mit anschließendem Stillstand
  löst im ersten ruhigen Schritt aus (`peak_then_pause`). Während konstanter
  Aktivität kommt keine weitere Freigabe hinzu (`quiet`). Ab dem unbereiten
  Start sind pro Quelle in $n$ Schritten höchstens $⌊n/2⌋$ Freigaben möglich
  (`no_adjacent`, `initial_bound`).
- Bei gleicher anfänglicher Bereitschaft und gleichem Spitzenwert führen
  identische Änderungsbeträge zur gleichen Folge von Freigaben (`same_timing`).
  Der Zeitpunkt allein kann insbesondere keinen Vorzeichenwechsel der gesamten
  Aktivitätsfolge erkennen.
- Bei Freigabe lesen die ausgehenden Kanten die **bisherige** Referenz und
  verwenden `synapticTraceStep` mit Erhaltung eins. Die aktuelle Aktivität
  dient als nächste Referenz. Die Spuren bleiben in $[-0{,}9,0{,}9]$.
  Ohne Freigabe bleiben Referenz und Spur unverändert (`commit`, `keep`,
  `write_bounds`). Bei geschlossenem Kantengatter oder einer Referenz von
  null bleibt die Spur auch bei Freigabe unverändert (`zero_drive`). Das
  betrifft insbesondere die erste Freigabe nach einem Start bei null.

Die Aussagen betreffen reelle Werte bei vorgegebenen Aktivitätsverläufen.
Bitgleichheit, Zahl tatsächlich geänderter Kanten und Abrufleistung erfordern
separate Prüfungen der Laufzeitumgebung.

## H83 · Prognose und lokale Schreibstärke

Für die vorab prognostizierte Bewegung $p$ und die tatsächliche, vorzeichenbehaftete
Änderung $d=h_t-h_{t-1}$ berechnet die Quelle mit $ε>0$ den Faktor

$$q(d,p)=\frac34+\frac{|d-p|-|d+p|}{4(|d|+|p|+ε)}.$$

Der Detektor aus H82 verwendet weiterhin $|d|$. Beim letzten Spitzenwert
oberhalb seiner Schwelle speichert er $q$. Erst bei der Freigabe skaliert
dieser Wert den Beitrag der ausgehenden Kanten (`capture`, `hold`, `released`).

In reeller Arithmetik gilt $1/2<q<1$. Bei gleicher Aktivitätsfolge ergibt
die Kontrollprognose $-p$ mit der ursprünglichen Prognose stets den mittleren
Faktor $3/4$ (`mirror_history`). Für denselben Grundbeitrag ungleich null
ist der Betrag vor der Begrenzung bei entgegengesetzten Vorzeichen von $d$
und $p$ strikt größer als bei gleichen Vorzeichen (`contribution_iff`).
Bei gleicher Ausgangsspur kann die Begrenzung diesen Unterschied aufheben,
aber die Reihenfolge der Änderungsbeträge bleibt erhalten (`clipped_le`).
Rückkopplung kann die späteren Aktivitätsfolgen verändern. Die Sätze setzen
die Prognosen voraus und treffen keine Aussage über die Abrufleistung.

## H84 · Was kann eine ruhende Spur bewirken?

Das Modell multipliziert jeden eingehenden Beitrag $w_{ij} h_j$ mit einem
spurabhängigen Faktor. In vollständiger Ruhe verschwindet jeder Beitrag.
Ohne Eingabe, Bias, Rauschen oder sonstigen Antrieb bleibt der Zustand bei
null, sofern die Aktivierung null auf null abbildet (`Network.rest`).
Auch langsame Zustände, die eine Zelle anregen könnten, müssen ruhen.

Ein gemeinsamer Reiz erzeugt aus Ruhe dieselbe erste Antwort für alle
Spuren (`Network.first_response`). Danach können die Antworten auseinanderlaufen.
Bei einer linearen Rückkopplung mit Gewicht $w$, Faktor $1+s$ und konstantem
Reiz $u$ beträgt die Differenz für zwei Spuren $s,t$ nach dem zweiten Schritt
exakt $wu(s-t)$ (`second_response`).

Für die **reizfreie** Pause nehmen wir an, dass die Aktivitätsdynamik für
jede der beiden festen Spuren mit $0≤q<1$ kontrahiert. Der feste Lesekopf
sieht nur die Aktivität. Für seine Logitdifferenz mit Lipschitz-Konstante
$L$ und die Anfangsaktivitäten $x,y$ schließt
$Lq^n(‖x‖_∞+‖y‖_∞)<2γ$ nach $n$ Schritten zwei entgegengesetzte Entscheidungen
mit Mindestmarge $γ>0$ aus (`no_margin`, `eventually_no_margin`).
Bei affiner Auslese genügt als $L$ die Summe der Beträge der Differenzgewichte
(`affine`). Die Spuren selbst bleiben erhalten. Ein späterer Abfragereiz
und Entscheidungen ohne Mindestmarge liegen außerhalb dieser Schranke.

## H85 · Kontextwirkung während der Generierung

Zwei Kontexte führen zu den vollständigen Zuständen $s,t$. Beide Läufe
erhalten dieselbe Eingabefolge und verwenden dieselbe deterministische
Auslese. Jedes erzeugte Token bestimmt über dieselbe Kodierung die
Eingaben der nächsten internen Schritte. Stimmen die Zustände nach der
gemeinsamen Eingabefolge überein, stimmen alle erzeugten Tokens überein
(`same_continuation`).

Beim **ersten unterschiedlichen Token** sind auch die bisherigen Rückführungen
identisch (`common_history`, `first_difference`). An diesem Punkt ist ein
Einfluss des früheren Kontexts auf die Ausgabe nachweisbar. Der Vergleich
allein zeigt weder den Speicherort noch die Richtigkeit der Fortsetzung.

Für eine feste Logitdifferenz mit Lipschitz-Konstante $L$ und einen gemeinsamen
Schrittfaktor $q≥0$ erfordern entgegengesetzte Entscheidungen mit Mindestmarge
$γ>0$ die Schranke $2γ≤Lq^k d(s,t)$ (`first_margin`). Dabei zählt $k$ alle
gemeinsamen internen Schritte einschließlich der Rückführungen. Die Schranke
setzt eine Abstandsgrenze für den vollständigen Zustand voraus. Nach der
ersten Abweichung können die rückgeführten Tokens selbst die Läufe trennen.

## H96 · Strukturänderungen im dreiphasigen Training

Im Modell `NERVA.Token.PhaseBudget` stehen anfangs höchstens $D$ Auswertungsfenster
für die Entwicklung und $C$ für die Konsolidierung zur Verfügung. Am Ende
jedes Fensters kann die aktuelle Phase vorzeitig enden. Ohne Neustart
kann der Phasenrang nur steigen oder gleich bleiben (`rank_monotone`).
Spätestens nach $D+C$ Fenstern beginnt die Feinabstimmung (`fine_tuning`).

Begrenzt die Anwendung die Zahl tatsächlicher Strukturänderungen pro Fenster
auf $a$ bzw. $b$ und friert in der Feinabstimmung die Topologie ein, gilt
an jeder Fenstergrenze mit $d,c$ verbleibenden Fenstern

$$
\text{bisherige Strukturänderungen} + d a + c b \le D a + C b.
$$

Nach Beginn der Feinabstimmung bleibt die Summe exakt konstant
(`prefix_bound`, `frozen_tail`). Bei voller Ausschöpfung ohne vorzeitigen
Wechsel ist die Schranke scharf (`full_budget`). Beispielsweise erlauben
zwei Entwicklungsfenster mit je sieben und drei Konsolidierungsfenster
mit je drei Änderungen zusammen 23. Endet die Entwicklung nach dem ersten
Fenster, bleiben insgesamt höchstens 16 Änderungen möglich.

Die Schranke setzt durchgesetzte Grenzen pro **Fenster** voraus. Eine
Schwelle für den Phasenwechsel oder ein Limit pro Optimiererschritt allein
garantiert diese Grenzen nicht. Der Beweis betrifft ein Zählmodell. Er
trifft keine Aussage über die Güte der Änderungen oder die Implementierung.

## H99 · Integrierte Ausgabeneuronen

Im Modell `IntegratedOutput.Network` enthält $h$ den übrigen Netzzustand
und $o$ die Aktivität der Ausgabeneuronen. Beide Populationen verwenden im
selben internen Schritt die alten Zustände

$$
h' = f(h,x,\beta o), \qquad
o' = \phi(g(h,x,o)-\lambda I o).
$$

Die Matrix $I$ beschreibt die Hemmung mit Stärke $\lambda$. Alle drei
Varianten lesen Merkmale $r(o)$ der vorhandenen Ausgabeneuronen.
A berechnet $Wr(o)+b$, B liest $r(o)$ direkt und C verwendet die feste
Dekodierung $Dr(o)$. Mit der Einheitsmatrix ergibt C genau B
(`identity_decoder`). C verdeckt genau die Merkmalsunterschiede im
Kern von $D$ (`same_decoding`). Bei identischem Netz, Anfangszustand
und vorgegebenen Eingaben ändert ein Wechsel der Auslese keinen
Zustand (`same_state`). Unterschiedlich rückgeführte Tokens oder
getrennt trainierte Netze fallen außerhalb dieser Aussage.

Ist $\beta o$ der einzige Rückweg, schirmt $\beta=0$ den Backbone bei
gleichen Eingaben vollständig gegen Unterschiede im anfänglichen $o$ ab
(`no_feedback`). Beim Abschalten dieses Pfads aus demselben Zustand
kann sich $h$ sofort ändern. Die Ausgabeneuronen stimmen nach einem
Schritt überein. Bei injektivem $\phi$ unterscheiden sie sich im zweiten
Schritt genau dann, wenn das veränderte $h$ dort den Antrieb $g$ ändert
(`feedback_delay`). Eine Sättigung kann den Unterschied auslöschen.
Die Sätze vergleichen reelle Modellgleichungen und treffen keine Aussage
über die Vorhersagequalität der Varianten.

## H100 · Feste Token-Reize

Im Modell `FixedInput` gelangt die Tokenidentität ausschließlich über
das Rezeptormuster ins Netz. Liefern zwei Tokens dasselbe Muster, sind
bei gleichem vollständigem Start, gleicher Dynamik und gleichem Reizplan
alle Zustände und Beobachtungen identisch (`indistinguishable`). Zwischen
Trainingsständen sichert eine feste Tabelle nur die Gleichheit der Reize.
Schon $z'=z+g x$ liefert bei $z=0$, $x=1$ für verschiedene Gewichte $g$
verschiedene Zustände (`changed_transition`).

* **C** platziert pro Token einen Einheitsvektor. Bei $W\ge V$ weist
  $i\mapsto\lfloor i W/V\rfloor$ den $V$ Tokens verschiedene der $W$
  Kanäle zu (`spaced_injective`).
* **D und E** verwenden $m$ aktive Kanäle mit Werten $\pm a$. Die
  quadratische Norm beträgt $m a^2$ (`signed_energy`). Bei fest gewählten
  aktiven Kanälen und $a>0$ gibt es mit $k$ positiven Werten genau
  $\binom{m}{k}$ unterscheidbare Muster (`signed_capacity`). Für D mit
  251 Kanälen gilt $(m,k)=(250,125)$, für E $(16,8)$. Die Zählung gilt
  pro Kanalmenge. Sie garantiert keine eindeutige konkrete Zuweisung.
* **F** trennt die Differenz $d$ eines Grauwerts zur festen Referenz
  $1/2$ in zwei nichtnegative Raten. Es gilt $d=\mathrm{ON}-\mathrm{OFF}$
  und $d^2=\mathrm{ON}^2+\mathrm{OFF}^2$ (`onOff_law`). Bei Grauwerten
  aus $\{0,1\}$ haben $n$ Paare die gemeinsame Norm $\sqrt{n/4}$.
  Damit lassen sich die Grauwerte auch nach der Normierung auf Länge
  eins rekonstruieren (`binary_recovery`). Eine zeitlich veränderliche
  Referenz oder die Eindeutigkeit der Grauwertzuweisung ist hier offen.

Die Rechnungen gelten über den reellen Zahlen vor der gemeinsamen
Eingangsskalierung. Sie liefern keine Vorhersage zur Sprachqualität.

## H101 · Direkte Token-Ports

Für jedes der $V$ Tokens reserviert `DirectPorts` eine eigene Eingabe-
und eine eigene Ausgabezelle. Das erfordert mindestens $2V$ vorhandene
Zellen (`port_budget`). Diese Rechnung verwendet die
[gemeinsame Portschranke](../src/NERVA/Development/Ports.lean).
Bei 32.768 Tokens sind das mindestens 65.536.
Die Entwicklung kann weitere Relais unter festen IDs aktivieren und
Kanten hinzufügen oder entfernen. Die Stabilisierung erlaubt nur das
Entfernen von Kanten. Die Portbelegung bleibt erhalten. Nach Ablauf
der beiden H96-Fensterbudgets ist die Topologie eingefroren
(`stable_ports`). Der Beweis setzt einen gemeinsamen ID-Raum voraus.
Er überprüft weder die Wahl der Änderungen noch ihre Implementierung.

Ein Token liefert vier interne Schritte lang einen Impuls der Höhe
0,9 an seiner Eingabezelle. Keine Ausgabezelle erhält diesen Impuls
direkt (`input_only`). Nach Schritt vier liest das Netz die Aktivität
der Ausgabezellen aus. Der vollständige Zustand geht in den weiteren
Verlauf ein (`token_continuation`). Auch Schritte mit Eingabe null
führen die Dynamik fort (`ticks`).

Die direkte Auslese berechnet $p=\operatorname{softmax}(o/T)$ über alle
Ausgabezellen. Eine globale Temperatur $T>0$ erhält die Rangfolge samt
Gleichständen (`ranking`). Bei $|o_i|\le1$ für alle $i$ gilt

$$
p_i \le \frac{1}{1+(V-1)\exp(-2/T)}.
$$

Der Abstand zu jeder anderen Zelle ist vor der Skalierung höchstens
zwei (`confidence`). Für 32.768 Ausgaben mit $o_i=\tanh(z_i)$ und
$T=1/8$ beweist Lean $p_i<0{,}996327$ (`tanh_ceiling`). Diese Grenze
betrifft reelle Softmax-Werte. Sie begrenzt weder die Trefferquote der
jeweils größten Ausgabe noch die Genauigkeit der Gleitkommaberechnung.

## H102 · Was ein zusätzliches Relais verbinden kann

Die [allgemeinen Pfadsätze](../src/NERVA/Development/RelayPaths.lean)
liegen in `NERVA.Development.RelayPaths`. Der Import
`Token.Memory.RelayPaths` stellt sie auch unter den bisherigen Namen in
`NERVA.Token.RelayPaths` bereit. Die Matrixreferenz bleibt im Token-Modul.

`GradientGrowth` ergänzt an einer vorhandenen Kante $u\to v$ einen
neuen Knoten $r$ mit $u\to r\to v$. Die direkte Kante bleibt beim
Wachstum erhalten. Im Modell `RelayPaths` erreicht ein alter Startknoten
ein altes Ziel nach dem Wachstum über höchstens $k$ Kanten genau dann,
wenn das schon vorher möglich war (`parallel_iff`). Im Beweis wird
$r$ auf $u$ abgebildet. Der erste neue Schritt entfällt, der zweite
entspricht der alten Kante.

Auch über viele Wachstums- und Pruning-Schritte können die kürzesten
Wege zwischen bestehenden Ports gleich lang bleiben, länger werden
oder ganz wegfallen (`no_shorter_paths`, `no_new_reachability`). Die Aussage
betrifft gerichtete, aktivierte Kanten für die Amplitudenübertragung.
Neue Wege mit anderer Länge können entstehen. Kantenzahl und interne
Taktzahl sind verschiedene Größen. Die Beweise erfassen weder
Aktivierungsstärken noch Änderungen der Gewichte oder der Laufzeiten.

Die **gezielte Verdrahtung** der Matrixaufgabe darf zusätzliche
Verbindungen zu allen Ausgängen herstellen. Als statische Referenz
aktiviert jeder Eingang $i$ nur sein eigenes Relais mit Wert eins.
Für jede Zielmatrix $P$ mit Spaltensummen eins und Einträgen zwischen
0,04 und 0,40 gilt dann bei linearer Übertragung

$$
W_{ji}=\tfrac18\log(50P_{ji}),\qquad
0<W_{ji}<\tfrac38,\qquad
\operatorname{softmax}(W e_i/(1/8))=P e_i.
$$

`routed_reference` belegt die exakte Darstellbarkeit unter diesen
Annahmen. Ob der dynamische Kern passende Aktivitäten innerhalb von
vier Schritten lernt und nach einem Präfix erhält, bleibt experimentell
zu prüfen.

## H107 · Streuung der Ruhelogits

Für $V>0$ Ausgaben seien $z_i$ die Logits bei ausbleibendem Reiz und
$\bar z$ ihr Mittelwert. Das Modell `RestLogits` untersucht pro Messzeitpunkt
den Zusatzverlust

$$
P(z)=\frac{1}{2V}\sum_i(z_i-\bar z)^2,
\qquad \frac{\partial P}{\partial z_i}=\frac{z_i-\bar z}{V}.
$$

Der Verlust ist nichtnegativ und bleibt unter einem gemeinsamen Versatz
aller Logits gleich. Sein Minimum null wird genau bei gleichen Logits
erreicht. Ihr gemeinsamer Wert darf von null abweichen. Bei der Ableitung
hebt sich der Beitrag der Mittelwertänderung auf, da die zentrierten
Logits in Summe null ergeben (`directional`, `coordinate`). Für
$z_i=o_i/T$ folgt bei festem $T>0$ per Kettenregel ein weiterer Faktor
$1/T$ in der Ableitung nach der Zellaktivität $o_i$.

Für jedes Paar gilt $(z_i-z_j)^2\le4VP(z)$ (`gap_sq`). Als Reizantwort
verwenden wir die Differenz zwischen den Logits mit und ohne Reiz zum
gleichen Zeitpunkt. Führt eine Antwort mit einem Abstand von mindestens
$\delta>0$ vor allen übrigen und gilt $4VP(z)<\delta^2$, bleibt diese
Ausgabe auch nach Addition der Ruhelogits strikt vorn
(`winner_preserved`). Die Bedingung ist hinreichend. Sie setzt einen
Vorsprung voraus und sagt weder die richtige Klasse noch die Wirkung
eines Trainingsschritts voraus.

## Zieldefinition des fertigen Modells

Das Modell ist ein vollwertiges, theoretisch skalierbares LLM mit alternativer
neuronaler Architektur — kein zweites NERVA Sensory mit Sprachausgabe. Festgelegt
ist, **was** das Modell ist; offen sind die neuronale Architektur und die
Trainingsmethode.

| Eigenschaft | Festlegung | Abgedeckt durch |
| --- | --- | --- |
| Langzeitwissen | in den trainierten Parametern | Parameter und Topologie stecken im `backbone` |
| Kurzzeitgedächtnis | Token-Kontext | `encode` liest das Kontextfenster, `stateAfter` startet bei `initial` |
| Kontextlänge | konfigurierbar | `C` in `ModelSize` |
| Neuronenanzahl | nach dem Pretraining fest | Phasen-Scheduler im Framework (`PhaseSettings::inference`) |
| Netzwerkstruktur | nach der Konsolidierung fest | ebenda |
| Gewichte | während der Inferenz fest | `stateAfter_withLearning`, `next_withLearning`, `generate_withLearning` |
| Autonome Aktivität | keine | `generate_zero` |
| Kontinuierliches Lernen | nein | `generate_withLearning`, `generate_withDevelopment` |
| Generierung | autoregressiv | `generate_append`, `generate_length` |
| Neuronenwiederverwendung | ja | `parameterCount_ne_steps` in `Complexity/Parameters.lean` |
| Interne Berechnung | garantiert begrenzt | `steps_le`, `steps_le_size` |
| Skalierbarkeit | grundlegende Anforderung | `Scaling/ModelSize.lean` |

### Gedächtnis ist keine eigene neuronale Region

```
Kontextfenster → Kontextverarbeitung → festes NERVA-Netzwerk →
Token-Wahrscheinlichkeiten → nächstes Token
```

Kein Hippocampus, keine Gehirnregionen, kein autonomes Langzeitgedächtnis. Die
Kontextverarbeitung ist im Modellvertrag bewusst eine beliebige Funktion des
Fensters (`encode`): ob Attention oder eine mathematisch geeignete Alternative,
ist noch offen. Zustände dürfen innerhalb eines Tokens und innerhalb einer Sequenz
fortbestehen, aber nicht über das Kontextfenster hinaus.

### Die Grundvariablen

`M(N, L, d, K, C, V)` — Neuronen, Schichten, Verbindungen pro Neuron, interne
Schritte, Kontextlänge, Vokabular. `Θ = f(N, L, d, K, C, V)` soll die übrigen
Einstellungen ableiten. Heute ableitbar sind die Kosten des Backbones:

| Neuronen | Synapsengewichte | Kantenoperationen/Token |
| --- | --- | --- |
| 1.000 | 64.000 | 256.000 |
| 100.000 | 6,4 Mio. | 25,6 Mio. |
| 1 Mio. | 64 Mio. | 256 Mio. |
| 10 Mio. | 640 Mio. | 2,56 Mrd. |
| 100 Mio. | 6,4 Mrd. | 25,6 Mrd. |

`d = 64`, `K = 4`. Es gilt `P_synapses = O(N·d)` und `C_backbone = O(N·d·K)`: bei
konstantem `d` und `K` wachsen die Backbone-Kosten linear mit `N`
(`synapses_withNeurons`, `backboneOps_withNeurons`, `backboneOps_eq`, `ladder_*`).
Kontextverarbeitung, Embeddings und Ausgabeschicht kommen getrennt hinzu
(`backboneOps_withContext`, `backboneOps_withVocab`). Lineare Rechenkomplexität ist
kein Nachweis für linear wachsende Modellqualität.

Nicht ableitbar sind bisher: Gewichtsgrenzen, Aktivierungsschwellen, Lernraten,
Routingfaktoren und die Skalierung der Kontextverarbeitung.

### Forschungsprioritäten

| Forschungsgegenstand | Priorität |
| --- | --- |
| Neuronale Ausdrucksstärke | sehr hoch |
| Parameterwiederverwendung | sehr hoch |
| Skalierungsgesetze | sehr hoch |
| Trainingsstabilität | sehr hoch |
| Kontextverarbeitung | sehr hoch |
| GPU-Durchsatz | sehr hoch |
| Neurogenese beim Pretraining | hoch |
| Stochastische Verarbeitung | experimentell |
| Biologische Neuronenphysik | gering |
| Autonomes Denken | ausgeschlossen |
| Eigenständiges Langzeitgedächtnis | ausgeschlossen |

### Zentrale Forschungshypothese

Kann ein festes generatives Sprachmodell durch die mehrfache Verwendung einzelner
Neuronen, optimierte Synapsenstrukturen und dynamisches Pretraining bei gleicher
Modellqualität weniger Parameter und Rechenressourcen benötigen als ein klassischer
Transformer?

Das LLM-Prinzip ist festgelegt; die neuronale Architektur und die Trainingsmethode
sind der offene Forschungsgegenstand. Die konkrete Kontextarchitektur und die
optimale Verbindungsdichte sind noch zu bestimmen.

## Das gemeinsame Modell

Der Forschungsplan legt sich nicht auf eine Architektur fest, sondern beschreibt einen
Lösungsraum über ein gemeinsames Modell `M = (G, S, F, R, P, L, D, H)` mit der
allgemeinen Neuronengleichung

```
aᵢ⁽ᵏ⁾   = Σⱼ gⱼᵢ⁽ᵏ⁾ · wⱼᵢ · yⱼ⁽ᵏ⁾
sᵢ⁽ᵏ⁺¹⁾ = Fᵢ(sᵢ⁽ᵏ⁾, aᵢ⁽ᵏ⁾, x) + σᵢ · εᵢ⁽ᵏ⁾
yᵢ⁽ᵏ⁺¹⁾ = φᵢ(sᵢ⁽ᵏ⁺¹⁾)
```

`Foundations/MetaModel.lean` formalisiert genau das. Jede Variante des Plans ersetzt
eine Komponente, nicht das Modell: `σ = 0` macht die Verarbeitung deterministisch,
konstante Gates machen das Routing statisch, ein zustandsloser Übergang entfernt das
interne Gedächtnis. Die Aggregation ist das bestehende gated Aggregat, die
Terminierung ist `execute`, die Budgetschranke kommt aus `Scaling/LoopGain.lean` —
es gibt dafür keine zweite Definition.

Lernen (`L`) und strukturelle Entwicklung (`D`) wirken **zwischen** zwei Läufen, nicht
innerhalb eines Schritts (`step_withLearning`, `step_withDevelopment`).

## Zuordnung der Forschungsbereiche (Plan §9)

| Bereich | Stand in `Token` |
| --- | --- |
| Foundations | `Foundations/MetaModel.lean`, `Foundations/Goal.lean` |
| Neurons | `Neurons/StateTransitions.lean` |
| Topology | keine Datei: Schichtverbindungen sind Konstruktion (`NERVA/src/framework/layered`); der Graph steckt im Metamodell in `sources` |
| Recurrence | `Stability/Contraction.lean` zusammen mit `Neurons/StateTransitions.lean` |
| Routing | `Routing/Gating.lean` |
| Attention | offen — im Modellvertrag ist die Kontextverarbeitung `encode` |
| Memory | Kurzzeitgedächtnis ist der Token-Kontext (`Foundations/Goal.lean`); ein eigenständiges Langzeitgedächtnis ist ausgeschlossen |
| Stochastic | Grundlagen in `Foundations/MetaModel.lean` (`σ`, `ε`, Determinismus, Rauschschranke) |
| Learning | offen — exakte Gradienten der Zellendynamik fehlen |
| Neurogenesis | offen |
| Plasticity | offen |
| Consolidation | `Scaling/TrainingBudget.lean` begrenzt Strukturänderungen je Phase unter expliziten Annahmen |
| Stability | `Stability/Contraction.lean`, `Scaling/LoopGain.lean` |
| Expressivity | offen |
| Complexity | `Complexity/Parameters.lean`, `Complexity/Operations.lean` |
| Scaling | `Scaling/ModelSize.lean` (Grundvariablen, lineare Backbone-Kosten), `Scaling/LoopGain.lean`; Schwellen, Lernraten, Routingfaktoren und Kontextkosten offen |
| Termination | `Execution/Termination.lean` |
| Optimization | `Optimization/Pareto.lean` — das Auswahlkriterium, nicht das Training |

## Zählungen des Plans

Die Zusammenfassung des Plans nennt 110 Varianten; die Tabellen in §2 listen
13 + 12 + 13 + 12 + 12 + 13 + 13 + 10 + 13 = **111**. Formalisiert ist der
Tabellenbestand (`variants_length`), nicht die Zahl aus der Zusammenfassung.

| Katalog | Anzahl | Beweis |
| --- | --- | --- |
| Varianten (A–I) | 111 | `variants_length`, `variants_complete`, `variants_nodup` |
| Forschungsreihen (R01–R15) | 15 | `researchSeries_length` |
| Mathematische Forschungsbereiche | 12 | `researchQuestions_length` |
| Testaufgaben | 12 | `testTasks_length` |
| Gemeinsames Framework | 1 | `MetaModel` |

## Forschungsablauf (Plan §10)

1. mathematische Definition einer Variante
2. Formalisierung und Prüfung in Lean
3. Implementierung im gemeinsamen Framework
4. kleine kontrollierte Experimente
5. statistische Auswertung über mehrere Seeds
6. Vergleich mit Referenzarchitekturen
7. Skalierung erfolgreicher Varianten
8. Untersuchung von Wechselwirkungen
9. optimierte Gesamtarchitektur

Der Plan verlangt ausdrücklich, auch **negative Ergebnisse** zu dokumentieren: Eine
Variante ohne messbaren Vorteil ist ein Ergebnis. `Research/Series.lean` enthält
deshalb keine Bewertung und keine Rangfolge.

## Aufteilung zwischen Lean und Rust (Plan §8)

| Lean (`NERVA_Math`) | Rust (`NERVA`, `Nerva_Tokens`) |
| --- | --- |
| Definitionen, Zustandsübergänge, Stabilitätsbedingungen, Terminierungsbeweise, Komplexitätsschranken, Skalierungsbedingungen | numerische Experimente, Trainingsdurchläufe, Architekturvergleiche, Neurogenese und Pruning, Geschwindigkeitsmessung, empirische Skalierungsgesetze |

Lean soll mathematisch ungünstige Varianten ausschließen; Rust zeigt, welche der
verbleibenden Varianten praktisch am besten funktionieren. Lean allein kann nicht
beweisen, welche Variante die beste Sprachqualität erreicht.

## Bewusst nicht angelegt

Bereiche, die hier **keine** Datei haben, sind entweder bereits in `src/NERVA`
abgedeckt oder noch offen:

- `Foundations/Graph`, `Foundations/SignalTypes`, `Foundations/StateSpace` — Graph,
  `Polarity` und Zustandsgrößen liegen in `src/NERVA/Core/Basic.lean` und
  `src/NERVA/Dynamics/`; der Graph des Metamodells ist `sources`.
- `Topology/*` — Schichtverbindungen sind Konstruktion, keine neue Mathematik.
- `Attention/*`, `Memory/*`, `Learning/*`, `Neurogenesis/*`, `Plasticity/*`,
  `Consolidation/*`, `Expressivity/*` — offene Forschungsfragen. Der
  Variantenkatalog in `Research/Variants.lean` bleibt trotzdem vollständig: er
  beschreibt den Lösungsraum des Plans, nicht die mit der Zieldefinition
  verträglichen Varianten.
- `Routing/Sparsity`, `Complexity/Memory`, `Complexity/Reuse` — offen bzw. durch
  `Complexity/Parameters` und `Complexity/Operations` abgedeckt.
- `Scaling/*` — Budget, gemeinsame Gewichtsskala und quadratisches Wachstum sind
  bewiesen. Offen bleiben die Skalierung von Schwellen, Lernraten und
  Routingfaktoren.

Sobald eines dieser Themen wirklich formalisiert wird, bekommt es eine Datei hier;
leere Platzhalterordner werden nicht gepflegt.
