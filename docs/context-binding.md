# Welche Hinweise erfordert eine korrekte Zuordnung?

[Lean-Datei](../src/NERVA/Dynamics/ContextBinding.lean) im gemeinsamen
Modell für Token und Sensory. Zwei unterscheidbare Inhalte erscheinen
in derselben Reihenfolge. Eine von zwei Kennzeichnungen wird jedem
Inhalt im aktuellen Durchgang unabhängig zugewiesen. Erst danach
wird einer der Inhalte abgefragt. Bewertet wird die gesamte Antwort,
einschließlich möglicher weiterer Zeichen.

* `hidden` beschreibt zwei ansonsten ununterscheidbare Fälle mit
  unterschiedlichen Zielwerten. Eine identische Ausgabe kann höchstens
  einen davon treffen. So behandeln wir die Abfrage eines unbekannten
  Namens ohne weitere Information.
* `ignores_first` und `ignores_second` begrenzen die Leistung auf
  sechs von acht, wenn eine Antwort vom zugehörigen Kennzeichen
  unabhängig bleibt. `ignores_query` zeigt dieselbe Grenze für
  eine Ausgabe, die die Frage ignoriert. `last_label_attains`
  zeigt die Erreichbarkeit durch die letzte Kennzeichnung allein.
* `distinct_histories` gilt auch für mehr als zwei mögliche Klassen.
  Wenn aus demselben Zustand vor der Abfrage beide späteren Fragen
  in jeder Belegung richtig beantwortet werden, müssen verschiedene
  Belegungen verschiedene Zustände erzeugt haben. Ein Gegenbeispiel
  mit vollständig erhaltener Belegung und falscher Nutzung zeigt,
  warum die Umkehrung scheitert.

Die Sätze gelten für deterministische Ausgaben und die vollständige,
gleich gewichtete Tabelle. Die Ausgabefunktion darf beliebig viele
weitere neuronale Schritte umfassen. Schon sieben von acht Treffern
schließen diese drei speziellen Unabhängigkeiten aus. Damit ist noch
keine Übertragung auf neue Namen nachgewiesen. Im
[gemeinsamen Versuchsaufbau](https://github.com/SirGator/Nerva-Token/blob/main/docs/benchmarks/dialog-words-protocol.md)
werden neue Namen separat geprüft.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Dynamics/ContextBinding.lean
lake build NERVA Token
~~~

## Welche Änderung der Ausgabe verlangt der Konfliktfall?

[BindingInteraction.lean](../src/NERVA/Dynamics/BindingInteraction.lean)
verbindet die [gemessene Zuordnung](https://github.com/SirGator/Nerva-Token/blob/main/docs/benchmarks/dialog-words-binding.md)
mit der Trennbarkeit von vier Aktivitätsmustern. Für dieselben Namen
A und B seien \(a,b,c,d\) die Differenzen der Logits von Ausgang 1
und Ausgang 2 vor der ersten Antwort.

| Historie | Frage nach A | Frage nach B |
|---|---:|---:|
| `A1B2` | \(a\) | \(b\) |
| `A2B1` | \(c\) | \(d\) |

Die gemischte Differenz ist \(D = (a-b)-(c-d)\). Der kleinste
Abstand in der richtigen Richtung ist \(m=\min(a,-b,-c,d)\).

* `additive_iff` zeigt, dass sich diese vier Logitdifferenzen
  genau dann als Summe aus einem Beitrag der Historie und einem
  Beitrag der Frage darstellen lassen, wenn \(D=0\) ist.
* `margin` zeigt \(D\geq 4m\). Bei vier strikt korrekten
  Entscheidungen ist der Abstand positiv. `separated` verbindet
  diesen Fall mit `CellSelectivity.separates`.
* `reversal` schließt die additive Darstellung auch dann aus,
  wenn bei Gleichstand der zweite Ausgang gewinnt.
* `perturbation` begrenzt die Änderung von \(D\) durch
  \(4\varepsilon\), wenn sich jeder Eintrag um höchstens
  \(\varepsilon\) ändert. Das gilt bei festen Testfällen und
  gleicher Skalierung der Logits.
* `insufficient` konstruiert beliebig große positive Werte von
  \(D\) bei durchgehend gleicher Entscheidung. Deshalb messen wir
  auch die kleinste vorzeichenrichtige Differenz und die
  tatsächliche Auswahl unter allen Ausgangszellen.

Die Aussagen gelten für reelle Antworten an diesen vier Punkten.
Sie identifizieren keine einzelne Zelle und keinen bestimmten
Speichermechanismus. Die anderen vier Belegungen mit gleichen
Werten und die Folgetoken werden separat geprüft.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Dynamics/BindingInteraction.lean
lake build NERVA Token
~~~

## Welche Schlüsse erlauben zwei verschiedene Lernwelten?

[CounterfactualTransfer.lean](../src/NERVA/Dynamics/CounterfactualTransfer.lean)
behandelt eine identische Frage nach zwei verschiedenen Lernerfahrungen.
Die richtige Antwort ist in den beiden Welten verschieden. Für jede
Frage zählen wir beide einzelnen Treffer, das gemeinsame Gelingen und
ob die Ausgabe gleich bleibt. Die Ausgabe kann auch außerhalb der beiden
erwarteten Zeichenfolgen liegen.

Für \(n\) solche Fragen seien \(h\) die Einzeltreffer unter \(2n\)
Antworten, \(p\) die beidseitig richtigen Paare und \(u\) die Zahl
unveränderter Antworten. Das Theorem `counts` beweist

\[
2p \leq h \leq n+p,\qquad p+u\leq n .
\]

Einzeltreffer erzwingen damit mindestens \(\max(0,h-n)\) richtige Paare.
Bei unveränderter Ausgabe sind höchstens \(n\) Einzeltreffer und keine
beidseitig richtigen Paare möglich. Die Aussagen gelten für Listen mit
Wiederholungen, auch bei abhängigen Fragen und ungültigen Ausgaben.
Sie dürfen nur auf den Teil mit verschiedenen Zielantworten angewandt
werden. Bei identischer Lernerfahrung, entsprechend fixiertem Zufall
und gleichem weiteren Reiz folgt die Grenze schon aus `unidentifiable`.

Zwei weitere Aussagen beziehen sich auf die Funktion des Zustands.

* `equality_separates` zeigt für die [Gleichheitsaufgabe](https://github.com/SirGator/Nerva-Token/blob/main/docs/benchmarks/dialog-words-equality.md),
  dass zwei verschiedene vollständig gelöste Namen vor der Frage
  verschiedene Zustände haben müssen. Dieselbe Fortsetzung prüft
  einen der Namen. Ihre Antwort muss einmal gleich und einmal
  verschieden lauten.
* `binding_separates` zeigt bei derselben Vorgeschichte und
  entgegengesetzten Eigenschaften für `AB` und `BA`, dass die beiden
  Fragen zu verschiedenen Zuständen vor der gemeinsamen Ausgabe
  führen müssen. Eine erfolgreiche separate Gleichheitsübung kommt
  in den Voraussetzungen nicht vor.

Hier bezeichnet Zustand jeweils die Gesamtheit der Informationen, die
den weiteren deterministischen Verlauf bestimmt. Aus dem Beweis
folgt keine Zuordnung zu einer einzelnen Nervenzelle oder Synapse.
Die Python-Auswertung prüft die Schranken an gemessenen Antworten.
Diese Prüfung ersetzt keine Verifikation der Gleitkommaimplementierung.

## Zwei bedeutungsgleiche Ersetzungen

Die [Kombinationsaufgabe](https://github.com/SirGator/Nerva-Token/blob/main/docs/benchmarks/dialog-words-category-pairs.md)
liefert eine andere Anordnung von vier Antworten. In einer festen
Lernwelt verändern wir erst den Hinweis am ersten Namen (L), dann
getrennt den am zweiten (R), dann beide (T). In jeder Variante und
der Ausgangsfrage (K) ist dasselbe Antwortzeichen richtig. Dazu muss
die Ersetzung in der jeweiligen Welt bedeutungsgleich sein.

Wir betrachten den Vorsprung des richtigen Ausgabeneurons vor einem
festen Konkurrenten. Sind die gemessenen Abstände \(k,l,r,t\), dann
gilt für die additive Schätzung und den gemischten Anteil

\[
 \hat t=l+r-k,\qquad
 t-\hat t=(k-l)-(r-t).
\]

[CategoryTransfer.lean](../src/NERVA/Dynamics/CategoryTransfer.lean)
beweist die folgenden Aussagen.

* `robust_iff`. Bei einer unabhängig gegebenen Grenze \(\varepsilon\)
  für den Betrag des gemischten Anteils liegt das richtige Neuron für
  alle verträglichen vierten Werte genau dann strikt vorn, wenn
  \(\hat t>\varepsilon\).
* `three_wins_can_fail`. Drei richtige Entscheidungen mit jeweils
  mindestens \(m>0\) Vorsprung reichen selbst bei perfekter Additivität
  nicht aus. Die vier Werte \(3m,m,m,-m\) zeigen das.
* `preserves_winner` gibt eine hinreichende Bedingung für beliebig
  viele Konkurrenten. Jeder Ausgangsvorsprung muss die Summe der
  beiden maximalen Einzeländerungen und des Interaktionsbetrags
  übertreffen.
* `with_measurement_error`. Wenn jede der ersten drei Messungen um
  höchstens \(\delta\) abweicht, kommen in der Schranke für den
  vierten Wert höchstens \(3\delta\) hinzu.

Der gemessene gemischte Anteil enthält bereits die vierte Antwort.
Er dient der nachträglichen Fehleranalyse. Eine Vorhersagegarantie
benötigt eine unabhängig begründete Schranke. Ob das richtige Neuron
bei Gleichstand ausgewählt wird, hängt von der Implementierung ab.
Die Aussagen betreffen jeweils eine Entscheidung. Sie prüfen keine
späteren Zeichen eines frei erzeugten Worts.

## Nutzt ein System beim Antworten auch den Namen?

Eine einzelne Aussage ordnet einem Namen eine Eigenschaft zu. Danach
fragen wir für dieselbe Vorgeschichte alle Namen einzeln ab. Für jeden
passenden Namen mit korrekter Antwort geben wir einen Punkt, geteilt
durch die Zahl der Fragen, auf die das Netz **keine** ausdrückliche
Meldung für fehlenden Kontext ausgibt. Auch fehlerhafte Ausgaben
vergrößern den Nenner. Eine falsche Antwort auf den passenden Namen
ergibt null Punkte. Die Bewertung ist eine externe Messung an
eingefrorenen Netzen. Sie führt keine Auswahl im Netz aus.

[SelectiveContext.lean](../src/NERVA/Dynamics/SelectiveContext.lean)
beweist eine Schranke für diese Bewertung. Die getesteten Paare
aus Name und Zielantwort dürfen je einmal vorkommen. Für die Menge
\(G\) korrekt beantworteter Paare, den Zustand \(z_i\) unmittelbar
nach der Aussage und die Menge \(B(z_i)\) der Fragen ohne ausdrückliche
Zurückweisung gilt

\[
 \sum_{i\in G}\frac{1}{|B(z_i)|} \leq |\{z_i:i\in G\}|.
\]

Der Nenner enthält mindestens die eigene Frage. Wenn mehrere Treffer
denselben Zustand besitzen, muss jeder davon einen anderen Namen
betreffen. Sonst hätte dieselbe Fortsetzung bei gleichem Zustand
zwei verschiedene korrekte Antworten. Damit kann jeder Zustand
höchstens eine Einheit zur Summe beitragen. Das Argument gilt auch
für Zustände, die wir nur durch ihr vollständiges Antwortprofil
unterscheiden. Die Fortsetzung muss bei gleichem Zustand und gleicher
Frage deterministisch sein.

* `fibre_le` formalisiert die Injektion in die Menge der beantworteten
  Fragen. `credit_le_states` summiert über alle beobachteten Zustände.
* `ignores_name` beschränkt die Summe auf die Zahl der vorkommenden
  Zielantworten, wenn nur die Eigenschaft in den Zustand eingeht.
* `full_credit` erreicht genau die Anzahl der Treffer, wenn auf alle
  jeweils anderen Namen eine Zurückweisung folgt.

Bei zwölf neuen Namen und zwei möglichen Eigenschaften kann ein System
stets die genannte Eigenschaft ausgeben. Das bringt 24 richtige
Antworten zu passenden Namen, aber nur zwei Punkte. Die Höchstzahl
beträgt 24. Eine hohe Punktzahl belegt selektives Verhalten auf diesen
Eingaben. Sie benennt weder den neuronalen Mechanismus noch eine
allgemeine Gedächtniskapazität. Fehlende Aussagen und neue Frageformen
werden separat geprüft.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Dynamics/SelectiveContext.lean
lake build NERVA Token
~~~

## Welche Merkmale erzwingen die Beispiele?

[MinimalPairs.lean](../src/NERVA/Dynamics/MinimalPairs.lean) betrachtet
jedes geordnete Paar aus einem genannten Namen und einer abzulehnenden
Alternative. Ein Merkmal kann etwa die Silbe an einer bestimmten
Position sein.

**`required_iff`.** Angenommen, die vollständigen Merkmalsvektoren
unterscheiden alle geforderten Paare. Genau dann muss jede trennende
Auswahl der Merkmale die Stelle \(j\) enthalten, wenn mindestens ein
getestetes Paar ausschließlich dort verschieden ist. Ohne solches Paar
kann man \(j\) weglassen und alle übrigen Merkmale behalten. Umgekehrt
erzwingt ein einziges solches Paar die Aufnahme von \(j\).

Der Satz handelt von Merkmalsauswahl. Ein Graph kann komplexere
Abbildungen lernen. Deshalb prüfen wir zusätzlich sein Verhalten.

* `responses_differ` verlangt verschiedene Zustände bei zwei korrekten
  unterschiedlichen Antworten unter deterministischer Fortsetzung.
* `complete_add_unresponsive_le` zählt jeden Namen höchstens einmal. Wo
  eine Änderung allein an Stelle \(j\) die Antwort gleich lässt, kann
  der Name die vollständige Prüfung nicht bestehen.
* `no_complete_of_invariant` behandelt beliebige Zusammenfassungen der
  Frage. Wenn zu jedem Namen mindestens eine abzulehnende Alternative mit
  derselben Zusammenfassung existiert, scheitert jeder vollständig davon
  abhängige Leser an mindestens einem Fall pro Name. Die bekannte
  Definition darf ihm dabei vollständig zur Verfügung stehen.

Zum Beispiel ändern einzelne Ersetzungen stets die ungeordnete
Silbenmenge von `Zafera`. Bei `Zarafe` ist die Menge identisch. Eine
Prüfung mit allen sechs Anordnungen der drei verschiedenen Silben
fordert damit zusätzlich eine Unterscheidung der Reihenfolge. Der
Beweis liefert eine Bedingung für die Testdaten. Er sagt weder
die tatsächlichen Fehler noch eine bestimmte Schaltung voraus.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Dynamics/MinimalPairs.lean
lake build NERVA Token
~~~

## Die Reihenfolge zweier direkt aufeinanderfolgender Reize

Was unterscheidet einen Reiz im ersten Takt von einem Reiz im zweiten?
[PulseOrder.lean](../src/NERVA/Dynamics/PulseOrder.lean) betrachtet die
[vorhandene Zellgleichung](../src/NERVA/Dynamics/CellUpdate.lean)
mit Tanh, Start bei null, Zellbias null, ohne zweiten Zustand und
ohne synaptischen Zustrom. Die Eingangszelle erhält einmal den Strom
\(z>0\) und einmal null. \(m\) ist der Gedächtnisfaktor, \(r,a,c\)
sind die Koeffizienten der Aktualisierung für vorherige Aktivität,
aktuellen Strom und konstanten Anteil.

Die Aktivität direkt nach dem Reiz aus Ruhe ist
\(x=\sigma(az+c)\tanh z\). Die Differenz nach zwei Takten zwischen
einem späten und einem frühen Reiz beträgt

\[
G(r)=u(x-\tanh(mx)),\qquad u=\sigma(rx+c).
\]

Für \(0\le m<1\) gelten
\(0<u(1-m)x\le G(r)\le ux\) und
\(G'(r)=x(1-u)G(r)>0\).
Die Formeln `pulse` und `gap_eq` liefern den exakten Kontrast,
`quantitative` die Schranken, `derivative` die Ableitung und
`increase` die strikte Monotonie. Ein niedriger Aktualisierungsanteil
bei fehlendem Strom erhält die Erregung und verringert zugleich den
Unterschied der beiden Reihenfolgen an dieser Zelle.

Bei zwei identischen, unabhängigen Eingangszellen und sonst unveränderten
Eingängen unterscheiden sich nach einer Vertauschung zwei Komponenten um
\(\pm G(r)\). Der quadratische Mittelwert der Differenz über \(V\)
Eingänge beträgt \(G(r)\sqrt{2/V}\). Im trainierten Graphen können
Zellbias, Gedächtnisparameter und Rückkopplung von den Voraussetzungen
abweichen. Das Ergebnis gilt lokal und garantiert keine bestimmte
Ausgabeentscheidung nach einer späteren Frage.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Dynamics/PulseOrder.lean
lake build NERVA Token
~~~

## Wann entscheidet eine Zellgruppe allein?

[BranchTransfer.lean](../src/NERVA/Dynamics/BranchTransfer.lean)
behandelt eine feste Frage nach zwei gleich langen Vorgeschichten A
und B. Zu jeder Menge S übernimmt der Versuch die dort ausgewählten
Zustandsgruppen aus B und alle übrigen aus A. Die Antwort entsteht
nach derselben Fortsetzung. Die Menge darf Eingänge, innere Zellen,
Ausgänge und den verbleibenden Zustand einschließlich Synapsen umfassen.
Der Beweis gilt für beliebige Gruppen und beliebig viele Antwortwerte.

* `endpoints` und `reverse` beschreiben die beiden natürlichen Verläufe
  und die Symmetrie bei Umkehr und Komplement der Auswahl.
* `Switches` fordert, dass der Austausch einer bestimmten Gruppe für
  sich allein in beiden Richtungen zur jeweils anderen Zielantwort führt.
  `Follows` verlangt, dass bei **jeder** Kombination die Herkunft dieser
  Gruppe die Zielantwort festlegt.
* `Consistent` formuliert eine prüfbare Annahme. Wenn bereits B richtig
  ausgegeben wird, bleibt B bei weiteren Übernahmen aus B erhalten.
  Dasselbe gilt in umgekehrter Richtung für A. Unter dieser Annahme
  sind `Switches` und `Follows` äquivalent. Jede Auswahl mit der Gruppe
  enthält deren Einermenge. Jede Auswahl ohne sie liegt im Komplement.
* `follows_unique` und `overlapping_switches` zeigen für verschiedene
  Ziele, dass höchstens eine Gruppe die gesamte Tabelle festlegen
  kann. Schalten zwei einzelne Gruppen je in beiden Richtungen um,
  verletzt die Tabelle die Konsistenzannahme.

Das erklärt die vollständige Prüfung aller 16 Kombinationen bei vier
Gruppen. Nur die beiden Einzeltests können die stärkere Aussage ohne
weitere Annahmen nicht tragen. In der endlichen Tabelle genügt zur
Prüfung der Konsistenz das Hinzufügen jeweils einer Gruppe, da jede
Mengenerweiterung in solche Schritte zerlegt werden kann.

Die Aussage gilt punktweise pro Eingabepaar und Zeitpunkt.
Sie garantiert keine Erreichbarkeit der Mischzustände durch natürliche
Eingaben. Auch eine nichtmonotone Entscheidung kann durch konkurrierende
Beiträge unterschiedlicher Vorzeichen zustande kommen.

## Zwei Reize und eine verschiebbare Pause

[OrderSpacing](../src/NERVA/Dynamics/OrderSpacing.lean) betrachtet zwei
getrennte Eingangszellen. Jede erhält genau einen Reiz. Ein dritter
Zeitplatz bleibt frei. Verglichen wird am Ende aller drei Plätze.
`responses` erlaubt beliebige stille und stimulierte Übergänge auch
auf mehrdimensionalen Zuständen. Vorausgesetzt ist, dass der andere
Reiz die jeweilige Zelle wie ein stiller Schritt beeinflusst.

* `resolves_iff` charakterisiert exakt, wann die beiden Beobachtungen
  gemeinsam eine eindeutige Reihenfolge erlauben. Bei jeder Zelle
  müssen sich früher und später Reiz unterscheiden. Für jeden der
  zwei benachbarten Zeitabstände muss mindestens eine der beiden
  Zellen einen Unterschied zeigen. Eine einzelne Zelle reicht nie aus.
  Ihr Reiz kann bei beiden Reihenfolgen in der Mitte liegen.
* `apart_iff` gibt für skalare Beobachtungen den kleinsten Abstand
  zwischen entgegengesetzten Folgen in der Maximumsnorm an.
  Schreiben wir $x_i,y_i$ für die Antworten auf Reize an Stelle
  $i=0,1,2$ und $D_{ij}=\max(|x_i-x_j|,|y_i-y_j|)$, so ist dieser
  Abstand $\min(|x_0-x_2|,|y_0-y_2|,D_{01},D_{12})$.
  Jeder der vier Terme kommt unter den neun Paarvergleichen vor.
* `robust` schließt eine Kollision bei Messfehlern von höchstens
  $\varepsilon$ pro Zelle aus, wenn der Abstand größer als
  $2\varepsilon$ ist.

Die Existenz einer trennenden Funktion sagt nichts darüber aus, ob der
restliche Graph sie gelernt hat. Frühere Zustände können zudem schon
vor der Beobachtung an andere Zellen weitergegeben worden sein.

## Wann ein früher Reiz stärker wirkt

[QuietOnset](../src/NERVA/Dynamics/QuietOnset.lean) trennt den Einfluss
des Ausgangszustands vor dem Reiz vom weiteren Verlauf nach dem Reiz.
Für die stille Abbildung $Q$, den Puls $P$ und den Zustand $s$ gilt

$$Q(P(s))-P(Q(s)) =
   [P(s)-P(Q(s))] + [Q(P(s))-P(s)].$$

Links steht **früh minus spät**. In `PulseOrder.gap` war das Vorzeichen
umgekehrt. Bei einem Fixpunkt der stillen Dynamik verschwindet die
erste Klammer. Abseits davon kann sie den Abfall nach dem Puls
übertreffen, sodass der frühere Reiz stärker wirkt (`reversal_iff`).

Für $s_{n+1}=Q(s_n)$ nehme der Abstand aufeinanderfolgender Zustände
je Schritt höchstens um den Faktor $k$ zu. Sei $L$ eine obere Schranke
für die Empfindlichkeit von $P$ an genau diesen aufeinanderfolgenden
Zuständen. Dann hat die erste Klammer bei $s_n$ höchstens den Betrag

$$L k^n |s_1-s_0|.$$

`transient` beweist die endliche Abschätzung. Für $0\leq k<1$ wird sie
mit der Wartezeit enger. Bei einem positiven Unterschied oberhalb
der Schranke muss der Pulswert in der zweiten Klammer zunehmen
(`no_decay`). Die Schranke setzt keine globale Kontraktion des Netzes
voraus. Ob die Bedingungen an einer bestimmten Zelle gelten, muss
gesondert geprüft werden.

## Wann reicht ein einzelnes Folgeneuron?

[OrderCell](../src/NERVA/Dynamics/OrderCell.lean) schränkt die
Beobachtung aus `OrderSpacing` auf eine vorhandene kontinuierliche
Zelle mit zwei afferenten Verbindungen ein. Verwendet werden
die drei gemessenen Antworten $x_E,x_M,x_L$ und $y_E,y_M,y_L$
für einen frühen, mittleren oder späten Reiz. Ein Platz bleibt
frei. Gesucht ist ein Schwellenwert, der für jede Lage der Pause
dieselbe Unterscheidung zwischen XY und YX liefert.

Hat der Strom $g x + h y$ für XY stets höhere Werte als für YX,
so gilt notwendig

$$g (x_E-x_L)>0,\qquad h (y_L-y_E)>0.$$

Dazu hält `required` jeweils den anderen Reiz mittig.
Bei gleichgerichteten Zeitverläufen können zwei nichtnegative
Gewichte diese Anforderung allein nicht erfüllen
(`same_sign_obstruction`). Insbesondere genügen die Abstände aus
`OrderSpacing` für sich genommen nicht zum Nachweis einer
Separierung durch die gegebene Verschaltung.

Eine hinreichende Bedingung ist ein positives $\delta$ mit

$$\min\{g(x_E-x_M),g(x_M-x_L),-h(y_E-y_M),-h(y_M-y_L)\}\ge \delta.$$

Die Schwelle $T=g x_M+h y_M$ liegt dann für beide Reihenfolgen
mindestens $\delta$ vom jeweiligen Strom entfernt (`current_bound`
und `reverse_bound`). Streng monotone Verläufe erlauben für jedes
Paar ein passendes Vorzeichen an beiden Verbindungen. Bei
entgegengesetztem Verlauf können sich auch zwei positive Gewichte
eignen. Die Reihenfolge mit höherem Strom hängt dann von den
beiden Verläufen ab.

`cell` verwendet die deterministische Tanh-Zelle mit einem vorherigen
Zustand von null und Bias $-T$. Ein additiver Fehler am Summenstrom
unter $\delta$ im Betrag kann das Vorzeichen der Antwort nicht
ändern. Das Update-Gate ist für jeden endlichen Wert positiv.
Bei gemeinsamem Vorzustand $v=\tanh(t)$ und Bias $t-mv-T$ gilt
dieselbe Richtung für die Änderung gegenüber $v$ (`signed_change`).

Dies ist eine Aussage über eine konkrete lokale Berechnung. Die Werte
$x,y$ bezeichnen das am gewichteten Kontakt anliegende Signal.
Verändern Routing oder synaptische Spuren den übertragenen Strom,
müssen die Annahmen an den effektiven Signalen geprüft werden.
Frühere Aktivitäten, weitere Eingänge oder rekurrente Pfade können
die vereinfachte Schranke aufheben. Das Ergebnis belegt weder das
Erlernen der Kontakte noch den Erfolg bei einer späteren Abfrage.

## Kann ein Zelltausch beide Antworten umkehren?

[DecisionTransfer](../src/NERVA/Dynamics/DecisionTransfer.lean) führt die
Wechselwirkung aus `BindingInteraction` mit dem Austausch von Zellen aus
`BranchTransfer` zusammen. Motiviert ist der Test durch die
[Intervention im Token-Graphen](https://github.com/SirGator/Nerva-Token/blob/7dfd674/docs/benchmarks/dialog-words-single-cells.md).
Die Definitionen gelten ebenso für eine motorische Wahl, wenn zwei
Vorgeschichten und zwei spätere Reize dieselbe Entscheidungsstruktur haben.

Der Eintrag ist die Differenz der Logits für „passt“ gegen „passt nicht“.
Zeilen wechseln die Vorgeschichte, Spalten den Prüfreiz. Vor dem Eingriff
stehen die vier Werte in einer Matrix $D$, danach in $D'$. Für eine
vollständige Umkehr müssen erst beide Diagonaleinträge positiv und beide
anderen Einträge negativ sein. Danach sollen alle Vorzeichen wechseln.
Für nichtnegative Mindestabstände $m$ vorher und $n$ nachher verlangt
`switch_bound`

$$
G=\frac{I(D)-I(D')}{4}\ \geq\ m+n,\qquad
I(D)=D_{11}-D_{12}-D_{21}+D_{22}.
$$

`difference` schreibt $G$ als mittlere Änderung der vier Abstände in
Richtung der jeweils anderen Vorgeschichte. Eine bloße Verschiebung
nach Vorgeschichte plus einer zweiten, allein vom Prüfreiz abhängigen
Verschiebung ergibt $G=0$. `nonadditive` schließt damit eine solche
Erklärung einer vollständigen Umkehr bei $m+n>0$ aus. Eine große
Wechselwirkung allein garantiert weder vier korrekte Vorzeichen noch
den Sieg gegen alle weiteren Ausgabeneuronen.

### Einzelzellen und gemeinsamer Eingriff

Für dieselben Vorgeschichten, Zeitpunkte und Prüfreize sei $G_i$ der
Wert beim einzelnen Austausch der Zelle $i$ und $G_S$ der Wert beim
Austausch der gesamten Menge $S$. Bei vollständiger Umkehr durch $S$
liefert `residual` die untere Schranke

$$
\left|G_S-\sum_{i\in S}G_i\right| \ \geq\ m+n-\sum_{i\in S}G_i.
$$

Mit $G_i\leq L$ folgt durch `budget` auch die Schranke $m+n-|S|L$.
Eine positive rechte Seite zeigt, dass die Summe der Einzeleffekte
den gemessenen Wechsel nicht allein erklären kann. Das Vorzeichen gilt
für die gewählte Intervention. Negative Beiträge bleiben in der Summe
erhalten. Die Differenz lokalisiert keine bestimmte biologische oder
technische Ursache. Die Beweise betreffen reelle Logitwerte, keine
Aussage über Rundung, Lernen oder Erreichbarkeit der Mischzustände.

## Kehrt ein verändertes Zeitintervall die Ordnung um?

[IntervalComparison](../src/NERVA/Dynamics/IntervalComparison.lean)
behandelt zwei Muster und zwei Vergleichsreize. Die Reize sind in beiden
Dimensionen gleich angeordnet. Jeder Eintrag ist die Differenz der Logits
für Gleichheit und Ungleichheit. Sei $M=((a,b),(c,d))$ und

$$
g(M)=\min(a,d)-\max(b,c),\qquad I(M)=a-b-c+d.
$$

`threshold_iff` zeigt, dass genau für $g(M)>0$ eine gemeinsame Schwelle
existiert, die beide Treffer und beide Abweichungen streng trennt.
Das gilt auch bei verschobenem Nullpunkt. Ein weiteres Ausgabeneuron
kann trotzdem bei allen vier Entscheidungen gewinnen.

Für einen rein additiven Einfluss von Muster und Vergleichsreiz ist
$I=0$. `fit_iff` bestimmt den kleinsten maximalen Fehler bei einer solchen
Zerlegung exakt als $|I(M)|/4$. Man erreicht ihn, indem man $I(M)/4$
von den beiden Diagonaleinträgen abzieht und zu den anderen addiert.
Der Beweis schließt kleinere Fehler aus.

Sei $N=((u,v),(w,z))$ die neue Tabelle und $N'$ dieselbe Tabelle mit
vertauschten Spalten. `reversal_error` gibt für jeden gemeinsamen
Verstärkungsfaktor $k\geq0$ und jede Summe $A$ separater Zeilen- und
Spalteneffekte die Schranke

$$
\max_{ij}|N_{ij}-k M_{ij}-A_{ij}|\ \geq\
\frac{k\,g(M)+g(N')}{2}.
$$

Wenn die alte Tabelle in der richtigen und die neue in der umgekehrten
Richtung trennt, ist die Schranke positiv. Ein globaler Zeitversatz in
den **Logitwerten**, eine gemeinsame positive Skalierung und unabhängige
Effekte von Muster und Vergleichsreiz reichen dann auch gemeinsam zur
Erklärung nicht aus. Welche Zellen oder Übergänge die Veränderung
bewirken, bleibt eine experimentelle Frage.

## Wann bleibt eine Reaktion ohne neue Eingabe erhalten?

[CellPersistence](../src/NERVA/Dynamics/CellPersistence.lean) betrachtet
die vorhandene skalare Zellregel mit $u=\sigma(rx+az+c)$ und

$$
x'=(1-u)x+u\tanh(mx+z+b).
$$

Da $0<u<1$ gilt, sind die Fixpunkte genau die Lösungen von
$x=\tanh(mx+z+b)$ (`fixed_iff`). Der Faktor $u$ kann den Verlauf
und die Geschwindigkeit verändern. Für $m\geq0$ ist bei ausbleibendem
Strom das Intervall $[p,\infty)$ genau dann invariant, wenn $p\leq\tanh(mp+b)$ (`lower_iff`).
Dazu muss der ganze Übergang als Funktion von $x$ nicht monoton sein.

`separation` erlaubt auch begrenzte Ströme. Liegt ein Verlauf ab
$p$ und der andere unter oder auf $q<p$, genügt bei künftigem
Mindeststrom $l$ für den ersten und Höchststrom $h$ für den zweiten

$$
p\leq \tanh(mp+l+b), \qquad \tanh(mq+h+b)\leq q.
$$

Der Abstand beträgt dann nach jeder endlichen Zahl weiterer Schritte
mindestens $p-q$. Die Anwendung $p=1/2$, $q=0$, $l=h=0$ vergleicht
eine zuvor stimulierte Zelle und einen Verlauf ohne Reiz. Ein späterer
Buchstabe an genau diesem Port kann die Stromannahmen verletzen. Der
Satz setzt reelle Parameter voraus. Er garantiert weder Stabilität unter
beliebigen Störungen noch korrekte Antworten des ganzen Graphen.

## Kann die Spur für eine endliche Zeit ausreichen?

[FinitePersistence](../src/NERVA/Dynamics/FinitePersistence.lean)
lockert die Forderung einer dauerhaft invarianten oberen Aktivität.
Für $r\le0$, $a,m\ge0$, $l\le z\le h$ und $x\ge p$ seien

$$
L=\min(p,\tanh(mp+l+b)),\qquad \rho=1-\sigma(rp+ah+c).
$$

Der Kandidat beträgt mindestens $L$. Der Anteil des alten Zustands
beträgt mindestens $\rho$. Also ist $x'\ge L+\rho(x-L)$.
Der Satz `finite_floor` schließt die Induktion über den Zeitraum,
in dem die Annahme $x\ge p$ benötigt wird. Es genügt bei $X_0\ge p$
die einzelne Prüfung am gewünschten Horizont $N$

$$
L+\rho^N(X_0-L)\ge p.
$$

Dann liegt jeder Zustand bis einschließlich $N$ oberhalb oder auf
$p$, selbst wenn der Kandidat an der Schwelle unter $p$ liegt.
Für eine zweite Bahn unterhalb oder auf $q$ mit maximalem Eingang
$h$ und $\tanh(mq+h+b)\le q$ folgt in `finite_gap` der gemeinsame
Mindestabstand $p-q$. Die beiden Stromeingänge dürfen sich unterscheiden.

Die Anwendung auf eine Eingabezelle ohne eingehende Synapsen und
ohne erneuten Reiz setzt $l=h=0$. Bei verschiedenen Buchstaben
lässt sich so ein zeitlicher Unterschied zum Verlauf ohne diesen
Buchstaben absichern. Ob das Netz auch die **Reihenfolge** zweier
anwesender Buchstaben trennen kann, ist eine zusätzliche Frage.
Eine Auswertung mit gerundeten Parametern hat eigene numerische
Fehler und ist vom Satz über reelle Zahlen zu unterscheiden.

## Eine Regel beibehalten oder durch die nächste ersetzen

[RuleOrder.lean](../src/NERVA/Dynamics/RuleOrder.lean) trennt zwei
Anforderungen. Bei der [einmaligen Anweisung](https://github.com/SirGator/Nerva-Token/blob/5154c82/docs/benchmarks/dialog-words-standing-rule.md)
unterscheidet sich nur der erste Reiz. Jede spätere Aufgabe kann
ihre eigene generierte Antwort als Rückkopplung verwenden. Bei
deterministischer Fortsetzung erzwingt eine unterschiedliche letzte
Entscheidung verschiedene vollständige Zustände an jeder vorherigen
Grenze (`distinguish_at_cut`). Die Zwischenantworten dürfen alle
gleich sein. Der Satz verortet den Unterschied in keiner bestimmten
Zellgruppe.

Für einen Wechsel betrachtet `order_required` zwei Blöcke $F,G$.
Ein Block enthält die Anweisung und beliebige weitere Reize. Wenn
$F(G(x))$ und $G(F(x))$ verschiedene Antworten ermöglichen, können
die beiden Blöcke an diesem Zustand nicht kommutieren. Für die
Deutung als reine Anweisungsreihenfolge müssen die sonstigen Reize
in beiden Blöcken übereinstimmen. Eine unveränderte Punktzahl für
`11` und `22` allein prüft diese Eigenschaft nicht.

Sei $d$ ein Abstandsmaß, $m$ der geforderte Abstand der signierten
Entscheidungsgröße von null und $L$ eine Schranke für deren Änderung
pro Abstand. Wenn die Folgeschritte die Zustandsdifferenz jeweils
um höchstens den Faktor $\rho\ge 0$ verändern, ergibt `order_budget`

$$
2m\le L\rho^n d(F(G(x)),G(F(x))).
$$

Die Voraussetzung muss nur auf den beiden verglichenen Bahnen gelten.
Auch $\rho>1$ ist zulässig. Keine Kontraktion der Runtime wird
vorausgesetzt oder aus den Ausgaben geschätzt.

### Exakte Bedingung für ein skalares Teilmodell

Die vorhandene Zellregel lässt sich als $B_u(p,x)=(1-u)x+up$
schreiben (`cell_update`). Wenn die beiden Anweisungen unabhängig
von ihrer Reihenfolge die festen Paare $(u,p)$ und $(v,q)$ bewirken,
beträgt der Unterschied nach beiden Schritten genau $uv(p-q)$
(`order_gap`). Für Kandidaten $\pm p$, denselben Anteil $u$ und
nachfolgende Schritte $x_{t+1}=\rho x_t + b_t$ mit gemeinsamen
Strombeiträgen $b_t$ gilt eine schärfere Aussage. Sei $D_n$ das Ergebnis
dieser $n$ Schritte ab dem Wert null. Beide Reihenfolgen erfüllen
die jeweils richtige Entscheidung mit Abstand mindestens $m$ von
null genau dann, wenn

$$
|\rho^n(1-u)^2 x+D_n|+m\le \rho^n u^2 p.
$$

Der bewiesene Satz `latest_iff` zeigt, welchen Abstand der frühere
Zustand und die spätere gemeinsame Verschiebung beanspruchen.
Bei einer rekurrenten Zelle können Kandidat, Aktualisierungsanteil
und synaptische Ströme selbst von der Vorgeschichte abhängen.
Dann müssen die Annahmen getrennt geprüft werden. Die Gleichung
beschreibt keine automatisch gültige Grenze des Gesamtmodells.
