# Wann nützt eine hemmende Verbindung?

Im [Blockadeversuch an Stand 4](https://github.com/SirGator/NERVA_Modell/blob/154a650e5a88646a33039cd0de842e03470c1ced/research/observatory/ATTENUATION.md#L183-L201)
fehlte in 28 von 200 Fenstern jeder Motorimpuls. Ohne die 260 neueren
hemmenden Kernkontakte gab es in jedem Fenster Motoraktivität. Die Gruppe
unterdrückte demnach 28 binäre Antworten im Vergleich der beiden Verläufe.
**Ob die Unterdrückung nützlich war, ist damit offen.**

## Gepaarte Prüfung

Für einen kontrollierten Versuch vorab ein binäres Ereignis samt Frist
festlegen, etwa das Auslösen einer bestimmten Taste. Gleich viele Fälle
mit gewünschtem und unerwünschtem Auslösen wählen, jeweils $n>0$.
Jeden Fall aus derselben Sicherung auf zwei eingefrorenen Kopien mit
gleichen Sinnesimpulsen und gleicher Rückmeldung starten. Auf einer
Kopie [den Kontakt blockieren](https://github.com/SirGator/NERVA_Modell/blob/154a650e5a88646a33039cd0de842e03470c1ced/Modell/src/model.rs#L936-L943).
Dabei gelöschte unterwegs befindliche Impulse mitprotokollieren.
Eine leere Blockade prüft den Versuchsaufbau. Sollwerte bleiben
ausschließlich in der Auswertung.

| Wechsel von blockiert zu intakt | Gesamt | Hilfreich | Schädlich |
|---|---:|---:|---:|
| Auslösung fällt weg | $s$ | $b$ unerwünschte | $s-b$ gewünschte |
| Auslösung kommt hinzu | $r$ | $g$ gewünschte | $r-g$ unerwünschte |

Unveränderte Antworten bleiben im Nenner. Bei gleicher Gewichtung beider
Fehlerarten beträgt der Gewinn an korrekten Antworten
$U=2(b+g)-(s+r)$. Der Anteil steigt um $U/(2n)$. Ein positiver
Wert bedeutet eine Verbesserung für genau diese Fälle und diese Frist.
Beide Fehlerarten zusätzlich getrennt berichten. Ein Gruppenversuch
liefert keinen Einzelwert für die beteiligten Synapsen.

## Was aus beobachteten Wechseln folgt

[Lean](CheckInhibitoryUtility.lean) beweist für jeden zulässigen Vergleich

$$
-M\le U\le M,\qquad
M=s+r-2\bigl(\max(0,s-n)+\max(0,r-n)\bigr).
$$

Beide Grenzen sind erreichbar. Für das Maximum ordnet man so viele
Unterdrückungen wie möglich den unerwünschten und so viele zusätzliche
Auslösungen wie möglich den gewünschten Fällen zu. Die Vertauschung der
Klassen liefert das Minimum. Bis auf unveränderte Antworten im gesamten
Panel oder einen gleichgerichteten Wechsel aller Antworten sind beide
Vorzeichen möglich. Ein beobachteter Gewinn über $2k$ bleibt positiv,
wenn höchstens $k$ hilfreiche Wechsel nachträglich als schädlich gelten.

**Anwendung auf die 28 Fenster.** Selbst wenn genau 100 der 200
Fenster Aktivität verlangt hätten, wären $-28$ und $+28$ korrekte
Antworten als Differenz möglich, entsprechend −14 und +14 Prozentpunkten.
Erst ab 15 berechtigten Unterdrückungen wäre der Gewinn positiv.
Der freie Lauf hatte keine solchen Sollwerte. Die Rechnung veranschaulicht
die fehlende Information und ist keine Schätzung des Aufgabenerfolgs.

## Lokale Wirkung und externe Bewertung

Für einen einzelnen Zeitpunkt, dieselbe feuerbereite Zelle und sonst
gleiche Eingänge sei $v$ das Potential einschließlich der übrigen
Eingänge vor dem Reset, $w\ge0$ der Betrag des hemmenden Beitrags.
Genau bei $0\le v-\theta<w$ verhindert er das Überschreiten oder
Erreichen der Schwelle $\theta$. In diesem idealisierten Einzelschritt
ist ein gegenteiliger Wechsel ausgeschlossen. Über mehrere Zeitpunkte
können Rückkopplung, Reset und Refraktärzeit ihn ermöglichen.

Der [lokale Regelkontext](https://github.com/SirGator/NERVA/blob/4f2a8de084ebab9c90eb8ce10b8d6f9ae9946d51/src/learning/utility.rs#L139-L165)
enthält unter anderem Synapse, Zielzelle, Polarität, Ereigniszeit und
Lernspur. Der [Diagnosebericht zur Integration](https://github.com/SirGator/NERVA/blob/4f2a8de084ebab9c90eb8ce10b8d6f9ae9946d51/src/runtime/simulation.rs#L59-L104)
erlaubt zusätzlich, zeitgleiche Beiträge und Schwellenabstände zu
prüfen. Die vollständige Vergleichsantwort und der Sollwert stehen
der lokalen Regel nicht zur Verfügung.
[ExcitatoryCausalUtility](https://github.com/SirGator/NERVA/blob/4f2a8de084ebab9c90eb8ce10b8d6f9ae9946d51/src/learning/excitatory_utility.rs#L62-L77)
bewertet nur erregende Kontakte. Der vorgeschlagene Test ändert weder
die Regel noch den [Schutz vor Abbau](SensoryPolarity.md).

Prüfung mit `lake env lean -DwarningAsError=true research/validation/CheckInhibitoryUtility.lean`.
