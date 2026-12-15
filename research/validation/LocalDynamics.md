# LR-0084 · Lokale Dynamik, Stabilisierung und Exploration

[Bericht](../investigations/LR-0084.md) · [gemeinsamer Import](../lean/Research/LocalDynamics.lean) · [Kleinsttests](CheckLocalDynamics.lean) · [Wissenskarte](../KNOWLEDGE_MAP.md) KM-1531 bis KM-1614

Die elf Module enthalten 103 Sätze einschließlich der mathematischen Hilfssätze. Die Aussagen betreffen unterschiedliche reduzierte Modelle. Ein Beweis über eine Projektion von Gewichten ergibt noch keine Aussage über Konvergenz von Membranpotentialen, erlernte Bedeutungen oder eine erfolgreiche Handlung. Auch der direkte Anschluss einer Modellgröße an den Rust-Versuch ist eine separat zu prüfende Voraussetzung.

## Konventionen und Parameterprüfung

Ein synaptischer Betrag ist in Gewichtseinheiten angegeben. Das Budget zählt Beträge, keine Energie, synaptische Ladung, Übertragungsrate oder Zahl gleichzeitig ausgelöster Spikes. Die generische Kontaktliste verwendet für jede Kante eine eigene Identität. In der linearen Matrixrechnung steht ein Koeffizient für ein Quell-Ziel-Paar. Beim Zusammenfassen paralleler Kontakte kann sich durch gegensätzliche Vorzeichen die Betragssumme verkleinern. Diese Ebenen sind bei einer Übertragung auf die Simulation auseinanderzuhalten.

Das Budget gilt für die einbezogene Liste am Fensterende. Ausgeblendete oder gespeicherte Kontakte, schon abgesandte Signale und spätere Änderungen sind außerhalb dieses Schritts. Eine geforderte Mindeststärke bezieht sich bei vorzeichenbehafteten Gewichten auf den Betrag. Ein negativer Beitrag hemmt bei positiver Quellenaktivität. Bei wechselnden Listen ist die aktuelle Reservebilanz für jede betroffene Quelle neu zu erheben.

### Exakte Nachrechnung einer Kontaktliste

Aus dem Wurzelverzeichnis von NERVA_Math prüfen die folgenden Befehle die Bibliothek, die [25 konkreten Beispiele](CheckLocalDynamics.lean) und den [unabhängigen Test der Budgetregel](check_local_dynamics.py).

```sh
lake build Research.LocalDynamics
lake env lean -DwarningAsError=true research/validation/CheckLocalDynamics.lean
python3 research/validation/check_local_dynamics.py
bash check.sh
```

Der [rationale Prüfer](ReplayLocalDynamics.lean) übernimmt eine Liste je Zeile. Zuerst steht das Budget B, anschließend folgen Paare aus signiertem Vorschlag w und nichtnegativer Anforderung u. Alle Eingabewerte sind ganze Zahlen in derselben frei gewählten Einheit. Die angeforderte Reserve wird am Betrag des Vorschlags gekappt. Bei negativer Vorgabe, unvollständigem Paar oder unfinanzierbarer Reserve bricht die Rechnung mit einem Fehler und der Satznummer ab.

```sh
printf '%s\n' '2000 2000 500 -1000 500' '2000 2000 0 -1000 0' '0' '1 1 1 1 0' |
  lake env lean -DwarningAsError=true --run research/validation/ReplayLocalDynamics.lean
```

Die Ausgabe enthält Kürzungsfaktor, neue Betragssumme und die signierten Endgewichte in derselben Reihenfolge.

```text
1/2 2000 1250 -750
2/3 2000 4000/3 -2000/3
1 0
0 1 1 0
```

Die Validierungsbeweise `clip_exact` und `replay_exact` verbinden die rationale Rechnung durch exakte Einbettung mit der reellen Reserve- und Kürzungsformel. Der Python-Prüfer überprüft die Richtung, alle Betragsgrenzen, die neue Gesamtsumme und das gemeinsame Verhältnis der ungeschützten Anteile über rationale Brüche. Er verwendet sieben Randfälle und 896 Fälle mit Seed 84001 bei Kontaktzahlen zwischen eins und 64. Alle 903 Listen bestanden. Der zusätzliche Fall `1 1 1 -1 1` wurde wegen der unzureichenden Deckung abgelehnt. Geprüft sind die angegebenen synthetischen Zahlen. Eine Rundung von Gleitkommadaten beim Export kann eine knappe Budgetentscheidung verändern.

### Direkter Vergleich mit dem nativen Budgetschritt

Der [Rust-Abgleich](check_contact_budget.py) verwendet einen benachbarten Checkout von NERVA und ein temporäres Buildverzeichnis. Der geprüfte Stand ist `6080dca17177925178b4e64656757a212420207e`. Das Programm gibt die SHA-256-Werte der [Budgetimplementierung](https://github.com/SirGator/NERVA/blob/6080dca17177925178b4e64656757a212420207e/src/framework/budget.rs) und des [Originaltests](https://github.com/SirGator/NERVA/blob/6080dca17177925178b4e64656757a212420207e/tests/contact_budget.rs) aus. Es kompiliert zuerst die Originaltests mit rustc ohne optionale Merkmale und verwendet anschließend denselben Graphkonstruktor für die [Messprobe](contact_budget_probe.rs).

```sh
python3 research/validation/check_contact_budget.py
```

Alle sieben Originaltests bestanden. Für die Vergleichsrechnung dient 1/1000 einer Gewichtseinheit als Eingabeeinheit. Rust führt die Polarität an der Quelle und den Betrag am Kontakt. Die Probe überträgt das Vorzeichen der hemmenden Quelle 2 bei der eingehenden Liste auf den entsprechenden Beitrag. Nichtplastische und deaktivierte Kontakte werden mit voller Reserve berücksichtigt.

| Liste | B | Sollbeträge mit Vorzeichen in Gewichtseinheiten | Vergleich |
|---|---:|---|---|
| Ziel 1, gemischte Polarität | 0,75 | 0,5 und −0,25 | exakt |
| Quelle 0, angeforderte Reserve je 0,625 | 1,125 | 0,625 und 0,5 | exakt |
| Quelle 2 | 0 | 0 | exakt |
| Quelle 4 ohne Ausgänge | 0 | leere Liste | exakt |
| Quelle 0 vor Ergänzung | 1,5 | 1 und 0,5 | exakt |
| Quelle 0 nach weiterem Kontakt der Stärke 0,5 | 1,5 | 0,75 und zweimal 0,375 | exakt |
| Quelle 3, nichtplastisch und deaktiviert | 0,5 | zweimal 0,25 | exakt |

Für Quelle 3 scheitert Budget 0,49 an der geschützten Summe 0,5. Beide Verfahren lehnten diesen Fall ab. Bei Quelle 0 und ungeschützten Beträgen 1 und 0,5 wurden zusätzlich alle 151 Grenzen i/100 von null bis 1,5 gemessen. In allen Fällen blieb die tatsächliche Summe unter oder auf dem Grenzwert. Drei Gewichtspaare stimmten exakt mit den idealen Dezimalvorgaben überein. Das größte Defizit der Betragssumme gegenüber der rationalen Rechnung betrug 8,82148742676·10⁻⁸ Gewichtseinheiten. Der Rust-Schritt summiert in f64 und rundet gekürzte Einzelbeträge nach unten auf f32. Diese Messung liefert keine allgemeine Gleitkommaschranke.

Eine zusätzliche Rust-Probe legte das Nullbudget bei gleichem externem Impuls an Quelle 0 bei 1000 µs einmal bei 900 µs und einmal bei 1100 µs an. In beiden Fällen wurden die zwei Ausgangsgewichte null. Nur die spätere Kürzung ließ die Entladung an Ziel 1 bei 2500 µs zu. Das prüft die bereits versandte Wirkung im Simulator separat von der algebraischen Budgetregel. Der Vergleich betrifft kontrollierte Grenzfälle und liest keine experimentellen Protokolle oder Checkpoints.

## [Budget](../lean/Research/LocalDynamics/Budget.lean) und [Competition](../lean/Research/LocalDynamics/Competition.lean)

Es gelten A = Σ |wᵢ| für die vorgeschlagene Stärke, rᵢ = min(|wᵢ|,uᵢ) und R = Σ rᵢ. Zulässigkeit bedeutet 0 ≤ rᵢ ≤ |wᵢ| und R ≤ B. Die Kürzung verwendet die [bereits vorhandene Projektion](../lean/Research/Tissue/Plasticity.lean) auf dem ungeschützten Teil. Entscheidend für die Wirkung ist, **welche Kontakte zusammen konkurrieren**.

| Sätze | Bedingung und Folgerung | Messbezug und Grenze |
|---|---|---|
| feasible, no_reserve, start_fraction | Die gekappte Anforderung ist bei nichtnegativen Vorgaben und ausreichendem Budget zulässig. Keine Reserve benötigt B≥0. Ein nichtnegativer Faktor f des Startbetrags ist bezahlbar, falls f mal die gesamte Startmasse der aktuell berücksichtigten Kontakte in B passt. | Der Schutz kann einen bereits verlorenen Betrag nicht rekonstruieren. Kontakte mit neuen Kennungen benötigen eine eigene Startkonvention. |
| impossible | Bei R>B kann kein Gewichtsvektor sowohl alle Mindestbeträge als auch das Gesamtbudget einhalten. | Eine abweichende Regel, etwa zusätzliche Kürzung der Reserven, hat andere Voraussetzungen. |
| rest_sum, magnitude, identity, proportional, factor | Die ungeschützte Summe ist A−R. Bei A≤B bleibt der Vorschlag unverändert. Sonst bleibt pro Kontakt der Betrag rᵢ+(|wᵢ|−rᵢ)·f mit f=(B−R)/(A−R) in [0,1). | Die Division erfolgt nur bei positivem Nenner. Bei A=R und zulässiger Reserve gilt die Identität. |
| protected_floor, nonincreasing, no_creation, polarity | Jeder Endbetrag liegt zwischen Reserve und Vorschlag. Das Produkt aus altem und neuem Gewicht bleibt nichtnegativ. Ein zuvor fehlender Beitrag bleibt null. | Keine Aussage über die Änderungen durch die vorangegangene lokale Lernregel. |
| exact_mass, bounded, fixed_iff, idempotent, zero_budget | Endsumme min(A,B), Fixpunkt genau für A≤B. Erneute Kürzung bei demselben Budget ohne weitere Änderungen lässt die Ausgabe unverändert. B=0 führt bei erfüllten Voraussetzungen zur Nullzeile. | Der Fixpunkt betrifft die Kürzung für sich. Gewichtslernen und Umbau können den nächsten Vorschlag ändern. |
| rank_of_excess, collapsed | Bei R<B bleibt die strikte Rangfolge der Beträge abzüglich Reserve erhalten. Bei B=0 können sämtliche Unterschiede verschwinden. | Gesamtbeträge können durch verschiedene Reserven anders geordnet sein. |
| crossing, floor_sufficient | Bei A>B bleibt mindestens der Betrag θ genau für (θ−rᵢ)(A−R) ≤ (|wᵢ|−rᵢ)(B−R). Die Reserve allein genügt, wenn sie θ erreicht. | Ein Beitrag dieser Höhe muss in der Folgedynamik keinen Spike bewirken. |
| loss_budget, suppressed | Die Gesamtkürzung beträgt max(0,A−B). Zwei Einheitskontakte mit B=1 teilen ohne Reserve das Budget zu gleichen Teilen. Schutz eines Kontakts kann den gesamten anderen Beitrag entfernen. | Wettbewerb kann hilfreiche Signale vernichten. Der Beweis setzt keine semantische Bewertung der Kontakte voraus. |
| signed_cancellation, disinhibition | Die Gewichte +1 und −1 summieren sich zu null, ihre Beträge zu zwei. Bei fester Erregung 1,6 kann die Kürzung eines hemmenden Beitrags von −1 auf −0,5 einen Übergang über Schwelle eins auslösen. | Weniger absolute Stärke kann mehr Zielaktivität erlauben. |
| within_window | Ein beliebig großer Vorschlag an einem Einzelkontakt ist mit Endsumme eins vereinbar. | Vor und nach Kürzung messen. Die vorherige Dynamik bleibt offen. |

## [Flow](../lean/Research/LocalDynamics/Flow.lean) und [Homeostasis](../lean/Research/LocalDynamics/Homeostasis.lean)

In [Tissue.Stability](../lean/Research/Tissue/Stability.lean) bezeichnet W den linearen Übergang mit Ziel als erstem Index. Für Quelle i und Ziel j steht wᵢⱼ aus dem Bericht daher an Matrixstelle Wⱼᵢ. Ausgänge sind Spalten und Eingänge Zeilen. Das Verwechseln dieser Richtungen ändert die Bedeutung einer Verstärkungsgrenze.

| Sätze | Bedingung und Folgerung | Messbezug und Grenze |
|---|---|---|
| projected, variable_topology | Individuelle Ausgangsbudgets begrenzen die jeweiligen Quellspalten. Für je Fenster zulässige Reserven gilt die Summengrenze auch bei anderer Länge der Kontaktliste. | Keine Aussage über die Identität erhaltener Kontaktpartner. |
| weighted_total, total_gain, total_iff | Die Betragssumme der linearen Ausgabe ist höchstens Σ Bᵢ·|xᵢ|. Ein gemeinsames Ausgangsbudget q ist äquivalent zur Grenze q auf die Verstärkung der Betragssumme für alle Eingaben. Die Umkehrung testet jeweils eine einzelne aktive Quelle. | L¹-Norm eines Schritts. Die Budgets gelten für die angegebene Matrix und die Umkehrung setzt frei wählbare Testanregungen voraus. |
| target_iff, convergence, divergence | Ein Eingangsbudget begrenzt genau den maximalen Zielbetrag bei Eingängen bis Betrag eins. Ein zusammenlaufender und ein verzweigter Dreizellgraph ohne Selbstkontakte trennen die beiden Schranken. | L∞-Norm eines Schritts. Ein gemeinsamer Grenzwert der anderen Richtung folgt im Allgemeinen nicht. |
| switched, decay, bounded_cycle | Bei wechselnden linearen Übergängen mit einheitlichem q≥0 ist die Betragssumme nach n Schritten höchstens qⁿ mal die Anfangssumme. Bei q<1 klingt sie ab. Zwei wechselseitige Kontakte zu je eins erlauben einen Zweierzyklus. | Feste Zellmenge, keine zusätzlichen Anregungen oder zeitlichen Zustände. Ein Spikemodell mit Reset und Verzögerungen erfordert zusätzliche Vergleichsbeweise. |
| local_observation, band, robust | Nichtnegative, normierte Nachbarschaftsgewichte liefern einen Wert im gemeinsamen Aktivitätsbereich. Ein Betrag von höchstens d je Messfehler bewirkt höchstens d Änderung des Mittels. Stellen mit Gewicht null sind irrelevant. | Pro Zelle darf ein anderer Kern verwendet werden. Die Fehlergrenze vergleicht denselben Kern. |
| clipped, neutral, overactive, underactive, fixed_iff | Der Modellschritt erhöht die Schwelle über dem Aktivitätsband und senkt sie darunter, jeweils begrenzt durch die zulässigen Schwellenwerte. Bei positiven Schritten sind die Fixpunkte genau das neutrale Band oder die zugehörigen blockierten Randwerte. | Messwert in lokaler Aktivität, Änderung in Schwelleneinheiten je Fenster. Keine Annahme eines zentralen Sollsignals. |
| inactive_floor, hidden_extremes, oscillation | Ein Antrieb unter der kleinsten Schwelle bleibt zu schwach. Ein Mittel von 1/2 erlaubt Einzelwerte null und eins. Bei Antrieb eins und neutralem Band [1/4,3/4] kann eine Schrittweite eins die Schwelle zwischen 1/2 und 3/2 wechseln lassen. | Feuerrate, Stille und Sättigung auch je Zelle prüfen. |

## [Association](../lean/Research/LocalDynamics/Association.lean), [Dendrites](../lean/Research/LocalDynamics/Dendrites.lean) und [Replay](../lean/Research/LocalDynamics/Replay.lean)

| Sätze | Bedingung und Folgerung | Messbezug und Grenze |
|---|---|---|
| nested, extra_pairs, no_timing_separation | Ein breiteres [Paarfenster](../lean/Research/Temporal/Plasticity.lean) schließt alle vorherigen Treffer ein. Eine früher liegende positive Differenz lässt sich durch dieses Zeitfenster nicht vom noch späteren gewünschten Effekt aussortieren. | Die obere Grenze ist offen. Gemessen wird ab Ankunft am Kontakt. |
| invariant, closed, retention, acquisition | Für den lokalen Schritt x′=px+(1−p)u mit p in [0,1] bleibt ein gemeinsames Werteintervall erhalten. Bei konstantem u gilt xₙ=u+pⁿ(x₀−u). | p ist eine dimensionslose Behalterate je Schritt. Für veränderlichen Antrieb gilt diese geschlossene Formel nicht. |
| joint_iff, incompatibility, faster_forgets, different_clocks | Bei komplementären Spuren mit gleichem p sind die Mindestanteile a und b gleichzeitig möglich genau für a≤pⁿ≤1−b. Kleineres p erhöht den Neuerwerb und mindert den Erhalt. Zwei getrennte Raten 0,99 und 0,5 erlauben nach vier Schritten beides über 0,9. | Die getrennten Antriebe und die Zuordnung zu langsamer und schneller Spur sind vorgegeben. |
| transient_ceiling | Bei z₀=0 und zₙ₊₁=s zₙ+(1−s)fⁿ ist zₙ≤(1−s)(1−fⁿ)/(1−f) für 0≤f<1 und 0≤s≤1. | Eine schnell abklingende Anregung kann für einen langsamen Speicher zu kurz sein. |
| charge, required, spread_loses | Jeder aktive Zweig benötigt mindestens die Zweigschwelle. Bei nichtnegativen Summen ist die nötige Gesamtladung für m aktive Zweige mindestens m mal diese Schwelle. Aufteilung von 1,2 auf zweimal 0,6 kann bei Schwelle eins jede Zweigantwort entfernen. | Kein zwischenzeitlicher Ladungsverlust im Summenmodell. |
| pair_detector, no_linear_detector | Zwei paarweise verdrahtete Teilzweige erkennen Gleichheit zweier binärer Eingänge. Keine einzelne Schwelle auf einer Summe getrennter Beiträge kann alle vier Fälle trennen. | Konstruierte Verteilung der Kontakte. Die Entstehung der Verzweigung ist offen. |
| robust_gap | Zwei Impulse mit exponentiellem Zerfall erreichen sicher die Zweigschwelle genau dann, wenn der größte zulässige Abstand im [Integrationsradius](../lean/Research/Temporal/Integration.lean) liegt. | Erster Beitrag positiv, zweiter unterschwellig, positive Zeitkonstante. Alle Zeiten in derselben Einheit. |
| isolated_quiet, selective_crossing | Ein anfangs unterschwelliges positives Schwellenmodell mit bloßem Zerfall bleibt unter der Schwelle. Bei identischem linearem Zerfall a und konstanten Antrieben u,v tritt nur im ersten Verlauf eine Überschreitung auf, wenn v≤(1−a)θ<u und genau dann. | [Skalare Referenz](../lean/Research/Perception/SpontaneousReactivation.lean). Spontane Aktivität trägt noch keine Sequenzidentität. |
| same_counts, same_order_different_update | Vertauschte Ereignisse können dieselben Zählungen liefern. Eine eingefügte Leerstelle erhält sogar die Reihenfolge und kann das Ereignispaar aus dem Lernfenster bewegen. | Reihenfolge, Kennungen und Abstände getrennt beobachten. |
| accumulated, enough_pairs, false_trace | n positive Paarungen mit gleichem Schritt g ergeben min(Kappe,w₀+ng). Vier Paarungen zu 0,25 können von null auf eins führen, unabhängig von der Bedeutung eines wiederholten Inhalts. | Keine Depression, Konkurrenz oder nachträgliche Kürzung. Fehlinhalt ist eine externe Interpretation der Paarung. |

## [Relay](../lean/Research/LocalDynamics/Relay.lean) und [Motor](../lean/Research/LocalDynamics/Motor.lean)

| Sätze | Bedingung und Folgerung | Messbezug und Grenze |
|---|---|---|
| shared_gain, common_inhibition | Ein gemeinsamer positiver Faktor entspricht einer umgekehrt skalierten Schwelle. Ein gemeinsamer Abzug entspricht einer erhöhten Schwelle. Beides bewahrt die lineare Rangfolge. | Beide Alternativen müssen getrennt beobachtet werden. |
| reversal, robust_iff | Bei gleichem Doppelreiz a,b und gegensätzlichem Kontext u bzw. v verlangt die doppelte Umkehr a+u≥θ, b+v≥θ, 2u>b−a und 2v>a−b. Gegen frei kombinierbare Fehler bis ε ist der erste Sieg genau für a≥θ+ε und a−b>2ε sicher. | Bei Gleichstand kein Sieg. Veränderungen der Schwellendynamik werden nicht modelliert. |
| masking, context_only | Gemeinsame Sättigung kann einen bisherigen Sieg in Gleichstand verwandeln. Umgekehrt genügen zwei gegensätzliche Kontexte ohne Reiz für gegensätzliche Antworten. | Doppelte Umkehr am Doppelreiz, reizfreie Kontextprobe und Eingriff in die Rückwege separat prüfen. |
| predicts_iff, faithful_copy | Eine Erwartung aus der Aktionskopie ist genau möglich, wenn alle Absichten mit gleicher Kopie dieselbe Sollwirkung haben. Bei verschiedenen Sollwirkungen muss die Kopie injektiv sein. | [Existenz eines Decoders](../lean/Research/Generalization/PerceptualInvariance.lean) für feste Funktionen. Der Nachweis seines Erwerbs bleibt offen. |
| replacement, copy_only | Bei bekannter Absicht und jeder möglichen Ersetzung ist korrekte Zustellung aus der Antwort genau bei injektiver Wirkung feststellbar. Die Kopie allein kann korrekte von ausgefallener Zustellung nicht unterscheiden. | Ein tatsächlich gemessenes Folgesignal ist Voraussetzung der Ersetzungsdiagnose. |
| omitted_or_late, robust_detection | Ein Einzelereignis nach der Frist fehlt in allen früheren Messungen. Bei geordneten skalaren Soll- und Ersatzwirkungen a≤b mit Fehlerradius ε trennt der symmetrische Abweichungstest beide sicher genau für b−a>2ε. | Zeit- und Messunsicherheit getrennt ausweisen. Erkennung beweist noch keine Reparatur. |
| indistinguishable_origins | Dieselbe binäre Wirkung kann bei Handlung oder unabhängigem Fremdereignis auftreten. | Aktionskopie, tatsächliche Zustellung und äußere Störung getrennt manipulieren. |

## [Habituation](../lean/Research/LocalDynamics/Habituation.lean) und [Exploration](../lean/Research/LocalDynamics/Exploration.lean)

| Sätze | Bedingung und Folgerung | Messbezug und Grenze |
|---|---|---|
| envelope, repeated, attenuated, no_drive | Eine Eingabe x und lokale Gewöhnung h zwischen null und eins ergeben x(1−h) zwischen null und x. Nach n Wiederholungen eines Einheitsreizes ist der verbleibende Antrieb pⁿ, streng fallend für 0<p<1. | Spurenbeginn null, konstante Darbietung, keine Eigenanregung in diesem Eingangsterm. |
| rest, rebound | Nach n Erfahrungen und k Leerfenstern beträgt die erneute Antwort 1−pᵏ(1−pⁿ). Für n,k positiv und 0≤p<1 ist sie größer als vor der Pause. | Ein Anstieg kann allein durch Erholung erklärt werden. |
| false_novelty, alias_collision | Ein bekannter Reiz kann nach Ruhe eine stärkere Antwort auslösen als ein unbekannter schwächerer Reiz. Zwei Reize mit gleichem Code können ihre Gewöhnung teilen. | Vergleiche benötigen Dosis- und Kollisionskontrollen. |
| update, one_more, coverage | Eine bisher ungenutzte Aktion erhöht die Zahl verschiedener gewählter Aktionen um eins. Bei durchgehend neuen Aktionen reicht die Zahl der verfügbaren Alternativen zur Abdeckung. | Die beobachtete Wahl ist von der tatsächlichen Ausführung zu unterscheiden. |
| unseen, coverage_of_margin, novelty_margin | Bei Maximalwahl reicht strikter Vorrang aller bisher ungenutzten Aktionen zur Abdeckung einer festen endlichen Aktionsmenge. Ein Unterschied der Gewöhnung kann einen Unterschied des Rohtreibers übertreffen. | Die Besuchsmenge ist ein externer Beweisgegenstand. Das Entstehen dieses Vorrangs aus lokalen Regeln bleibt zu testen. |
| distraction, miss_bound | Ein ständig wechselnder Effekt einer einzigen Aktion lässt andere Aktionen unbesucht. Gilt dagegen in jedem Schritt die bedingte Schranke auf die Restmenge der Fälle ohne Besuch mit Faktor 1−p, bleibt nach n Schritten höchstens (1−p)ⁿ. | Die Schranke folgt aus der vorgegebenen Rekursion. Einzelhäufigkeiten belegen keine solche bedingte Mindestchance. Keine Aussagen zu Zielerreichung und Planung. |
