# STATUS — Der aktuelle Forschungsstand

Dieser Bericht dokumentiert die Grundlagenforschung bis `LR-0012` und die
referenzgestützte Entwicklungsphase bis `LR-0058`. Der ursprüngliche
Rust-Abgleich bezieht sich auf `main/NERVA/` (Git-Stand `455a1e4`).
Die neueren Versuchsberichte nennen die jeweils geprüften Versionen.

> **Lesehinweis.** „Bewiesen" bedeutet: von Lean geprüft, ohne `sorry`,
> ohne `admit`, ohne zusätzliche Axiome. „Offen" bedeutet: als offenes
> Beweisziel gekennzeichnet, nicht als widerlegt.

> **Zur Wissenskarte.** Die [aktuelle Zählung](KNOWLEDGE_MAP.md) unterscheidet
> katalogisierte Aussagen, Hilfssätze, Forschungserkenntnisse und Mechanismen.

## Vom Rezeptor zur Weiterleitung

[LR-0090-E](investigations/LR-0090-E.md) verbindet Adressabdeckung,
beobachtete Codes, Robustheit und nachgelagerte Ausgabeprofile.
Die [Wissenskarte](KNOWLEDGE_MAP.md) ordnet die Ergebnisse in
KM-1888 bis KM-1898 ein.

[LR-0090-C/D](investigations/LR-0090-C-D.md) bestimmt in zwei
reduzierten Modellen die Schwellenbedingungen für Ensembletrennung
und den Abruf bei gleicher Cue mit unterschiedlichen lokalen Zuständen.
Die [Wissenskarte](KNOWLEDGE_MAP.md) ordnet die Ergebnisse in
KM-1875 bis KM-1887 ein.

[LR-0090-B](investigations/LR-0090-B.md) zeigt, unter welchen
Rückkopplungsbedingungen die lokale Rate und die Schwelle konvergieren.
Ohne diese Bedingungen kann die Schwelle trotz Zielabweichung an einer
Grenze stehen bleiben oder zwischen zwei zulässigen Werten wechseln.
Die [Wissenskarte](KNOWLEDGE_MAP.md) ordnet die Ergebnisse in
KM-1849 bis KM-1874 ein.

[LR-0090-A](investigations/LR-0090-A.md) erweitert den Vergleich der
Antwortmengen auf neu hinzukommende und ausfallende Zellen. Ein
höherer Trennwert kann mit dem Verlust der ursprünglichen schwachen
Antwort einhergehen. Für feste Referenzen ist die Störgrenze einer
strikten Kosinuswahl im reellen Vektorraum exakt bestimmt. Die
[Wissenskarte](KNOWLEDGE_MAP.md) ordnet die Ergebnisse in
KM-1816 bis KM-1848 ein.

[LR-0088](investigations/LR-0088.md) prüft in 20 Sätzen und
[neun Beispielen](validation/CheckSensoryAdaptation.lean), welche
Darstellungen eine gemeinsame Helligkeitsänderung ausblenden.
[LR-0089](investigations/LR-0089.md) untersucht die nachfolgende
Übertragung in 47 Sätzen und [22 Beispielen](validation/CheckRelay.lean).
Gleiche Zellzahl und gleiche Ein- und Ausgangsgrade lassen verschiedene
Antworten zu. Unter vollständiger Spiegelsymmetrie vertauscht ein
Wechsel der Eingangsbank die Verläufe der beiden Zielbänke.

## Kontextabhängige Erfahrung

[LR-0087](investigations/LR-0087.md) verbindet lokale Hemmung mit
verschiedenen Zeitskalen und einer tonischen Kontextwahl. Bei
Komponenten zwischen 165 und 255 beträgt die allgemeine untere
Kosinusgrenze 187/205. Die Schwelle 0,85 reicht dann für kein zweites
Feld. [142 Sätze und 46 Modellbeispiele](validation/Conditioning.md)
sind von der Prüfung der exportierten Zählungen getrennt. Beobachtete
Verbesserungen im synthetischen Raster übertragen sich bislang nicht
zuverlässig auf die gemessenen Desktopfunktionen.

## Erfahrungsabhängige Handlungsauswahl

[LR-0086](investigations/LR-0086.md) trennt einen lokalen Zusatzstrom
von der tatsächlichen Handlung. [Formal geprüft](validation/ActionChoice.md)
ist unter anderem, dass eine Permutation der Erwartung bei vollständig
ausbleibender Aktivität den momentanen Zusatzstrom unverändert lässt.
Die räumliche Anordnung kann in dieser Probe nur bei nichtleerem Reiz
getestet werden. Die 82 Sätze enthalten auch Grenzen für geteilte
Rezeptorströme und spärliche Konnektivität.

## NDM-0 im fortgesetzten Lauf

[LR-0085](investigations/LR-0085.md) führt die Befunde zu Betrieb,
Sehen, Handlungslernen, Exploration und Erhalt über gemeinsame
Sitzungskennungen zusammen. [Mathematisch geprüft](validation/Integrated.md)
sind 18 Sätze und 14 Kleinstbeispiele. Fünf Einzelquoten von je 80 %
lassen null gemeinsame Erfolge zu. Bei bekannten Sitzungskennungen
lässt sich die Zahl gemeinsamer Erfolge über die Schnittmenge prüfen.

## Lokale Stabilisierung und Exploration

[LR-0084](investigations/LR-0084.md) trennt ausgehende und eingehende
Gewichtsbudgets, begrenzte Schwellen und die Bedingungen für einen
erhaltenen Einzelbeitrag. Die [Referenzmodelle und Prüfungen](validation/LocalDynamics.md)
untersuchen außerdem Konsolidierung, dendritische Integration, Wiederkehr,
selektive Weiterleitung, Aktionskopien und Gewöhnung. Eine begrenzte
Gewichtssumme kann mit Stille, Pendeln oder Enthemmung einhergehen.

## Verdrahtung, Überlappung und Zeitfenster

[LR-0081](investigations/LR-0081.md) untersucht Eingangsgrade und
Kontaktbudgets. [LR-0082](investigations/LR-0082.md) trennt private
Eingangsstellen, gemeinsame Anteile und Gesamtdosis.
[LR-0083](investigations/LR-0083.md) vergleicht Zeitfenster und
die Fehlerfortpflanzung in verketteten Zuordnungen. Die
[84 formalen Aussagen und Parameterrechnungen](validation/LinkStudy.md)
grenzen Kontaktmöglichkeiten, Schwellen und Ausleseerfolge voneinander ab.

## Fortgesetzter Erwerb und gleichzeitiger Abruf

[LR-0080](investigations/LR-0080.md) verknüpft Erwerb, Robustheit und
Erhalt über vier Motive. Der [Messabgleich](validation/Ladder.md) prüft
46.080 Maskenzeilen. Die formalen Gegenbeispiele erklären, warum hohe
Einzelraten und richtige Endwerte allein den gemeinsamen Abruf oder
die korrekte Verkettung zweier Schritte offenlassen.

## Ortsfeste Entwicklung und Mustertrennung

[LR-0079](investigations/LR-0079.md) untersucht Wachstum an festen
Positionen und die Trennung ähnlicher Reize. Die verstärkte laterale
Hemmung verfehlte den vorgesehenen Trenngewinn. Ein späterer
Gewichtsschutz erhöhte die Trennung, ein verlässlicher Vorteil beim
gemeinsamen Erwerb blieb offen. Die [Modellgrenzen](validation/Regulation.md)
trennen Aktivität, Identitätserhalt und nutzbare Kapazität.

## Selektivität und Kontakttausch

[LR-0078](investigations/LR-0078.md) verfolgt den ersten Verlust
einer selektiven Antwort und ihre spätere Erholung. Bildung erhöht
in beiden Serien die Mitaktivierung. Abbau führt häufiger zu Stille.
Der geprüfte Tausch verfehlt das Erwerbskriterium.
[Die mathematischen Grenzen](validation/Selectivity.md) verbinden
Impulsstärken, zeitliche Summation und Erhalt derselben Zellkennungen.

## Räumliche Entwicklung mit begrenzten lokalen Ressourcen

[LR-0077](investigations/LR-0077.md) vergleicht lokale Kontakt- und
Zeitänderungen mit einer festen Schaltung. In beiden Serien verfehlte
die kombinierte Entwicklung das gemeinsame Erwerbskriterium. Eine
[bedingte Schranke](validation/AESM.md) erklärt, warum eine neue Zelle
mit einem einzigen schwachen Startkontakt dauerhaft stumm bleiben kann.

## Zeit, Neuerwerb und räumliche Allometrie

[LR-0075](investigations/LR-0075.md) prüft zeitliche Übertragung und
Erwerb getrennt. Der frühe Zugang im 512-Zellen-Gewebe blieb aus.
Im konstruierten Vier-Zellen-Versuch stimmten die aus Endgewichten
abgeleiteten Vorhersagen für 128 neue Entscheidungen mit den Messungen
überein. [Zeitmodell und Grenzen](validation/Temporal.md).

[LR-0076](investigations/LR-0076.md) verbindet Dichte, Laufzeiten,
Kontaktbudgets und die Lösbarkeit optionaler Regionsbeziehungen.
Die distale Übertragung zeigte sowohl Stille trotz Ankünften als auch
Deckeneffekte. [Allometrie und Grenzen](validation/Allometry.md).

## Neuronale Dimensionierung und regionale Abhängigkeit

[LR-0074](investigations/LR-0074.md) verbindet formale Kapazitätsgrenzen
mit einer vorher festgelegten Zeit- und Größenprognose. Der
[Abgleich](validation/Scaling.md) ordnet die Modellannahmen und die
Grenzen der Messung jedem Satz zu.

## Sensorische Auflösung und Rückkopplung

[LR-0073](investigations/LR-0073.md) untersucht die Rekonstruktion von
Bildfolgen, lokale Selektion, die Konsolidierung in Ruhe und den Transfer
auf neue Handlungsfolgen. Der [Abgleich](validation/Perception.md)
trennt die Wirkung räumlicher Vorstruktur von lernbarer Generalisierung.

## Gemeinsame Erreichbarkeit

[LR-0061](investigations/LR-0061.md) liefert eine exakte Zerlegung des
dauerhaften Wiedererwerbs für endliche Zielmengen. Für das TAM ist
G5 genau bei Schwelle null möglich und dann mit G9 unvereinbar. Zwei
getrennte Kontakte mit lokalem Richtungsschutz erfüllen beide Ziele
im Referenzversuch. Der [Zielkatalog](GOALS.md) enthält die G8–G20-Tests
und die geprüfte Karte. Ein gemeinsamer Nachweis für das Gesamtnetz
steht aus.

## Informationsgrenzen beim Erwerb von Zeichen und Wirkungen

- [LR-0059](investigations/LR-0059.md) leitet her, wie identische Eingaben die erreichbare Trefferzahl begrenzen und welche Eingriffe verschiedene Wirkungsgesetze trennen können.
- [LR-0060](investigations/LR-0060.md) prüft den Zeitpunkt der ersten verfügbaren Unterscheidung im geschlossenen Kreis. Für die vollständige Bestimmung einer beliebigen Portpermutation müssen bei ausschließlicher Rückmeldung über die eigenen sichtbaren Wirkungen mindestens alle bis auf einen Port erprobt sein. Die gezielte Reproduktion eines einzelnen Zeichens ist eine eigene experimentelle Frage.

## Referenzgestützte Entwicklungsphase

- [LR-0013](../reference/reports/LR-0013.md) modelliert und beweist die Free-Energy-Referenz für eine feste Beobachtung.
- [LR-0014](../reference/reports/LR-0014.md) beweist bedingte Abnahme und einen Anstieg für die lokale weiche Gewichtsregel.
- [LR-0015](investigations/LR-0015.md) beweist die Gewichts- und Wartungsintervalle im kombinierten Zeitstapel einer Zelle mit Pool. Ein Paarbeitrag kann durch das gemeinsame Budget eine andere Synapse schwächen.
- [LR-0016](investigations/LR-0016.md) konstruiert eine endliche 4×8×4-Dynamik mit lokalen Gewichtsschritten und erfahrungsabhängiger Zellzuordnung.
- [LR-0017](investigations/LR-0017.md) beweist den nativen Teilreizabruf und die exakte Vorhersagepartition in der definierten Testumwelt.
- [LR-0018](investigations/LR-0018.md) zeigt Interferenz bei Überlappung. Der lokale Abgleich erhält die Teilreizabrufe der ersten beiden Paare unter beliebigen weiteren Reizen. Beim zusätzlichen Mischreiz bildet das Modell einen neuen Pfad zu einem dritten nativen Ausgang.
- [LR-0019](investigations/LR-0019.md) bestätigt im nativen synchronen Rust-Minimalmodell Spezialisierung, selektiven Abruf und Erhalt mit lokalem Abgleich und lateraler Hemmung. Die STDP-Baseline ohne diese Mechanismen verfehlt das Abrufkriterium. Die Überlappungskontrolle reproduziert die Interferenz.
- [LR-0020](investigations/LR-0020.md) bestätigt Abruf, Erhalt und weiteren Erwerb im Rust-Minimalmodell bei Spike-Versatz bis zur geprüften Fenstergrenze. Lean beweist die Äquivalenz des diskreten Lernverlaufs für vollständig erfasste Fenster.
- [LR-0021](investigations/LR-0021.md) belegt Erhalt und weiteren Erwerb unter moderater Depression und aktiver Homöostase. Starke Depression lässt Teilabrufe verstummen. Der reelle Verlust ist durch den angeforderten Lerndruck beschränkt. Ein reproduzierter Rundungsfehler bei darstellbaren Restgewichten wurde in Rust korrigiert.
- [LR-0022](investigations/LR-0022.md) bestätigt lokalen Pfaderwerb aus einem leeren Synapsengraphen und selektives Pruning. Eine stumme Afferenz erhält Nutzenevidenz, wenn sie einen falschen Teiltreffer verhindert. Der überlappende Abruf blieb damit bei allen sechs Seeds nach der Entwicklung erhalten.
- [LR-0023](investigations/LR-0023.md) vergleicht Netzgrößen bis 256 Zellen und trennt Kapazität, Erhalt und Reihenfolge der Erfahrungen mit unabhängigen mathematischen Schranken und nativen Kontrollen.
- [LR-0024](investigations/LR-0024.md) beweist strukturelle Bedingungen für gemeinsame Formation. Im nativen Versuch mit 256 Zellen bleiben 32 Paare und 31 Mischreize bei phasenweise verschachtelter Exposition nach 120 Sekunden abrufbar.
- [LR-0025](investigations/LR-0025.md) prüft Spike-gesteuerte Formation ohne reizbezogene Prüftermine. Im 256-Zellen-Netz bleiben bei getrennten Lernphasen alle 63 Muster abrufbar. Beim Wiederbesuch alter Paare zusammen mit neuen Mischreizen bleiben 32 Paare und bei längerer Probezeit 16 von 31 Mischreizen abrufbar.
- [LR-0026](investigations/LR-0026.md) beweist die lokale Graduntergrenze sechs für den eigenständigen Ausschluss von vier überlappenden Nachbarreizen. Damit erreicht das native 256-Zellen-Netz auch bei gemeinsamen Wiederbesuchen nach 120 Sekunden 32 Paare und 31 Mischreize.
- [LR-0027](investigations/LR-0027.md) prüft den Vorrang nach beobachteter Quellenzahl und Beginn der positiven Stütze. Alle 30 Läufe mit der Regel behalten den vollständigen Abruf nach 120 Sekunden. In der Kontrollgruppe überlagert der feste Rang in vier Läufen einen alten Teilreizpfad.
- [LR-0028](investigations/LR-0028.md) beginnt mit einem leeren Synapsengraphen und von Beginn an gemischten Reizen. Beide positiven Varianten lernen in allen 40 Läufen sämtliche Vollreize. Bei 256 Zellen bleiben alle 63 Ausgaben nach 120 Sekunden in beiden Zeitreihenfolgen abrufbar.
- [LR-0029](investigations/LR-0029.md) verschiebt Spike-gesteuerte Formation und Pruning aus dem Harness in die Rust-Laufzeit. In 260 gepaarten Wiederholungen bleiben Metriken, beobachtete Antworten und Topologiefingerabdrücke identisch.
- [LR-0030](investigations/LR-0030.md) lässt später bestätigte positive Nutzbarkeit lokal langsamer zerfallen. Alle 63 Vollreize im 256-Zellen-Netz bleiben nach 900 Sekunden abrufbar. Die schnelle Kontrollspur verlor bis 600 Sekunden alle 63 Antworten.
- [LR-0031](investigations/LR-0031.md) bestätigt im 256-Zellen-Netz den Erhalt aller 60 alten Zuordnungen über die 900-Sekunden-Pause und den anschließenden Erwerb dreier weiterer eindeutiger Ausgänge. Die durchgehend langsame Kontrollspur erreicht denselben Abruf. Bei spätem Einfrieren bleiben die alten Zuordnungen erhalten, und es entstehen null neue Pfade.
- [LR-0032](investigations/LR-0032.md) misst bei den geprüften Folgen einen nativen Vorhersagespike 150 μs vor dem nächsten Reiz. Einfrieren und Blockieren der Übergangsafferenzen entfernen die Frühantwort bei erhaltenem Motorabruf.
- [LR-0033](investigations/LR-0033.md) bestätigt im 40-Zellen-Netz alle sechs Vorhersagen vier Wiederholungen nach Umkehr und Rückwechsel. Bei deaktivierter Depression bleibt je Wechsel eine Vorhersage eindeutig. Alle sieben Reiz-Ausgangs-Zuordnungen bleiben in beiden Varianten erhalten.
- [LR-0034](investigations/LR-0034.md) liefert einen konstruktiven G6-Zeugen für einen ungezeigten Teilreiz. Im 256-Zellen-Netz erhält die Poolabdeckung alle 756 zeitlich variierten Abfragen im Fenster und weist pro Seed 3.906 Abfragen mit untrainierten Paaren ab.
- [LR-0035](investigations/LR-0035.md) liefert einen G7-Zeugen für disjunkte Reize. Bei 256 Zellen rufen beide beteiligten Pools pro Seed alle 992 ungezeigten Kombinationen mit exakt zwei Motorantworten ab und weisen alle 992 unvollständigen Kombinationen ab.
- [LR-0036](investigations/LR-0036.md) beweist G4 und G6 am selben reduzierten System. Im nativen Netz bis 320 Zellen treffen beide lokalen Verzögerungspfade pro Seed alle zwölf Vorhersageabfragen 75 bis 150 µs vor dem Termin des Folgereizes.
- [LR-0037](investigations/LR-0037.md) bildet die Verzögerungspfade aus lokalen Beobachtungen. Das vollständige Sensor-Motor-Modell lernt bis 1.280 Zellen vier Kontextfolgen mit zwölf neuen Kandidaten. Der direkte CPU-Vorhersagetest erreicht bei 300.000 Zellen je Seed 75.000 korrekte Antworten.
- [LR-0038](investigations/LR-0038.md) prüft Umlernen bei voller Kontaktquote. Die Regel erhält beide unveränderten Folgen und ersetzt nach drei übereinstimmenden Beobachtungen genau die zwei betroffenen langen Pfade. Nach der achten Lernrunde sind beim Wechsel und Rückwechsel alle vier Folgen wieder vorhersagbar.
- [LR-0039](investigations/LR-0039.md) beweist das Kriterium für eindeutige irredundante Abdeckung und einen G7-Zeugen für Reize mit gemeinsamer Quelle. Im 256-Zellen-Netz sind je Seed alle 80 eindeutigen Kombinationen korrekt. Alle 32 mehrdeutigen und 816 unvollständigen Abfragen bleiben ohne Motorantwort.
- [LR-0040](investigations/LR-0040.md) zeigt zwei kontextabhängige Antworten auf denselben überlappenden Dreierreiz. Bei 352 Zellen gelingen pro Validierungsseed 192 von 192 Abrufen. Nach Unterbrechung der nativen Relaisroute bleiben dieselben Abfragen stumm.
- [LR-0041](investigations/LR-0041.md) verbindet Abruf und Erwerb im laufenden Netz. Bei 352 Zellen bleiben 48 alte Pfade erhalten, 16 neue entstehen und alle 240 A-Abrufe pro Validierungsseed gelingen.
- [LR-0042](investigations/LR-0042.md) erhält die 64 belegten Verarbeitungs- und Motorplätze pro Pool. Bei 368 Zellen gelingen pro Validierungsseed 16 Wechsel und 16 Rückwechsel, 48 Pfade bleiben unverändert.
- [LR-0043](investigations/LR-0043.md) prüft 306.000 CPU-Zellen in 18.000 unabhängigen Schaltkreisen. Wechsel und Rückwechsel gelingen pro Seed in allen Schaltkreisen bei 486.000 korrekten Abfragen.
- [LR-0044](investigations/LR-0044.md) erwirbt bei 352 Zellen 32 Relaisverzögerungen aus den Nutzreizen. Bei wiederholtem Abruf mit aktiver Formation entsteht je Motiv ein kausal bestätigter Querpfad.
- [LR-0045](investigations/LR-0045.md) verhindert die doppelte Relaisbindung beim laufenden Abruf. Bei 352 Zellen gelingen pro Validierungsseed alle 96 gemeinsamen Abrufe sowie 16 Umleitungen und 16 Rückwechsel.
- [LR-0046](investigations/LR-0046.md) tauscht zwei voll belegte Relaisplätze bei gleicher Laufzeit. Bei 352 Zellen gelingen pro Validierungsseed 16 Hin- und 16 Rücktausche, 64 gemeinsame Abrufe sowie der Erhalt aller 64 Teilreizpfade.
- [LR-0047](investigations/LR-0047.md) prüft den vollständigen Zyklus dreier belegter Relais. Bei 352 Zellen gelingen pro Validierungsseed 16 Hin- und Rückrotationen mit 96 korrekten Abrufen und 48 erhaltenen Pfaden. Ein separater CPU-Ring mit 312.000 Zellen bestätigt pro Seed 24.000 Hin- und 24.000 Rückrotationen und 216.000 korrekte Nachbarempfänge.
- [LR-0048](investigations/LR-0048.md) zeigt rückgekoppeltes Umlernen bei gleichbleibender Präfixfolge auf dem Rückweg. Bei 416 Zellen gelingen pro Validierungsseed acht Rotationen je Richtung, 48 aktive Abrufe und der Erhalt aller 48 nachgelagerten Pfade. Drei gerichtete Unterbrechungen prüfen die Kausalität.
- [LR-0049](investigations/LR-0049.md) erzeugt die Bestätigung aus Rohpräfixspur und Nachbarspike. Im 400-Zellen-Netz gelingen je Validierungsseed acht Rotationen pro Richtung und 48 Abrufe. Bei einer verspäteten Brücke feuern die Marker weiter, während die Kontakt-IDs erhalten bleiben. In einem gerichteten Ring aus 300.000 Zellen übernehmen pro Seed insgesamt 20.000 Domänen die Rotation in zwei Wellen.
- [LR-0050](investigations/LR-0050.md) prüft zwei gleichzeitig widersprechende Nachbarn. Der optionale Gewichtsschutz erhält bei 375 Zellen je Validierungsseed 15 von 15 Abrufen während des Konflikts. Die bisherige Exklusivregel behält die Kontakt-IDs, während die 15 Abrufe ausbleiben. Nach neuer eindeutiger Evidenz passen sich alle fünf Empfängerdomänen erneut an.
- [LR-0051](investigations/LR-0051.md) prüft zwei kapazitätsgültige Teilzyklen, die dieselbe Freigabe beanspruchen. Das 384-Zellen-Netz erhält je Seed 96 Abrufe beim Aufschub. Nach einseitigem Widerruf wechseln in jedem der zwölf Motive genau drei Kontakte bei erhaltenem Kontaktbudget.
- [LR-0052](investigations/LR-0052.md) löst den Kapazitätskonflikt durch eine zusätzliche eindeutige Beobachtung für einen Rückweg. Bei gleichen Zählständen warten beide Zyklen. In allen vier Armen bleiben im 384-Zellen-Netz je Seed 96 aktive Abrufe und 48 nachgelagerte Pfade erhalten.
- [LR-0053](investigations/LR-0053.md) schließt den Kreis von Pixelbildern über native Motorpulse zur Flugbahn. Bei 388, 516 und 1.284 Zellen verändern die Motoraktionen nachweislich Ballkontakte. Aktive Plastizität steigert die Trefferzahl bei 516 Zellen gegenüber dem eingefrorenen Netz auf 47 statt 35 von 144, bei 47 Treffern in beiden Umweltbaselines.
- [LR-0054](investigations/LR-0054.md) trennt die Beiträge von STDP mit lokaler Utility, Homöostase und Strukturentwicklung zur Schlägerbewegung. Alle 32 gepaarten Homöostasekontraste verringern die Motoraktivität. Bei 388 Zellen erhöht Regulation im Kern die Bewegungen von 202 auf 940 und die Treffer von 21 auf 24 von 64, gleichauf mit Stillhalten.
- [LR-0055](investigations/LR-0055.md) lernt aus gerenderten Bildern zwei Vorhersagen beim selben aktuellen Bild. Je Validierungsseed führen zwölf native Frühspikes mit einem festen A/D-Prüfcontroller zu zwölf abgefangenen Bällen.
- [LR-0056](investigations/LR-0056.md) verbindet die Bildvorhersage mit lokal gelernten A/D-Pfaden. Das Netz fängt je Validierungsseed alle zwölf geprüften Bälle mit normaler, vertauschter und während des Lernens geänderter Steuerung ab.
- [LR-0057](investigations/LR-0057.md) nutzt jedes aktuelle Bild für die nächste Bewegung. Das native Netz fängt 91 von 120 Bällen und wechselt nach jedem geprüften seitlichen Abprall die Richtung. Ein Treffer gelingt bei einem der 24 Abpraller.
- [LR-0058](investigations/LR-0058.md) lernt aus Bildfolgen den späteren Kontaktbereich. Mit nativer Vorhersage und einer Spur über ein Bildintervall fängt der Schläger 106 von 120 Bällen ab. Bei Abprallern sind es 15 statt 3 von 24 im gepaarten reaktiven Versuch.
- Der [räumliche CPU-Lasttest](RESSOURCEN.md#räumliche-cpu-netze-bis-300000-zellen) verarbeitet mit 300.000 Zellen und aktiver Strukturentwicklung in beiden optimierten Läufen 11.676.484 Ereignisse. Der Wechselversuch für gelernte Vorhersagen läuft in einer kleineren Topologie.

## 1. Bewiesene Eigenschaften

### 1.1 Rahmen (`Research.Framework`, `LR-0001`)

| Satz | Inhalt |
|---|---|
| `abs_sub_le_sum` | `|a − b| ≤ |a| + |b|` — die Kopplung von Differenzen und Einzelgrenzen |
| `reachable_advance` | jeder von einem erreichbaren Zustand aus lokal erreichbare Zustand ist global erreichbar |
| `run_append` | `run (e₁ ++ e₂)` ist der Zustand nach `e₁`, fortgesetzt mit `e₂` |

Die letzte Zeile ist die formale Grundlage der gesamten Meilensteinformulierung:
„A **und danach** B" ist wörtlich die Zustandsfortsetzung, nicht zwei
unabhängige Läufe.

### 1.2 Notwendige Bedingungen (`Research.Necessary`, `LR-0004`)

| Satz | Aussage |
|---|---|
| `G0_G1_gap_le` | G0 ∧ G1 ⇒ `gap ≤ 2·B` |
| `G0_G2_gap_le` | G0 ∧ G2 ⇒ `d ≤ 2·B` |
| `G0_G5_gap_le` | G0 ∧ G5 ⇒ `gap ≤ 2·B` |
| `G0_local_update_bound` | G0 ⇒ ein lokaler Schritt ändert einen Kanal höchstens um `2·B` |
| `G0_local_readout_bound` | G0 ⇒ ein lokaler Schritt ändert die Ausgabe höchstens um `2·B` |
| `G4_reading_bound` | G0 ∧ G4 ⇒ `|reading next| ≤ B + err` |
| `G2_requires_reachable_change` | G2 ⇒ ein erreichter Zustand weicht vom Anfang ab |
| `Locality_no_cross_talk` | Lokalität ⇒ keine Kanalkreuzrede |
| `Locality_update_determined` | Lokalität ⇒ die Kanalaktualisierung ist vollständig bestimmt |
| `constant_response_no_G1` | konstante Antwort ⇒ kein G1 |
| `frozen_memory_no_G2` | eingefrorenes Gedächtnis ⇒ kein G2 |

### 1.3 Abhängigkeiten (`Research.Dependencies`, `LR-0006`)

Bei den Grundzielen gelten G5 ⇒ G2 sowie G3, G4, G5, G6 und G7 jeweils
⇒ G1. G3 belegt nur eine Kanaländerung. [LR-0061](investigations/LR-0061.md)
ergänzt Gegenbeispiele und die semantische Prüfung aller 14 Kanten.

### 1.4 Der erste Meilenstein (`Research.Model.TwoAssociation`, `LR-0005`)

Für das Modell `Research.Tam` (zwei Kanäle, zwei Reizklassen, ein
Gewichtspaar) ist bewiesen:

| Satz | Inhalt |
|---|---|
| `milestone_two_association` | `Acquisition(A) ∧ Acquisition(B) ∧ Retention(A after B) ∧ Selectivity ∧ Stability ∧ Locality` für alle zulässigen Parameter mit `rho · peak ≥ theta` |
| `milestone_concrete` | dasselbe für ein konkret angegebenes Parameterset |
| `run_ab_wA_lt` | **Gegenrichtung**: wenn `rho · peak < theta`, wird der zuerst gelernte Kanal beim Erwerb der zweiten Erfahrung *nicht* aufrechterhalten |
| `tam_locality` | die Lernregel ist lokal: eine Funktion `f` für alle Kanäle |

Die Aussage `run_ab_wA_lt` ist das erste **quantitative** Ergebnis des
Forschungsbereichs: die Erhaltung des zuerst gelernten Gedächtnisses ist an
eine explizite Bedingung der Reizstärke gekoppelt, nicht an „die Regel ist
vernünftig".

### 1.5 Übertragung auf die weiche Landung (`Research.Model.SoftLanding`, `LR-0008`)

Das TAM-Modell benutzt einen *harten* Klemm-Schritt. Die produktive Bibliothek
verwendet dagegen `NERVA.softUpdate`. Bewiesen ist:

| Satz | Inhalt |
|---|---|
| `softUpdate_up` / `softUpdate_down` | Vorzeichenrichtung der weichen Landung |
| `softUpdate_progress` | der Schritt bewegt das Gewicht in Richtung des Ziels |
| `softUpdate_mono` | Monotonie in der Lernrate |
| `softUpdate_lt_max` | die obere Schranke wird **nie** erreicht (im Gegensatz zum Klemm-Schritt) |
| `softBounds` / `advanceSoft_bounds` | die Schranken bleiben unter jedem Schritt erhalten |
| `soft_stability` | G0 gilt für das weich gelandete System |
| `soft_milestone` | der **gesamte Meilenstein** gilt auch mit der weichen Landung, unter derselben Einzelannahme `rho · peak ≥ theta` |
| `soft_locality` | Lokalität gilt auch für die weiche Landung |

`soft_milestone` ist das zentrale Ergebnis: der Meilenstein ist **nicht** ein
Artefakt des vereinfachten Klemm-Modells.

### 1.6 Brücke zur Bibliothek (`Research.NERVALink`, `LR-0009`)

| Satz | Inhalt |
|---|---|
| `decayFactor_range` | `decayFactor` liegt in `(0, 1]` |
| `decayFactor_mono` | `decayFactor` ist monoton in der verstrichenen Zeit |
| `decayFactor_half` | `decayFactor 1 (1 / log 2) = 1/2` — die Halbwertszeit ist exakt eine Mikrosekunde bei `τ = 1/log 2` |
| `hard_clamp_quantizes` | der Klemm-Schritt rundet auf die Schranken |
| `soft_landing_distinguishes` | die weiche Landung unterscheidet zwei verschiedene Lerndrücke |
| `soft_landing_never_reaches_bound` | die weiche Landung erreicht die Schranke nie |
| `soft_landing_preserves_bounds` | die Schranken bleiben erhalten |
| `soft_landing_no_drive` | ohne Lerndruck findet keine Bewegung statt |

### 1.7 Sequenzieller Erwerb und gemeinsamer Abruf (`Research.Model.Sequential`, `LR-0010`)

| Satz | Inhalt |
|---|---|
| `run_ab_wB_ge` | die zweite Assoziation wird **innerhalb** der gemeinsamen Historie `run ([.a] ++ [.b])` erworben — **ohne** die Annahme `rho · peak ≥ theta` |
| `milestone_joint` | beide Assoziationen stammen aus **einer** Lernhistorie, der erste Inhalt überlebt (relative Toleranz `ε`), beide Inhalte sind am Ende **gleichzeitig** abrufbar |
| `milestone_joint_superposition` | der Abruf der Kombination liefert die Summe der Einzelinhalte |
| `milestone_joint_retrieval_separable` | der Abruf eines Inhalts ist *exakt* der Inhalt seines Kanals |
| `milestone_joint_concrete` | derselbe Nachweis für ein konkretes Parameterset mit **skalenrelativer** Schwelle (`ε = 1/2` der Spuramplitude) |

Neu definiert in `Research.Goals`: `Research.ScaleRelative`,
`Research.JointAcquisition`, `Research.RetrievalSeparable`.

Der bisherige Satz `milestone_two_association` beweist den Erwerb von A und von
B aus **jeweils eigenen** Läufen. `milestone_joint` beweist die *gemeinsame*
Historie und den *gemeinsamen* Abruf — das war die offene Lücke „unvollständiger
A/B-Nachweis" der Prüfung.

### 1.8 Der Erhaltungshorizont (`Research.Model.Horizon`, `LR-0011`)

| Satz | Inhalt |
|---|---|
| `exists_n_trace_below` | die präsynaptische Spur fällt zwangsläufig unter die Depressionsschwelle (`0 < rho < 1`, `theta > 0`) |
| `retention_horizon` | der Retention-Horizont ist **endlich** |
| `abSeq_pressure_le` | der Lerndruck auf A ist nach unten beschränkt durch `− eta·d·theta/2` |
| `abSeq_wA_bound` | der Inhalt fällt **linear**: `wA(N+m) ≤ max 0 (wA(N) − m·eta·d·theta/2)` |
| `abSeq_wA_zero` | der Inhalt von A erreicht **exakt Null** |
| `tam_no_durable_retention_A` | **Unmöglichkeitssatz**: dauerhafte Erhaltung von A ist im TAM ausgeschlossen (`Research.Tam.NoDurableRetention`) |

Das ist die Antwort auf die Beanstandung „Langzeitgedächtnis": die Erhaltung
über *einen* B-Schritt (`LR-0005`) ist keine dauerhafte Speicherung.

### 1.9 Die Kopplung der Lernkanäle (`Research.Model.Coupling`, `LR-0012`)

| Satz | Inhalt |
|---|---|
| `drive_mono_wB` / `drive_strict_wB` | der postsynaptische Antrieb ist (streng) monoton in `wB` |
| `delta_mono_wB` / `delta_strict_wB` | der Lerndruck folgt der Richtung des Antriebs |
| `updateA_mono` / `updateA_strict` | die begrenzte Aktualisierung ist monoton — streng, solange keine Sättigung eintritt |
| `milestone_delta_a` | quantitativ: ein um `1` größeres `wB` erhöht den Lerndruck von A um `1/4` |
| `milestone_update_coupled` | **Gegenbeispiel**: die Aktualisierung von A hängt von `wB` ab |
| `milestone_channel_dependent` | das TAM erfüllt `Research.ChannelIndependence` **nicht** |
| `locality_not_sufficient` | **`Locality` (SPEC R5) ist nicht hinreichend** für Kanalunabhängigkeit |

Neu definiert: `Research.ChannelIndependence` (in `Research.Goals`),
`Research.Tam.UpdateCoupled`, `Research.Tam.State.updateA`,
`Research.Tam.State.updateB`.

## 2. Widerlegte Hypothesen

Widerlegt heißt: es existiert ein formalisiertes Gegenbeispiel.

| ID | Hypothese | Widerlegung |
|---|---|---|
| H-1 | „Jedes System ist stabil." | `growingSystem` — unbeschränktes Wachstum, G0 verletzt (`Research.Counterexamples`) |
| H-2 | „Jedes System hat irgendein Gedächtnis." | `frozen_memory_no_G2` — eingefrorenes Gedächtnis; `brittleSystem` — Änderung wird sofort zurückgenommen |
| H-3 | „Jedes System hat irgendeine Repräsentation." | `rigidSystem` — starr, G1 verletzt; `constant_response_no_G1` — konstante Antwort |
| H-4 | „Zwei Kanäle mit großem Gedächtniswert sind bereits selektiv." | `uniform_update_no_selectivity` — ein einziger skalarer Wert erfüllt die naive Fassung von `Selectivity`, nicht aber die verschärfte |
| H-5 | „Der Klemm-Schritt kann die obere Schranke erreichen." | `soft_landing_never_reaches_bound` — im Gegenteil: die weiche Landung erreicht sie *nie* |
| H-6 | „Retention ist eine Eigenschaft des Prinzips." | `run_ab_wA_lt` — Retention hängt an `rho · peak ≥ theta` und ist damit **bedingt**, nicht universell |
| H-7 | „Erhaltung über einen Schritt ist dauerhafte Speicherung." | `tam_no_durable_retention_A` — bei `theta > 0` fällt der Inhalt von A nach endlich vielen Schritten **exakt auf Null** (`LR-0011`) |
| H-8 | „Lokalität impliziert, dass die Lernkanäle unabhängig sind." | `locality_not_sufficient` — das TAM erfüllt `Locality` und verletzt dennoch `ChannelIndependence` (`LR-0012`) |

## 3. Offene Beweisziele

| ID | Ziel | Bezug | Zuständige Untersuchung |
|---|---|---|---|
| P-1 | Stabile Trennung nach Einübung im nativen Netz | G1 | `LR-0007` |
| P-2 | Quantitative Mindestwerte für `gap`/`d`/`err` an eine Referenzskala binden | G1–G7 | `LR-0007` |
| P-3 | `Selectivity` ohne die `sep`-Klauseln — reicht der Kreuzrede-Ausschluss? | G3 | `LR-0006` |
| P-4 | Kontextabhängige Vorhersage bei längeren Folgen und mehreren aufeinanderfolgenden Kontextwechseln | G4 | [LR-0038](investigations/LR-0038.md) |
| P-5 | G6 für mehrdeutige Teilreize mit unterscheidbarem Kontext | G6 | [LR-0034](investigations/LR-0034.md) |
| P-6 | Längere Präfixe, konkurrierende Zyklen mit mehreren gemeinsamen Freigaben und Erhalt des Abrufs bei langem Aufschub | G5, G7 | [LR-0052](investigations/LR-0052.md), [LR-0047](investigations/LR-0047.md) |
| P-7 | Kopplung G4 ∧ G6 bei neuen Reizfamilien und flexiblen Abständen | G4, G6 | [LR-0036](investigations/LR-0036.md) |
| P-8 | Konvergenz statt nur Stabilität: strebt das System unter wiederholter Reizung einen Fixpunkt an? | G0 | `ROADMAP.md` M1 |
| P-9 | Strukturelle Anpassung (R7) formal abbilden: Kanalentstehung/-entfernung | alle | `ROADMAP.md` M3 |
| P-10 | Welche unregelmäßigen Abstände erlauben dauerhaften Erhalt? Der strikte Wechsel hält beide Erwerbsmargen genau für θ ≤ ρ · peak. | G2 | [LR-0011](investigations/LR-0011.md) (O-1), [LR-0061](investigations/LR-0061.md) |
| P-11 | Gilt `ChannelIndependence` für die weiche Landung? | G3, G5 | `LR-0012` (O-1) |
| P-12 | Erreichbarkeit von `ChannelIndependence` für ein lokal lernendes System — existiert überhaupt eine Regel, die sie erfüllt? | G3, G5 | `ROADMAP.md` M3 |

## 4. Aktuelle Engpässe

1. **Messskalen.** Die Schwellen müssen vor dem Versuch an messbare
   Größen gebunden werden. [LR-0007](investigations/LR-0007.md) gibt
   die Fehlerschranke für zwei getrennte Antworten an.
2. **Skalierung in der gemeinsamen Aufgabe.** [LR-0061](investigations/LR-0061.md)
   gibt Schranken für Kapazität und Reichweite. Welche davon den
   gleichzeitigen Erwerb auf konkreten Netzen begrenzen, bleibt offen.
3. **Strukturelle Dynamik.** Im gemeinsamen Erwerbsversuch ist zu
   klären, wie Wachstum und Pruning den Erhalt der Antwort beeinflussen.
4. **Wechselwirkungen.** [LR-0015](investigations/LR-0015.md) und
   [LR-0061](investigations/LR-0061.md) behandeln ausgewählte Regelpaare.
   Die gleichzeitige Wirkung aller Mechanismen bleibt offen.
5. **Zuordnung.** Die Kontakte im Revisionsbeispiel sind getrennt
   adressierbar. Der Übergang von der lokalen Rekrutierung zur stabilen,
   revidierbaren Zuordnung muss im selben Modell gezeigt werden.
6. **Kopplung.** Das TAM verletzt `ChannelIndependence` (LR-0012).
   Getrennte Eingänge schließen indirekte Kopplung über einen gemeinsamen
   Antrieb nicht aus.

### 4.7 Die Leiter zur Erreichbarkeit

Aus der Prüfung des ersten Meilensteins hat sich eine **Leiter** ergeben, die
den Abstand zwischen dem mathematischen Grundlagenmodell und dem eigentlichen
Ziel von NERVA beschreibt:

| Stufe | Inhalt | Stand |
|---|---|---|
| 01 | zwei vorgegebene Gedächtniskanäle | erreicht (`Research.Model.TwoAssociation`) |
| 02 | vollständiger sequenzieller A/B-Nachweis | **erreicht** (`Research.Model.Sequential`) |
| 03 | unabhängige Reize mit überlappenden Eingängen | teilweise — die Unabhängigkeit der *Lernprozesse* ist widerlegt (`Research.Model.Coupling`) |
| 04 | **emergente** Gedächtniszuordnung | im 4×8×4-Minimalmodell bewiesen ([LR-0016](investigations/LR-0016.md)) |
| 05 | strukturelle Plastizität und Interferenz | Moderates LTD im Minimalnetz, aktives Pruning und wechselnde Umlaufreihenfolgen bis 256 Zellen geprüft. Lokal bestätigte Nutzbarkeit erhält den Abruf über eine 900-Sekunden-Pause ([LR-0021](investigations/LR-0021.md), [LR-0030](investigations/LR-0030.md)). |
| 06 | Übertragung auf das Rust-Netzwerk | Nativer Strukturcontroller und später Erwerb dreier Reize nach 900 Sekunden bis 256 Zellen reproduziert ([LR-0029](investigations/LR-0029.md), [LR-0031](investigations/LR-0031.md)). Weitere Lernzyklen und andere Reizfamilien bleiben offen. |

Stufe 03 hat eine **negative** Antwort in der Kanalfrage erhalten: getrennte
Kanäle sind nicht automatisch unabhängige Lernprozesse. Das ist eine
Vorklärung, kein Rückschritt — die Anforderung lautet jetzt präzise
(`Research.ChannelIndependence`), und der Weg zu ihrer Erfüllung ist
*eingegrenzt* (Kandidat M-9). Das spätere Minimalmodell der Stufe 04
erwirbt die Reizzuordnung aus lokalen Ankünften auf anfangs stummen Pfaden.

## 5. Laufende Untersuchungen

| ID | Thema | Zustand |
|---|---|---|
| `LR-0007` | stärkere Form von G1, Schwellenbindung | Verhältnis bewiesen, Messskala offen |
| [`LR-0034`](investigations/LR-0034.md), [`LR-0036`](investigations/LR-0036.md), [`LR-0039`](investigations/LR-0039.md), [`LR-0040`](investigations/LR-0040.md), [`LR-0041`](investigations/LR-0041.md), [`LR-0042`](investigations/LR-0042.md) | Erreichbarkeit G4/G6/G7 | G6-Teilreizzeuge, G4 ∧ G6 für kontextabhängige Vorhersage und G7 für eindeutig abdeckbare überlappende Reize. LR-0040 belegt die kontextabhängige Auswahl zwischen Zerlegungen im eingefrorenen Zustand. LR-0041 bestätigt den Abruf während des Erwerbs. LR-0042 zeigt reversiblen Austausch einer Quelle bei vollem Pool. Längere Kontextfamilien bleiben offen. |
| — | strukturelle Dynamik | nicht begonnen |
| [LR-0016](investigations/LR-0016.md) | Emergenz der Kanalzuordnung (P-12, `LR-0012` O-3) | für disjunkte Reizpaare im Minimalmodell bewiesen |

## 6. Relevante Erkenntnisse

Die folgenden Erkenntnisse sind der eigentliche Ertrag; sie sind in
[`findings/`](findings/) mit eigenen IDs `F-##` dokumentiert.

| ID | Erkenntnis | Begründung |
|---|---|---|
| F-1 | Der Rahmen selbst erzwingt R1–R4, R6, R8 | `advance` hat keinen Platz für eine externe Bewertung |
| F-2 | Retention ist **bedingt**, nicht universell | `run_ab_wA_lt` / `run_ab_wA_ge` |
| F-3 | Die harte Klemmung ist ein Artefakt; die weiche Landung trägt denselben Meilenstein | `soft_milestone` |
| F-4 | Die obere Schranke ist bei weicher Landung unerreichbar — Spielraum für strukturelle Plastizität | `softUpdate_lt_max` |
| F-5 | „Zwei große Kanäle" ist keine Assoziation | `uniform_update_no_selectivity` |
| F-6 | Stabilität ist global, aber *lokal prüfbar* | `G0_local_update_bound` |
| F-7 | Vorhersage setzt beschränkte Reizmessungen voraus | `G4_reading_bound` |
| F-8 | Lokalität impliziert die Abwesenheit *direkter* Kreuzrede (durch `LR-0012` korrigiert: indirekte Kopplung über `post` ist möglich) | `Locality_no_cross_talk`, `locality_not_sufficient` |
| F-9 | Der zweite Erwerb profitiert von der Kopplung, der erste leidet darunter | `run_ab_wB_ge` |
| F-10 | Erhaltung über einen Schritt ist **keine** dauerhafte Speicherung | `tam_no_durable_retention_A` |
| F-11 | Lokalität impliziert **keine** Unabhängigkeit der Lernkanäle | `locality_not_sufficient` |

## 7. Übereinstimmung zwischen Lean und Rust

Der Abgleich ist ausführlich in [`validation/`](validation/) dokumentiert.
Kurzfassung:

| Mechanismus | Rust-Ort | Lean | Übereinstimmung |
|---|---|---|---|
| weiche Landung | `learning/bounds.rs` | `NERVA.softUpdate`, `Research.NERVALink` | **inhaltlich gleich**; `soft_landing_preserves_bounds`, `soft_landing_never_reaches_bound` |
| glattes Homöostase-Gate | `homeostasis.rs` | `NERVA.softUpdate` (verwandte Form) | **inhaltlich gleich** |
| effektives Budget / keine Revitalisierung | `competition.rs` | `Research.NERVALink.soft_landing_no_drive` | **inhaltlich gleich** |
| maskierter STDP-Kern | `pair_stdp.rs` | `NERVA.windowMaskReal` | **inhaltlich gleich** |
| Dämpfung | `decay.rs` | `NERVA.decayFactor` | **inhaltlich gleich**; `decayFactor_range`, `decayFactor_mono` |
| Gewichtsschranken | `learning/bounds.rs` | `NERVA.WeightBounds` | **inhaltlich gleich** |

**Wichtige Einschränkungen.**

* Ein Lean-Beweis gilt zunächst **ausschließlich** für das formalisierte
  Modell. Das TAM-Modell ist eine *Abstraktion* der Bibliothek, keine
  Identität mit ihr.
* Numerische Abweichungen: Rust rechnet in `f32`, die Beweise in `ℝ`. Die
  Quantisierung und die Endlichkeit der Mantisse sind **nicht** formalisiert.
* Wechselwirkungen: die Bibliothek kombiniert mehrere Regeln. Die Beweise
  betrachten jeweils eine Regel isoliert.
* Die harte Klemmung des TAM-Modells ist in der Produktivbibliothek gerade
  *nicht* verwendet (dort gilt die weiche Landung) — die Übertragung ist in
  `LR-0008` formal hergestellt, aber nur für das *Modell*, nicht für die
  vollständige Bibliothek.

**Konsequenz:** Aus den bisherigen Ergebnissen folgt **keine** Änderung an der
produktiven Rust-Bibliothek. Änderungen erfordern zusätzlich experimentelle
Nachweise (`ROADMAP.md` M3) und eine dokumentierte Abweichungsanalyse.

## 8. Zusammenfassung

* **Bewiesen:** 11 Fachmodule mit 183 Sätzen und 76 Definitionen, kein `sorry`, kein `admit`, keine
  zusätzlichen Axiome; ein vollständig bewiesener erster Meilenstein — sowohl
  mit Klemm-Schritt als auch mit der weichen Landung der Produktivbibliothek —
  und in der verschärften Fassung *einer* Lernhistorie mit gemeinsamem Abruf.
  In der Wissenskarte sind das 104 katalogisierte Aussagen in neun Kategorien:
  21 DEF, 9 ASM, 28 LAW, 14 NEC, 5 SUF, 14 IMP, 9 MEC, 4 HYP — verteilt auf
  sechs Ebenen (9 / 18 / 23 / 30 / 11 / 13).
* **Widerlegt:** acht Hypothesen durch formale Gegenbeispiele.
* **Offen:** zwölf Beweisziele, davon vier mit verantwortlicher Untersuchung.
* **Engpässe:** ein Kanalmodell, vorgegebene Kanalzuordnung, gekoppelte
  Lernkanäle, keine dauerhafte Erhaltung, keine strukturelle Dynamik,
  keine Wechselwirkungsanalyse der Bibliotheksregeln. Die *freien Schwellen*
  sind für den Meilenstein durch `ScaleRelative` entschärft; für G6 bleiben
  sie die entscheidende offene Frage.
* **Übereinstimmung Lean ↔ Rust:** in den geprüften Punkten inhaltlich gleich;
  die oben genannten Einschränkungen bleiben bestehen.

## 9. Automatisierte Prüfung

Der Zustand dieses Dokuments ist reproduzierbar überprüfbar:

```bash
cd NERVA_lean && ./check.sh
```

| # | Prüfung | Ergebnis |
|---|---|---|
| 1 | `lake build` (alle Module) | erfolgreich |
| 2 | `lake build NERVA` (Bibliotheksverifikation unbeschädigt) | erfolgreich |
| 3 | `lake build Research` (Forschungsbereich übersetzt) | erfolgreich |
| 4 | kein `sorry`, kein `admit` in `NERVA/` und `research/lean/` | erfüllt |
| 5 | keine zusätzlich deklarierten Axiome | erfüllt |
| 6 | alle zitierten Lean-Namen auflösbar | erfüllt |
| 7 | alle internen Dokumentverweise gültig | erfüllt |
| 8 | die Wissenskarte stimmt mit dem Katalog und den Lean-Quellen überein | erfüllt |

> **Zählweise.** „Sätze" sind `theorem`/`lemma`-Deklarationen ohne vorangestelltes
> Attribut, „Definitionen" sind `def`/`abbrev`/`structure`/`inductive`. Die
> Zahlen werden mit [`validation/`](validation/) reproduzierbar gehalten.

Die Prüfungen 6 und 7 laufen über `research/validation/check_names.py` und
`research/validation/check_links.py`. Sie sichern die in SPEC §9 geforderte
eindeutige Verknüpfung von Beweisen und Erkenntnissen: ein Zitat, das auf
keinen Lean-Satz zeigt, wäre ein toter Verweis.

Prüfung 8 läuft über `research/validation/check_catalog.py`. Sie rechnet die
Satzzahlen je Modul aus den Lean-Quellen nach und vergleicht sie mit dem
Katalog — die Karte kann deshalb nicht veralten, ohne dass die Prüfung
fehlschlägt.
