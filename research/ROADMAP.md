# ROADMAP — Priorisierte Forschungsaufgaben

Der Roadmap folgt die Methodik des [`SPEC.md`](SPEC.md) §6: Rückwärts vom
Sollzustand zur notwendigen Bedingung, vorwärts von der Regel zur
Systemeigenschaft, und dann der Abgleich. Jede Aufgabe nennt ihre
Abhängigkeiten, die betroffenen Sollzustände und ihr Ergebnisformat.

Die Reihenfolge ist nach **Erkenntnisgewinn** sortiert, nicht nach
Bequemlichkeit: Was formal nichts beiträgt, kommt nach hinten.

Der jeweils erreichte Erkenntnisstand steht in der
[`KNOWLEDGE_MAP.md`](KNOWLEDGE_MAP.md) (§5 die Aussagen, §6 die Ketten, §7
die Lücken); dieser Roadmap nennt nur die Aufgaben.

> **Lesehinweis zu Modulnamen.** Modulnamen, die in dieser Roadmap als
> *Ergebnis* einer noch offenen Aufgabe genannt werden (etwa
> `Research.Model.Convergence`,
> `Research.Interactions`), sind **geplante**
> Module. Sie existieren noch nicht und lassen sich entsprechend noch nicht
> mit `#check` auflösen. Die Liste der tatsächlich vorhandenen Module steht
> in [`README.md`](README.md) → „Die Lean-Module".

## Wahrnehmung und Kontext

Der [Versuchsplan in NERVA_Modell](https://github.com/SirGator/NERVA_Modell/blob/main/research/PERCEPTION_ROADMAP.md)
legt die Vergleiche und Entscheidungskriterien fest. Hier stehen die
mathematischen Folgefragen. Die verlinkten Beweise gelten jeweils
unter den Annahmen ihrer bisherigen Modelle.

**Bewiesen in [LR-0089](investigations/LR-0089.md).** Gleiche Zellzahl
und gleiche Ein- und Ausgangsgrade garantieren keine gleiche
Reiztrennung. Bei vollständiger Spiegelsymmetrie vertauscht ein Wechsel
des Eingangs die beiden Bankverläufe. Eine korrekte Rangfolge allein
garantiert keine Trennung an einer gemeinsamen Schwelle.

**Gemessen in LR-0089.** Im Hauptversuch erreichte der direkte Weg
je 144/144 Treffer, der Relay-Weg 36/144 im Raster und 42/144 auf
Debian-Bildern. Die gesonderte Prüfung mit Kontaktfaktor 1,5 ergab
gleiche Trefferzahlen und bei schwachen Reizen weniger Spikes in
der beobachteten Bank. Die Gesamtaktivität blieb beim Banktausch gleich.

| Geplante Reihe | Offene mathematische Frage |
|---|---|
| [LR-0090-A · Laterale Hemmung](investigations/LR-0090-A.md) | Die neue Trennbedingung erfasst auch zusätzliche Rekrutierung. Wann erzeugt das rückgekoppelte Gewebe selbst eine Hemmung, die Konkurrenz reduziert und die schwache Antwort auch bei neuen Darstellungen erhält? |
| [LR-0090-B · Lokale Aktivitätsregulation](investigations/LR-0090-B.md) | Unter welchen Reizfolgen erfüllt das Gewebe die Bedingungen für stabile negative Rückkopplung? Bleiben seltene Signale bei veränderter Konkurrenz und nach Ruhe erreichbar? |
| [LR-0090-C · Neuronale Spezialisierung](investigations/LR-0090-C-D.md#lr-0090-c--trennung-mit-konstantem-kontaktbudget) | Welche lokalen Regeln erzeugen [unterschiedliche Präferenzen](lean/Research/Perception/FunctionalSpecialization.lean), die bei Störung und neuen Reizen an denselben Zellen erhalten bleiben? |
| [LR-0090-D · Kontextabhängige Gedächtnisbildung](investigations/LR-0090-C-D.md#lr-0090-d--lokaler-kontext-und-abruf) | Wie können überlappende Muster getrennte Spuren bilden und nach Umlernen wieder abrufen, wenn die [Schlüssel für den Zugriff](lean/Research/Conditioning/Context.lean) selbst veränderlich sind? |
| [LR-0090-E · Sensorische Kapazität](investigations/LR-0090-E.md) | Wie viele der adressierten Unterschiede erreichen unter verändertem Zell- und Kontaktbudget die beobachteten Antworten und bleiben für nachgelagerte Aufgaben nutzbar? |
| [LR-0090-F · Zeitliche Integration](investigations/LR-0090-F.md) | Welche zeitlichen Unterschiede bleiben bei veränderten Integrationszeiten und Ankunftsabständen bis zur nachgelagerten Schwelle erhalten? |
| [LR-0090-G · Adaptive Laufzeiten](investigations/LR-0090-G.md) | Welche lokalen Beobachtungen brechen die Symmetrie gleicher Laufzeiten, und wann liefert der erworbene Abstand bei gleichem Kontaktbudget einen Vorteil gegenüber fester Variation? |
| [LR-0090-H · Aktionskopie](investigations/LR-0090-H.md) | Unter welchen Paarabständen und lokalen Gewichtsbudgets übertragen sich die Vorhersagen des additiven Modells auf native Wirkungsspikes vor der Rückmeldung? Welche Unterschiede bleiben bei gleich häufigen Wirkungen mit zeitlich gepaarten Ankünften? |
| LR-0091 · Selbst entwickelte Verschaltung | Welche lokalen Umbauten erhalten bei [festen Zellorten](investigations/LR-0079.md) und gleichem Ressourcenbudget alte Übertragungswege und eröffnen neue? |
| LR-0092 · Bedingte Skalierung | Wie verändert sich die [Menge zulässiger Konfigurationen](lean/Research/Scaling/Feasibility.lean) mit Auflösung, Grad und regionaler Masse? Vorhersagen für zurückgehaltene Größen und Reizfamilien brauchen einen empirischen Test. |
| LR-0093 · Baby-1 | Welche Bedingungen sichern Stabilität, Exploration, Erhalt und Umlernen [im selben fortgesetzten Verlauf](lean/Research/Integrated/Joint.lean)? Der [motorische Zeitvergleich](investigations/Baby1MotorRace.md) verbindet Laufzeit und beobachteten Vorlauf vor dem Quorum. Anschließend ist zu prüfen, ob eine stärkere Konkurrenz schwache, wirksame Motorgruppen im geschlossenen Lauf erhält. |

## Folgefragen aus den Zeit- und Raumversuchen

1. **Koinzidenz im durchgehenden Gewebe (G1–G5).** Nach
   [LR-0075](investigations/LR-0075.md) bei gleichem Kontaktbudget und
   gleicher Dosis die Verteilung der Ankunftszeiten und Ladungen messen.
   Bei gepaarten Eingriffen nur die Laufzeiten permutieren. Zuerst
   Zugang, dann Neuerwerb und Erhalt je Fall ausweisen. Getrennt prüfen,
   ob ein Zeitfenster auch bei gemeinsam genutzten Kontakten bestehen bleibt.
2. **Laufzeit und Integration (G0, G1, G4).** Nach
   [LR-0076](investigations/LR-0076.md) dieselben Spikefolgen bei 12 und
   24 ms auswerten. Bei festen und mitwachsenden Distanzen den Anteil
   erstmaliger distaler Entladungen messen. Geänderte Sperrwirkung und
   reine Auslesefrist getrennt berichten.
3. **Regionsbeziehungen (G0).** Vor einer optionalen Steuerung die
   gemeinsame Zulässigkeit mehrerer normierter Gleichungen mit
   ganzzahligen Budgets und gerundeten Größen untersuchen. Für jede
   Iteration die Stabilität eigens prüfen.

## Meilensteine

| Meilenstein | Inhalt | Zielzustand |
|---|---|---|
| **M0** | Rahmen, Sollzustände, notwendige Bedingungen, erster Meilenstein | **abgeschlossen** |
| **M1** | Schwellen, Konvergenz, Struktur der Annahmen | in Arbeit (M1.1–M1.3 abgeschlossen) |
| **M1.5** | Kanalentkopplung, Erhaltungshorizont, Sequenznachweis | **abgeschlossen** |
| **M2** | Erreichbarkeit G4, G6, G7 | Existenzfälle und Kopplung G4 ∧ G6 konstruiert |
| **M3** | Mechanismeninteraktionen, strukturelle Dynamik, Lean↔Rust-Abgleich | offen |
| **M4** | Übertragung auf NERVA mit experimenteller Validierung | offen |

### Gemeinsame Erreichbarkeit

[LR-0061](investigations/LR-0061.md) liefert Kriterien für endliche
Zielmengen, Unmöglichkeitsbeweise und ein revidierbares Kontaktpaar.
Als Nächstes sollen dieselben Proben im selben Netz die alte Antwort, den
Neuerwerb und die Korrektur gemeinsam prüfen. Die getrennte Variation von
Eingangsgrad, Zellzahl und Zeit soll die formalen Grenzen testen.

### Stand der abgeschlossenen Untersuchungen

| Untersuchung | Thema | Modul | Ergebnis |
|---|---|---|---|
| `LR-0010` | vollständiger sequenzieller A/B-Nachweis, maßstabsrelative Nichtentartung | `Research.Model.Sequential` | `milestone_joint` |
| `LR-0011` | Erhaltungshorizont, zwangsläufiges Vergessen | `Research.Model.Horizon` | `tam_no_durable_retention_A` |
| `LR-0012` | Kanalkopplung über postsynaptische Aktivität | `Research.Model.Coupling` | `locality_not_sufficient` |

Stufe **02** der Leiter in [`STATUS.md`](STATUS.md) §4.7 ist abgeschlossen.
Für Stufe **03** liegt ein Gegenbeispiel zur Unabhängigkeit der Lernprozesse
vor. Stufe **04** ist im Minimalmodell bewiesen. Stufen **05** und **06**
haben Ergebnisse zum Erhalt und zur nativen Übertragung im Minimalversuch.

Der Erkenntnisstand dieser Aufgaben ist in der
[`KNOWLEDGE_MAP.md`](KNOWLEDGE_MAP.md) verdichtet: §6 zeigt die Ketten, §7
zeigt die Lücken.

---

## Referenzgestützte Entwicklungsphase

| Untersuchung | Prüfergebnis oder offene Forschungsaufgabe | Geplante Commit-Einheiten |
|---|---|---:|
| [`LR-0013`](../reference/reports/LR-0013.md) | Endliche Free-Energy-Referenz, Schranken, Konvergenz bei fester Beobachtung und Gegenbeispiel | 5 |
| [`LR-0014`](../reference/reports/LR-0014.md) | Weiche Gewichtsänderung und isolierten LTP-Beitrag geprüft. Spike-Folgen, Homöostase und Wettbewerb offen | 5 |
| [`LR-0015`](investigations/LR-0015.md) | Einzelzelle mit eingehendem Pool formalisiert. Gewichtsgrenzen, Budget, Wartungsreihenfolge und Interferenz belegt. Netzfolgen und `f32` offen | 6 |
| [`LR-0016`](investigations/LR-0016.md) | 4×8×4-Modell mit lokaler Rekrutierung und Spezialisierung für disjunkte Reizpaare bewiesen | 6 |
| [`LR-0017`](investigations/LR-0017.md) | Nativer selektiver Teilreizabruf und exakte Vorhersagepartition für die Testumwelt bewiesen | 5 |
| [`LR-0018`](investigations/LR-0018.md) | Interferenz der Überlappungsregel bewiesen. Lokaler Abgleich schützt die bekannten Teilreizabrufe vor beliebigen Folgereizen und erwirbt im Beispiel einen dritten Ausgang | 5 |
| [`LR-0019`](investigations/LR-0019.md) | Native Rust-Übertragung im synchronen Minimalmodell. Lokaler Abgleich und laterale Hemmung erhalten selektiven Abruf und bilden einen dritten Pfad. Gepaarte Negativkontrollen und getrennte Seeds | 6 |

Die 38 Commit-Einheiten sind eine Schätzung für die Arbeitsaufteilung.
Tokenstand, gemessene Rechenzeit und Speicherverbrauch stehen im
[Ressourcenprotokoll](RESSOURCEN.md).
Der Einzelschritt in LR-0014 liefert eine bedingte freie Energieabnahme auf
der reellen Ebene. Das diskrete Netzwerk aus LR-0016 erzeugt seine
Plastizität aus sensorischen und postsynaptischen Signalen. LR-0017 und
LR-0018 prüfen Abruf, Vorhersagepartition und Erhalt im selben Modell.
[LR-0020](investigations/LR-0020.md) erweitert den nativen Minimalversuch um
zeitlich versetzte Spike-Ankünfte und ein lokales Koinzidenzfenster.
[LR-0021](investigations/LR-0021.md) prüft den Erhalt mit Depression und
Homöostase bei festen Laufzeiten. [LR-0022](investigations/LR-0022.md)
prüft Wachstum und Pruning aus einem leeren Synapsengraphen.
[LR-0023](investigations/LR-0023.md) erweitert den Vergleich auf größere
Netze und längere Phasen ohne Reize.
[LR-0024](investigations/LR-0024.md) untersucht die gemeinsame Bildung
zeitnah aktiver Afferenzen und eine längere Probezeit bei verschachtelter
Darbietung.
[LR-0025](investigations/LR-0025.md) prüft Spike-gesteuerte Formation
und misst die Folgen gemeinsamer Wiederbesuche alter und neuer Muster.
[LR-0026](investigations/LR-0026.md) leitet den Afferenzbedarf bei
überlappenden Reizen her und prüft die erhöhte Gradgrenze im nativen Netz.
[LR-0027](investigations/LR-0027.md) ergänzt einen aus positiven
Afferenzen gelernten Vorrang und prüft den Erhalt alter Teilreizpfade.
[LR-0028](investigations/LR-0028.md) prüft den Erwerb von Paaren und
Mischreizen ohne anfängliche Trennung in Lernphasen.
[LR-0029](investigations/LR-0029.md) überträgt den Spike-gesteuerten
Strukturcontroller in die Rust-Laufzeit und vergleicht seine Replays.
[LR-0030](investigations/LR-0030.md) prüft lokale Konsolidierung
nach einer späteren positiven Bestätigung und Erhalt bis 900 Sekunden.
[LR-0031](investigations/LR-0031.md) prüft zusätzlichen Erwerb
nach einer langen Reizpause und unterscheidet neue Ausgänge von
der Wiederverwendung früherer Zuordnungen.
[LR-0032](investigations/LR-0032.md) prüft vorauseilende Spike-Antworten
auf gelernte Folgen und beweist die Zeitgrenzen der verzögerten
Übergangsafferenzen.
[LR-0033](investigations/LR-0033.md) prüft lokale Anpassung
an einen Wechsel der Folge und den anschließenden Rückwechsel.
[LR-0034](investigations/LR-0034.md) prüft zuvor unbekannte
Zeit- und Teilreizvarianten und die Abweisung untrainierter
Sensorpaare durch Abdeckung im Zellpool.
[LR-0035](investigations/LR-0035.md) konstruiert einen G7-Zeugen,
prüft simultanen nativen Abruf disjunkter Reize und dokumentiert
eine Grenze bei konkurrierenden überlappenden Stützen.
[LR-0036](investigations/LR-0036.md) prüft kontextabhängige Vorhersage
in vier Folgen und beweist ihre Kopplung mit zeitlicher
Generalisierung im reduzierten Modell.
[LR-0037](investigations/LR-0037.md) ersetzt die dichte Anlage der
Vorhersagekandidaten durch lokal bestätigte Afferenzbildung
und prüft getrennte Vorhersagegruppen auf der CPU bis 300.000 Zellen.
[LR-0038](investigations/LR-0038.md) prüft den gezielten Ersatz
voller Kontakte beim Wechsel und Rückwechsel der Kontextrelation.
[LR-0039](investigations/LR-0039.md) beweist und prüft
die eindeutige Rekombination gelernter Reize mit gemeinsamer Quelle.
[LR-0040](investigations/LR-0040.md) prüft den früheren Sinnesreiz
als Auswahlkriterium für mehrere Zerlegungen derselben Nutzquellen.
[LR-0041](investigations/LR-0041.md) prüft den Erwerb eines zusätzlichen
Teilreizes bei weiter aktivem Rekombinationsabruf.
[LR-0042](investigations/LR-0042.md) prüft den reversiblen
Austausch einer Quelle bei vollständiger Belegung.
[LR-0043](investigations/LR-0043.md) repliziert diese lokalen
Schaltkreise bis 306.000 CPU-Zellen und prüft die Sammelstornierung.
[LR-0044](investigations/LR-0044.md) lernt Relaisverzögerungen
aus den Nutzreizen und zeigt eine Doppelbindung bei weiter aktiver Formation.
[LR-0045](investigations/LR-0045.md) verhindert diese Doppelbindung
im laufenden Abruf und prüft bestätigte Umleitungen.
[LR-0046](investigations/LR-0046.md) ermöglicht den gemeinsamen
Tausch voller Relaisplätze, sobald jede beteiligte Bindung
durch eigene Fenster bestätigt ist.
[LR-0047](investigations/LR-0047.md) prüft dies für drei
Relais mit demselben Nutzreiz sowie mit gestaffelten
Bestätigungen im CPU-Ring.
[LR-0048](investigations/LR-0048.md) speist die gelernten
Relaisantworten in die lokale Bestätigung der
Nachbardomäne zurück und trennt beide Wirkungsrichtungen
durch Unterbrechung.
[LR-0049](investigations/LR-0049.md) ersetzt den
separaten Takteingang durch die Spur des Rohpräfixes.
[LR-0050](investigations/LR-0050.md) erhält bei
widersprüchlichen Rückmeldungen zweier Nachbarn die
Abruffähigkeit und prüft das spätere Umlernen.
[LR-0051](investigations/LR-0051.md) prüft
überlappende Zyklen bei einer gemeinsam beanspruchten
Freigabe. Unter beiden Bestätigungen warten
die Zyklen. Ein lokaler Widerruf gibt den
jeweils anderen frei.
[LR-0052](investigations/LR-0052.md) löst denselben
Konflikt bei strikt mehr lokalen Bestätigungen
für einen Rückweg. Überlappende Folgefenster
werden abgewartet. Längere Präfixe, offene
Reizreihenfolgen und Zyklen mit mehreren
Engpässen bleiben Forschungsziele.

### Geschlossene Umwelt · LR-0053

[LR-0053](investigations/LR-0053.md) koppelt laufende
Pixelbilder, native Motorpulse und Ballphysik.
Die Kontrolle am Kollisionsschritt belegt, dass
die Aktionen die Flugbahn beeinflussen. Bei
aktiver Plastizität bewegen sich die Schläger
in allen drei Netzgrößen seltener. Der Vorteil gegenüber der eingefrorenen
Kontrolle bei 516 Zellen erreicht die Trefferzahl
von Stillhalten und Zufallsaktionen.

[LR-0054](investigations/LR-0054.md) isoliert den
Effekt der Homöostase in allen Kombinationen
aus aktiver und eingefrorener synaptischer
sowie struktureller Anpassung. Auf den
Verarbeitungskern begrenzte Homöostase erhöht
die Bewegungen bei beiden Netzgrößen. Eine
gezielte Auswahl von Bewegungsrichtung und
Zeitpunkt bleibt die nächste Aufgabe.

[LR-0055](investigations/LR-0055.md) lernt aus
Pixelbildern die nächste Lage des Balls.
Beim selben aktuellen Bild entstehen je nach
Vorgeschichte unterschiedliche Frühspikes.
Ein fester A/D-Prüfcontroller nutzt sie
zum Abfangen. Im CPU-Test lernen 400
getrennte visuelle Schaltkreise mit insgesamt
307.200 Zellen.

[LR-0056](investigations/LR-0056.md) lernt die
Verbindung zur physischen Aktion aus
Schlägerbewegung und Ausführungskopie.
Beim Tausch der Portbelegung baut das
laufende Netz alte Motorverbindungen ab
und lernt die neue Zuordnung.

[LR-0057](investigations/LR-0057.md) variiert
Startspur und Geschwindigkeit. Das Netz nutzt
das aktuelle Bild nach jedem Motorpuls. Bei
senkrechten Aufschlägen bewirkt das frische
Schlägerbild das Anhalten. Nach seitlichen
Abprallern dreht der Schläger auf jedes neue
Bild hin um, erreicht aber nur einen von
24 Ballkontakten.

[LR-0058](investigations/LR-0058.md) koppelt die gelernte
Kontaktvorhersage mit erneuter visueller Rückkopplung.
Die Vorhersage mit Kurzzeitspur fängt 15 von 24 Abprallern
ab. Die Konstruktion lässt bei wechselnden Kontaktregionen
und fehlender Sicht weiterhin Treffer liegen.

Der nächste Vergleich führt die Ballwelt über mehrere
aufeinanderfolgende Kontakte. Er prüft, ob die Vorhersage
nach dem eigenen Rückschlag weiter funktioniert und auf
neue Anläufe reagiert. Das schafft einen Vergleichspunkt
für räumlich komplexere Welten mit mehreren bewegten
Objekten und Hindernissen.

---

## M1 — Schwellen, Konvergenz, Annahmenstruktur

### M1.1 `LR-0007` — Stärkeres G1 und die Bindung der Schwellen

[LR-0007](investigations/LR-0007.md) entscheidet das Verhältnis von G1
und G1strong. `Research.GoalsStrong` enthält auch G1after, G6stable und
die Fehlerschranke für zwei Messungen. Für das native Netz sind die
Referenzskalen und tolerierbaren Messfehler vorab festzulegen.

### M1.2 Konvergenz statt nur Stabilität

* **Bezug:** G0
* **Abhängigkeiten:** M1.1 (Schwellen)
* **Aufgabe:** Für das TAM-Modell die Konvergenz der Gewichte unter wiederholter
  Reizung formalisieren: existiert `n` mit `∀ m ≥ n`, `w(m) = w(n)`? Da die
  weiche Landung den Wert nie ganz erreicht, ist Konvergenz (im Gegensatz zur
  Stabilität) die *richtige* Anforderung an ein lernendes System.
* **Ergebnis:** Satz in `Research.Model.SoftLanding` oder neues Modul
  `Research.Model.Convergence`.
* **Offen, ob erreichbar:** die weiche Landung ist ein diskreter
  Relaxationsschritt; Konvergenz ist plausibel, aber nicht bewiesen.

### M1.3 Katalog der Annahmen `A1–A9`

* **Bezug:** alle
* **Abhängigkeiten:** keine
* **Aufgabe:** Die in allen Modulen verwendeten Annahmen in
  [`assumptions/`](assumptions/) zu `A1–A9` bündeln, jeweils mit:
  mathematischer Form, Verwendungsstelle, Prüfstatus gegen die Rust-Implementierung
  und der Frage, ob die Annahme *notwendig* oder nur *technisch* ist.
* **Ergebnis:** `assumptions/A1.md` … `A8.md`; Verweise in den Lean-Kommentaren.

### M1.4 Erreichbarkeit der Kanalunabhängigkeit (`ChannelIndependence`)

* **Bezug:** G3, G5 (mittelbar G2)
* **Abhängigkeiten:** M1.1 (Schwellen), M1.3 (Annahmen)
* **Aufgabe:** `Research.Goals` definiert `ChannelIndependence` als *eigenes*
  Prädikat neben `Locality`. `LR-0012` hat gezeigt, dass `Locality` die
  Kanalunabhängigkeit **nicht** impliziert: im TAM-Modell koppelt die
  postsynaptische Aktivität des Kanals B die Aktualisierung von Kanal A.
  Offen ist die umgekehrte Frage: *existiert* ein System, das
  `ChannelIndependence` erfüllt, ohne die Zuordnung A↔Kanal, B↔Kanal
  vorzugeben? Das ist genau die Stufe 04 der Leiter (emergente Zuordnung).
* **Zwischenergebnis:** `Research.Model.Coupling` zeigt die Kopplung
  quantitativ (`drive_strict_wB`, `deltaA_strict_wB`) und liefert die
  *Nicht*-Implikation `Research.Tam.locality_not_sufficient`.
* **Ergebnis:** Konstruktion oder Unmöglichkeitssatz — als
  `Research.Model.Assignment` (geplant).
* **Hinweis:** Bis dahin ist `ChannelIndependence` eine *spezifizierte*
  Anforderung ohne erfüllendes Beispiel. Das ist in
  [`STATUS.md`](STATUS.md) §3 als offenes Beweisziel geführt.

### M1.5 Dauerhafte Erhaltung und Erhaltungshorizont

* **Bezug:** G2, G5
* **Abhängigkeiten:** M1.1
* **Aufgabe:** Der Meilenstein beweist die Erhaltung über *einen* B-Schritt.
  `LR-0011` hat gezeigt, dass das TAM-Modell unter wiederholter B-Erfahrung
  zwangsläufig vergisst (`Research.Tam.tam_no_durable_retention_A`): die
  Depressionsdruck-Akkumulation ist unvermeidbar. Zu untersuchen ist daher:
  Welche *zusätzliche* Bedingungen — etwa ein von `theta` unabhängiger
  Erhaltungspfad, ein nichtlinearer Depressionsdruck oder eine
  reziproke Stabilisierung — sind nötig, damit G2 dauerhaft erfüllt ist?
* **Ergebnis:** Konstruktion oder Unmöglichkeitssatz; Kandidat M-8 in
  [`mechanisms/`](mechanisms/).

---

## M2 — Erreichbarkeit der offenen Sollzustände

### M2.1 Erreichbarkeit G4 (Vorhersage)

* **Bezug:** G4
* **Abhängigkeiten:** M1.1
* **Ergebnis:** [LR-0036](investigations/LR-0036.md) liefert konstruktive
  G4-Zeugen für vier unterschiedliche Folgen. Zwei lokal gelernte
  zeitlich abgestimmte Afferenzen genügen, um die unterschiedliche
  Folge desselben aktuellen Reizes nach zwei Kontextreizen
  vorherzusagen. Die nativen Kontrollen isolieren beide Pfade.
* **Erweiterung:** [LR-0038](investigations/LR-0038.md) prüft
  selektives Umlernen beim Wechsel zweier Kontextfolgen unter
  voller Quote. Variable Reizabstände und längere Kontexte bleiben offen.

### M2.2 Erreichbarkeit G6 (Generalisierung)

Der [diskrete G6-Zeuge und die native Prüfung in LR-0034](investigations/LR-0034.md)
binden die Trennung an feste Margen. Ungezeigte Teilreize
belegen den Existenzfall. Stabilität über weitere Reizfamilien
und Generalisierung auf mehrdeutige Teilreize benötigen andere
Annahmen über die Umwelt.

* **Bezug:** G6
* **Abhängigkeiten:** M1.1 (Schwellen! ohne absolute Mindestdistanz ist G6
  nicht von Nichtwissen zu unterscheiden)
* **Aufgabe:** Ein System, in dem ein unbekannter Reiz `c` strukturell näher
  an `a` als an `b` repräsentiert wird. Ansatz: Repräsentation über
  *Merkmalsvektoren* statt über Skalare; Ähnlichkeit als Projektion.
* **Ergebnis:** Konstruktion oder Unmöglichkeitssatz.
* **Hinweis:** Die aktuelle Architektur repräsentiert über ein *einzelnes*
  Skalar pro Kanal. Das ist strukturell gegen Generalisierung — der
  Verdacht ist, dass G6 mit der rein skalaren Repräsentation **nicht**
  erreichbar ist. Diese Hypothese ist vor der Konstruktion zu prüfen.

### M2.3 Erreichbarkeit G7 (Rekombination)

* **Bezug:** G7
* **Abhängigkeiten:** M2.2
* **Ergebnis:** [LR-0035](investigations/LR-0035.md) beweist `G7 s 0 1`
  für ein reduziertes Modell lokaler Abdeckung. Native Rust-Läufe bestätigen
  beide Motorantworten bei ungezeigten Vereinigungen disjunkter gelernter
  Reize bis 256 Zellen. Ein überlappender Kandidat kann im Lean-Gegenbeispiel
  eine mögliche vollständige Abdeckung blockieren.
* **Erweiterung:** [LR-0039](investigations/LR-0039.md) beweist
  `G7 s 0 1` für überlappende Reize und charakterisiert die
  eindeutige irredundante Abdeckung. Native Läufe prüfen
  Überlappung, entbehrliche Stützen und Mehrdeutigkeit getrennt.
  [LR-0040](investigations/LR-0040.md) leitet die kontextabhängige Wahl
  aus lokal erworbenen Stützen ab und bestätigt sie experimentell
  bis 352 Zellen. Die Reizfolge enthält je einen Präfix. Die Plastizität
  bleibt während des Abrufs eingefroren.
  [LR-0041](investigations/LR-0041.md) erhält die freie Kapazität bei
  breiteren Reizen und prüft lokalen Strukturaufbau bei laufendem Abruf.
  [LR-0042](investigations/LR-0042.md) bestätigt den Erhalt anderer
  Rekombinationen während der Umschreibung eines belegten Platzes.

### M2.4 Kopplung G4 ∧ G6

* **Bezug:** G4, G6
* **Abhängigkeiten:** M2.1, M2.2
* **Ergebnis:** [LR-0036](investigations/LR-0036.md) beweist
  `G4 s 1 4 ∧ G6 s 4` am selben gelernten Modell. Der G6-Zeuge
  verwendet eine zeitlich verschobene Eingabe im gleichen
  Kontextzustand. Die nativen Läufe bestätigen die Vorhersage
  bei zwei zurückgehaltenen relativen Spike-Abständen.

---

## M3 — Wechselwirkungen, Struktur, Anbindung an NERVA

### M3.1 Mechanismeninteraktionen

* **Bezug:** alle
* **Abhängigkeiten:** M1
* **Aufgabe:** Die Regeln der Bibliothek gemeinsam statt isoliert formalisieren:
  STDP-Kern, glattes Homöostase-Gate, Wettbewerb/Budget, Dämpfung.
  Fragen:
  1. Erhalten sich die Schranken unter der Kombination aller Regeln?
  2. Kann die Dämpfung das Gedächtnis unter die Schwelle `d` drücken — und
     wann genau?
  3. Konkurrieren die Kanäle um ein Budget, und ist das mit G3/G5 verträglich?
* **Zwischenergebnis:** `Research.Model.Combined` und `Research.Model.PoolProjection`
  beweisen Schranken und Interferenz für die reduzierte Einzelzelle mit Pool.
  Der Abgleich über Netzläufe und weitere Rust-Pfade steht aus. [LR-0015](investigations/LR-0015.md)

### M3.2 Strukturelle Dynamik (R7)

* **Bezug:** alle
* **Abhängigkeiten:** M1.1
* **Aufgabe:** Der Rahmen erlaubt bereits, dass `advance` die *Struktur* des
  Zustands verändert. Explizit machen: Kanalentstehung bei wiederholter
  Aktivierung, Kanalentfernung bei anhaltender Inaktivität.
* **Ergebnis:** Erweiterung von `Research.Framework` um eine
  `Structure`-Schnittstelle und eine Spezifikation der strukturellen Regeln.
* **Zwischenergebnis:** [LR-0037](investigations/LR-0037.md) beweist
  das Kontaktbudget der zeitlich bestätigten Formation. Native
  Läufe prüfen Afferenzbildung für die Kontextfolgen und die
  Skalierung der Vorhersagestufe. [LR-0038](investigations/LR-0038.md)
  prüft den Ersatz veralteter Kontakte bei einem Wechsel und
  Rückwechsel. Der vollständige Strukturabgleich bleibt offen.
* **Achtung:** Der Rahmen darf nur so erweitert werden, dass die bereits
  bewiesenen Sätze erhalten bleiben.

### M3.3 Experimentelle Validierung

* **Bezug:** alle
* **Abhängigkeiten:** M2, M3.1
* **Aufgabe:** Für jede formal bewiesene *funktionale* Aussage ein
  Rust-Experiment, das sie prüft. Kein Experiment ohne zugehörige
  formale Aussage — und keine Änderung der Rust-Bibliothek ohne
  vorheriges Experiment.
* **Ergebnis:** `experiments/`-Berichte mit Protokoll und
  `validation/`-Einträgen.

---

## M4 — Übertragung auf NERVA

### M4.1 End-to-End-Modell

* **Abhängigkeiten:** M3.1, M3.2
* **Aufgabe:** Eine formale Abbildung der *vollständigen* NERVA-Dynamik auf den
  Rahmen `Research.System` und die Prüfung der Sollzustände G0, G1, G2, G3,
  G5 an ihr.

### M4.2 Vergleich der Meilensteine

* **Abhängigkeiten:** M4.1
* **Aufgabe:** Ist der im TAM-Modell bewiesene Meilenstein in der vollen
  Bibliothek erreichbar? Die Antwort ist eine *Annahme*, kein Ergebnis, bis
  sie bewiesen ist.

---

## Dauerhaftes Gerüst

Unabhängig von den Meilensteinen:

| Aufgabe | Rhythmus | Inhalt |
|---|---|---|
| Aktualisierung der Kerndokumente | nach jeder Untersuchung | `SPEC.md`, `GOALS.md`, `STATUS.md`, `ROADMAP.md` |
| `check.sh` | bei jeder Änderung | `lake build` über `NERVA` **und** `Research`; Suche nach `sorry`/`admit` in beiden Bereichen |
| Beweiskatalog | fortlaufend | `proofs/` — jeder Satz mit Modul, Zeile und Untersuchungs-ID |
| Lean↔Rust-Abgleich | bei jeder Regeländerung in Rust | `validation/` |
| **Wissenskarte** | nach jeder Untersuchung | `knowledge/catalog.yaml` (Quelle der Wahrheit) und `KNOWLEDGE_MAP.md` (menschlich lesbar); `validation/check_catalog.py` prüft beide gegeneinander und gegen die Lean-Quellen |

### Pflege der Wissenskarte

Die Karte ist Teil des Gerüsts, nicht ein Nebenprodukt. Beim Abschluss einer
Untersuchung gilt:

1. Die neuen Aussagen werden zuerst in `knowledge/catalog.yaml` eingetragen —
   mit Kategorie, Geltungsbereich, Annahmen, Abhängigkeiten und der Bedeutung
   für NERVA.
2. Eine neue Erkenntnis bekommt eine `F-#` in `findings/`, ein neuer
   Mechanismus eine `M-#` in `mechanisms/`; beide werden im Katalog
   verknüpft.
3. `KNOWLEDGE_MAP.md` wird aus dem Katalog regeneriert.
4. `check_catalog.py` muss durchlaufen: es rechnet die Satzzahlen je Modul aus
   den Lean-Quellen nach und prüft, dass Karte und Katalog dieselben
   Einträge nennen.

Die Zahl der Sätze ist dabei **kein** Fortschrittsmaß. Maßstab ist, welche
neuen Aussagen über die Fähigkeiten, Grenzen und notwendigen Mechanismen von
NERVA gewonnen wurden — also ob eine neue Kategorie, ein neues `F-` oder ein
neues `M-` entstanden ist.

## Nicht-Ziele

Ausdrücklich **nicht** angestrebt:

* die Maximierung der Zahl bewiesener Sätze (SPEC §8);
* unbegründete Parameteroptimierung;
* die Konstruktion umfangreicher Modelle ohne konkrete Forschungsfrage;
* Änderungen an der produktiven Rust-Bibliothek allein aufgrund eines
  isolierten mathematischen Beweises.
