# Gegenbeispiele

Ein Gegenbeispiel ist hier kein Programmierfehler, sondern ein **Beweis über
eine Klasse von Systemen**: die formalisierten Systeme schließen jeweils eine
ganze Klasse möglicher Lösungen aus. Damit liefern sie *notwendige*
Bedingungen, nicht nur Fehlermeldungen.

Die ausführbaren Gegenbeispiele stehen in
[`../lean/Research/Counterexamples.lean`](../lean/Research/Counterexamples.lean),
die zugehörige Untersuchung ist `LR-0003`.

## Übersicht

| ID | Gegenbeispiel | widerlegt | Lean-Satz |
|---|---|---|---|
| X-1 | `rigidSystem` | „irgendein System erfüllt G1/G2" | `rigid_not_G1`, `rigid_not_G2` |
| X-2 | `brittleSystem` | „ein einmaliger Zustandswechsel ist bereits Gedächtnis" | `brittle_not_G2` |
| X-3 | `growingSystem` | „Stabilität ergibt sich von selbst" | `growing_not_G0` |
| X-4 | gleichförmige Aktualisierung | „eine gleichförmige Lernregel kann selektiv assoziieren" | `uniform_update_no_selectivity` |
| X-5 | gekoppelte Kanäle im TAM-Modell | „Lokalität allein genügt für unabhängige Lernkanäle" | `Research.Tam.milestone_update_coupled`, `Research.Tam.locality_not_sufficient` |

## X-1 — Das unbewegliche System (`rigidSystem`)

Ein einziger Zustand (`Unit`), der sich unter keinem Reiz verändert. Antwort,
Gedächtnis und Ausgabe sind konstant null.

* **widerlegt:** G1 und G2.
* **zugleich zeigt es:** Das System erfüllt *alle* formalen Rahmenbedingungen —
  kein globaler Fehler, kein Label, lokale Schritte, `advance` ohne
  Bewertungskanal. Rahmenbedingungen allein sind also **kein** Funktionalitäts-
  nachweis. Genau deshalb sind G0–G7 als *Prädikate* nötig.
* `rigid_is_stable` zeigt: es ist immerhin stabil. Stabilität ist also
  notwendig, aber nicht hinreichend.

## X-2 — Das brüchige System (`brittleSystem`)

Der Zustand zählt die Anzahl der bisher verarbeiteten Reize. Die Repräsentation
ist `st mod 2` — sie alterniert also mit jedem Reiz.

* **widerlegt:** G2. Das System *ändert* sich, aber die Änderung überdauert
  keine Fortsetzung: nach einem weiteren Reiz ist alles wieder anders.
* **Bedeutung:** Die `persists`-Klausel in `G2` ist nicht Kosmetik. Ohne sie
  wäre „das System merkt sich etwas" bereits durch die bloße Tatsache erfüllt,
  daß sich der Zustand ändert.

## X-3 — Das wachsende System (`growingSystem`)

Der Zustand ist eine natürliche Zahl, die mit jedem Reiz um eins wächst.

* **widerlegt:** G0 (keine Schranke `B` existiert).
* **Bedeutung:** Ohne explizite Schrankenmechanismen (die Gewichtsklemmung, das
  Homöostase-Gate) ist Stabilität *nicht* automatisch. Das ist die
  mathematische Begründung dafür, warum NERVA Schranken braucht.
* `growing_not_G0` verlangt `Nonempty Obs` — bei leerer Reizmenge wäre das
  System harmlos.

## X-4 — Gleichförmige Aktualisierung (`uniform_update_no_selectivity`)

* **widerlegt:** die *naive* Fassung von `Selectivity`.
* **Mechanik:** ein System, dessen sämtliche Gedächtniskanäle denselben Wert
  tragen. Für die naive Fassung („Kanal 1 ändert sich, Kanal 2 ändert sich,
  beide sind ungleich dem Anfang") ist die Forderung erfüllt — aber es existiert
  nur *eine* Erfahrung, nicht zwei.
* **Bedeutung:** Dies ist der Grund für die verschärfte Fassung von
  `Selectivity` in `Research.Goals`: die beiden Zusatzklauseln
  (`env₁` stört `k₂` nicht, `env₂` stört `k₁` nicht) schließen genau diese
  Entartung aus.
* **Nicht** widerlegt: die verschärfte Fassung. Das Gegenbeispiel belegt die
  Notwendigkeit der Verschärfung, nicht ihre Unmöglichkeit.

## X-5 — Gekoppelte Lernkanäle im TAM-Modell

* **widerlegt:** die Behauptung, die formale Kanaltrennung (`A5`) und die
  Lokalität (`A6`) zusammen seien hinreichend für *unabhängige* Lernprozesse.
* **Mechanik:** Im Zwei-Assoziations-Modell ist der Lerndruck eines Kanals
  `eta · drive · (trace − theta)`. Der Antrieb `drive` hängt an der
  *postsynaptischen* Aktivität, und die stimmt für beide Kanäle teilweise
  überein: Sie wächst mit dem jeweils anderen Gewicht. Formal bewiesen in
  `Research.Model.Coupling`:

  | Satz | Inhalt |
  |---|---|
  | `Research.Tam.drive_mono_wB` | der postsynaptische Antrieb ist monoton in `wB` |
  | `Research.Tam.drive_strict_wB` | er ist streng monoton, sobald die Spur des fremden Kanals positiv ist |
  | `Research.Tam.updateA_strict` | die Aktualisierung von `wA` ist streng monoton in `wB` |
  | `Research.Tam.milestone_update_coupled` | **Gegenbeispiel**: `wA` ändert sich mit `wB` |
  | `Research.Tam.milestone_channel_dependent` | das TAM erfüllt `ChannelIndependence` **nicht** |
  | `Research.Tam.locality_not_sufficient` | **`Locality` ist nicht hinreichend** für Kanalunabhängigkeit |

* **Bedeutung:** Die Kopplung über die postsynaptische Aktivität ist *kein*
  Verstoß gegen die Rahmenbedingungen — postsynaptische Aktivität ist ein
  lokales Signal, und dass beide Kanäle auf dasselbe Zielneuron synapsieren,
  ist physiologisch unvermeidbar. Der Gegenbeispiel betrifft eine *stärkere*
  Behauptung, die in der bisherigen Dokumentation stillschweigend mitgeführt
  wurde: dass getrennte Kanäle auch getrennte Lernprozesse sind. Das ist
  falsch, und die mathematische Konsequenz ist, dass G3 und G5 eine
  **zusätzliche** Forderung brauchen — `ChannelIndependence` —, die als
  eigener Sollzustand in `Research.Goals` formuliert ist.
* **Nicht** widerlegt: `ChannelIndependence` selbst. Das Gegenbeispiel zeigt
  die *Notwendigkeit* der Verschärfung, nicht ihre Unmöglichkeit.

## Regeln für Gegenbeispiele

1. Ein Gegenbeispiel ist ein **System**, kein Textargument. Es wird in Lean
   als `Research.System` instanziiert.
2. Es widerlegt genau **eine** Hypothese, die explizit benannt wird.
3. Negative Ergebnisse werden in den Untersuchungsberichten unter „Fehlgeschlagene
   Ansätze" und „Ergebnisse" festgehalten — mit derselben Sorgfalt wie positive.
4. Aus einem Gegenbeispiel wird eine *notwendige* Bedingung abgeleitet und in
   [`../assumptions/`](../assumptions/) oder in `Research.Necessary` festgehalten.
