# Annahmen A1–A9

Dieser Ordner sammelt die **mathematischen Annahmen**, unter denen die
Untersuchungen des Forschungsbereichs gelten. Jede Annahme hat eine ID, eine
mathematische Form, die Verwendungsstellen, den Prüfstatus gegen die
Rust-Implementierung und die Frage, ob sie *notwendig* oder nur *technisch*
ist.

Der SPEC (§4, §5) verlangt: Annahmen sind explizit zu dokumentieren, und die
gewünschte Systemeigenschaft darf nicht — weder unmittelbar noch mittelbar —
als Annahme vorausgesetzt werden. Die folgende Tabelle ist das Kontrollinstrument
dafür.

## Übersicht

| ID | Annahme | Typ | Notwendig? | Prüfstatus Rust |
|---|---|---|---|---|
| A1 | Zulässige Parameter (`Tam.Params.Valid`) | technisch | nein | geprüft |
| A2 | `rho · peak ≥ theta` — die Spur überlebt die Depressionsschwelle | **inhaltlich** | ja | offen |
| A3 | Endliche Beobachtung: `System.Reachable` umfasst alle Reizfolgen | Definition | — | n/a |
| A4 | Endliche Meßbarkeit: `reading` liefert einen endlichen ℝ-Wert | Definition | — | geprüft |
| A5 | Getrennte Kanäle: ein Kanal pro Assoziation | **inhaltlich** | ja | offen |
| A6 | Lokalität: eine Regel `f` für alle Kanäle | **inhaltlich** | ja | geprüft |
| A7 | Positive Zeitkonstante: `tau > 0` bei der Dämpfung | technisch | nein | geprüft |
| A8 | Abwesenheit externer Bewertung im Lernpfad | **inhaltlich** | ja | geprüft |
| A9 | Positive Depressionsschwelle: `theta > 0` | **inhaltlich** | ja | offen |

## Die einzelnen Annahmen

### A1 — Zulässige Parameter

```lean
def Params.Valid (p : Params) : Prop :=
  0 < p.eta ∧ 0 < p.rho ∧ p.rho < 1 ∧ 0 ≤ p.theta ∧ p.theta < p.peak ∧
    0 < p.d ∧ 0 < p.wMax
```

* **Bedeutung:** positive Lernrate; Spuren fallen ab, aber nicht auf null
  (`rho < 1`) und wachsen nicht (`rho > 0`); die Depressionsschwelle liegt
  unter der Spurenamplitude; es gibt eine positive Basistriebkraft; es gibt
  eine positive obere Schranke.
* **Verwendung:** `Research.Model.TwoAssociation`, `Research.Model.SoftLanding`.
* **Notwendig?** Nein — technische Zulässigkeitsbedingung. `rho < 1` ist
  allerdings *nicht* beliebig: `rho = 1` würde die Spurenpersistenz und
  damit die Depression aufheben.
* **Rust:** die analogen Größen sind in `learning/` und `homeostasis.rs`
  vorhanden; die exakte Zahlenwahl ist eine Parameterfrage, keine
  mathematische.

### A2 — Die Spur überlebt die Depressionsschwelle

```lean
rho * peak ≥ theta
```

* **Bedeutung:** Wenn die zweite Erfahrung verarbeitet wird, ist die Spur der
  ersten Erfahrung bereits auf `rho · peak` abgeklungen. Ist dieser Wert
  kleiner als die Depressionsschwelle `theta`, so wird der zuerst gelernte
  Kanal beim Erwerb der zweiten Erfahrung *deprimiert* und die Erhaltung
  gelingt nicht.
* **Verwendung:** `milestone_two_association`, `soft_milestone`,
  `run_ab_wA_ge`, `run_ab_wA_ge_soft`.
* **Notwendig?** **Ja** — im Sinne von `run_ab_wA_lt`: unter
  `rho · peak < theta` ist der Meilenstein in diesem Modell *nicht* erfüllbar.
* **Rust:** `rho` ist der Spurabfall, `theta` die Depressionsschwelle. Die
  Bedingung ist in der Rust-Konfiguration **nicht** explizit garantiert; sie ist
  eine Randbedingung, die bei der Parametrierung beachtet werden muss. Das ist
  ein wichtiger Übergabepunkt an die Praxis.

### A3 — Reachable umfasst alle Reizfolgen

* **Definition:** `System.Reachable st` ⇔ ∃ `e : List Obs`, `run e = st`.
* **Bedeutung:** Die Sollzustände quantifizieren über *alle* unter irgendeiner
  Reizfolge erreichbaren Zustände — nicht nur über den Anfangszustand und
  nicht nur über eine vorberechnete Testsequenz.
* **Verwendung:** alle Zielprädikate in `Research.Goals`.
* **Notwendig?** Definitionsgemäß ja — ohne diese Festlegung wäre jedes Ziel
  durch einen günstigen Moment erfüllbar und die Ziele inhaltsleer.
* **Rust:** keine Entsprechung nötig; es handelt sich um eine
  Spezifikationsentscheidung.

### A4 — Endliche Meßbarkeit der Reize

```lean
reading : Obs → ℝ
```

* **Bedeutung:** Jeder Reiz hat einen endlichen Meßwert. Das ist die
  Voraussetzung dafür, über `reading` überhaupt Quantitative Aussagen zu
  treffen (etwa `G4_reading_bound`).
* **Notwendig?** Ja für G4 (Vorhersage). Die Vorhersageaussage setzt
  beschränkte Reizmessungen voraus — eine Randbedingung an die *Umwelt*.
* **Rust:** die Reizwerte sind `f32` in der Bibliothek; die Endlichkeit ist
  gegeben, die *Beschränktheit* ist eine Annahme über die Umgebung.

### A5 — Getrennte Kanäle

* **Bedeutung:** Eine Assoziation benötigt einen eigenen Kanal; zwei Kanäle
  müssen sich *unabhängig* voneinander verhalten. Formal: `k₁ ≠ k₂` und
  Kreuzrede-Ausschluss (`Locality_no_cross_talk`).
* **Verwendung:** `Selectivity`, `G3Witness`, `G5Witness`, `G7Witness`.
* **Notwendig?** **Ja.** `uniform_update_no_selectivity` zeigt: ohne
  Kanaltrennung kann ein einziger skalarer Wert zwei „Erfahrungen" vortäuschen.
* **Rust:** die Bibliothek hat mehrere Neuronentypen und damit mehrere
  Gewichtssätze; die *Zuordnung* von Assoziation zu Kanal ist allerdings eine
  Strukturentcheidung, die derzeit nicht formalisiert ist (R5).

> **Korrektur aus `LR-0012`.** Die Formulierung "zwei Kanäle müssen sich
> *unabhängig* voneinander verhalten" ist in dieser Form **nicht** durch A5
> abgedeckt. A5 verlangt nur *verschiedene* Kanäle (`k₁ ≠ k₂`) und
> Kreuzrede-Ausschluss im Sinne von `Locality_no_cross_talk` — also: der
> Lerndruck eines Kanals wird nicht von einem *fremden Reiz* ausgelöst.
> `Research.Tam.locality_not_sufficient` zeigt, dass A5 und A6 zusammen die
> *Unabhängigkeit der Lernprozesse* **nicht** erzwingen: im TAM-Modell
> verändert der postsynaptische Antrieb des Kanals B die Aktualisierung von
> Kanal A, ohne dass ein fremder *Reiz* beteiligt ist. Die *inhaltliche*
> Forderung ist daher als eigener Sollzustand formuliert:
> `Research.ChannelIndependence` in `Research.Goals`.
> A5 allein trägt also **nicht** die behauptete Unabhängigkeit; die Formulierung
> oben ist entsprechend zu lesen.

### A6 — Lokalität

```lean
Locality s pre post f :=
  ∀ st o k, s.memory (s.advance st o) k - s.memory st k
    = f (pre st o k) (post st o) (s.memory st k)
```

* **Bedeutung:** Es gibt **eine** Regel für **alle** Kanäle. Keine
  aufgabenspezifisch vorgegebenen Verbindungen (R5), keine externe Bewertung
  im Lernpfad (R8).
* **Verwendung:** `tam_locality`, `soft_locality`, `Locality_no_cross_talk`,
  `Locality_update_determined`, `Research.Tam.locality_not_sufficient`.
* **Notwendig?** **Ja** — sie ist die mathematische Fassung von R5/R6/R8.
* **Rust:** geprüft für die isolierten Regeln der Bibliothek; für die
  *Kombination* der Regeln noch nicht (siehe `ROADMAP.md` M3.1).

> **Korrektur aus `LR-0012`.** Lokalität ist eine Aussage über die
> *Form* der Regel (eine Regel für alle Kanäle, keine globalen Größen), nicht
> über die *Unabhängigkeit* der Kanäle. `locality_not_sufficient` beweist
> formal: `Locality` und zwei verschiedene Kanäle implizieren **nicht** die
> Kanalunabhängigkeit. Die postsynaptische Aktivität ist ein lokales Signal;
> die Kopplung über sie ist damit *kein* Verstoß gegen A6, aber ein Grund,
> A6 nicht mit Kanalunabhängigkeit zu verwechseln.

### A7 — Positive Dämpfungszeitkonstante

```lean
0 < tauUs
```

* **Verwendung:** `decayFactor_range`, `decayFactor_mono` in
  `Research.NERVALink`.
* **Notwendig?** Nein — technisch; für `tau = 0` wäre die Dämpfung nicht
  wohldefiniert.
* **Rust:** `decay.rs`; die Konfiguration garantiert `tau > 0`.

### A8 — Abwesenheit externer Bewertung im Lernpfad

* **Bedeutung:** `advance : State → Obs → State` hat keinen Platz für ein
  Fehlersignal, ein Belohnungssignal oder ein Label. Die Abwesenheit ist
  *strukturell* und damit formal überprüfbar.
* **Verwendung:** der gesamte Rahmen `Research.Framework`; implizit in jedem
  Sollzustand.
* **Notwendig?** **Ja** — R1, R2, R3, R4, R6, R8.
* **Rust:** geprüft im Rahmen der Bibliotheksverifikation (die Signaturen der
  Lernregeln nehmen nur lokale Größen an).

### A9 — Positive Depressionsschwelle

```lean
0 < p.theta
```

* **Bedeutung:** Die Depressionsschwelle ist *echt positiv*. `Params.Valid`
  verlangt bisher nur `0 ≤ p.theta` — das erlaubt den Grenzfall `theta = 0`,
  in dem die Depression nie greift und der Kanal daher *nicht* vergessen
  kann. Für Aussagen über das *Vergessen* wird die strikte Positivität
  benötigt.
* **Verwendung:** `Research.Tam.exists_n_trace_below`,
  `Research.Tam.retention_horizon`, `Research.Tam.depression_pos`,
  `Research.Tam.abSeq_wA_zero`, `Research.Tam.tam_no_durable_retention_A`
  (alle in `Research.Model.Horizon`).
* **Notwendig?** **Ja** — für die Aussage "das TAM-Modell kann A nicht
  dauerhaft speichern". `theta = 0` ist ein Entartungsfall, in dem die
  Aussage falsch wäre.
* **Rust:** `theta` ist in der Bibliothek eine Konfigurationsgröße der
  BCM-Regel. Ob sie dort strikt positiv ist, ist **offen** und gehört zu den
  Experimenten E-3/E-4 (siehe [`../validation/`](../validation/)).
* **Verhältnis zu A2:** A2 (`rho · peak ≥ theta`) ist eine *anfängliche*
  Erhaltungsbedingung; A9 ist eine Voraussetzung dafür, dass die Depression
  überhaupt einsetzt. Beide zusammen beschreiben die Dynamik: der erste
  Schritt kann gelingen (`A2`), der zweite B-Schritt aber drückt die Spur
  unter `theta` und löst die Depression aus — für beliebig viele
  B-Schritte folgt daraus zwangsläufig das Vergessen (`LR-0011`).

## Regeln für die Weiterarbeit

1. Jede neue Untersuchung, die eine Annahme verwendet, zitiert deren ID.
2. Wird eine Annahme als *notwendig* erkannt, ist ein Unmöglichkeitssatz oder
   ein Gegenbeispiel zu liefern — nicht nur eine Beobachtung.
3. Wird eine Annahme als *technisch* erkannt, ist zu prüfen, ob sie
   entfallen kann, ohne den Beweis zu verlieren.
4. Annahmen werden nicht stillschweigend geändert; jede Änderung erzeugt eine
   neue ID und eine Vermerkung in [`../STATUS.md`](../STATUS.md).
