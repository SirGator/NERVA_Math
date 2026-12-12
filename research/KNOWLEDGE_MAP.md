# Die mathematische Wissenskarte von NERVA

> **Was wissen wir? Woher wissen wir es? Unter welchen Bedingungen gilt es?
> Was folgt daraus? Was fehlt dem System?**
>
> Diese Karte beantwortet diese fünf Fragen. Sie ist die menschlich lesbare
> Fassung von `research/knowledge/catalog.yaml`; beide Dateien werden von
> `research/validation/check_catalog.py` gegeneinander geprüft.

Die Karte ordnet das mathematische Wissen des Forschungsbereichs **nach Art und
Gültigkeit der Aussage**, nicht nach Datei. Sie ist damit die Antwort auf eine
Gefahr, die mit der Größe des Formalismus wächst: Aus hunderten bewiesenen
Sätzen lässt sich auf den ersten Blick nicht ablesen, was eine Grundregel ist,
was daraus folgt und was tatsächlich eine neue Erkenntnis über neuronale
Systeme darstellt.

---

## 1 Wozu diese Karte

Der Forschungsbereich formalisiert zwei Dinge gleichzeitig: die Regeln, die
NERVA heute implementiert, und die Fähigkeiten, die NERVA erreichen soll
(SPEC §6). Beides erzeugt Beweise. Beweise allein sind aber kein Erkenntnisstand.

Diese Karte trennt deshalb streng:

| Frage | Beantwortet durch |
|---|---|
| **Was wissen wir?** | §5 — alle 334 katalogisierten Aussagen mit Geltungsbereich |
| **Woher wissen wir es?** | §5 (*Lean:*-Feld) — jeder Eintrag nennt den bewiesenen Satz |
| **Unter welchen Bedingungen gilt es?** | §5 (*Geltung:*- und *Annahmen:*-Feld) |
| **Was folgt daraus?** | §6 — die Abhängigkeitsketten von Definition zu Mechanismus |
| **Was fehlt dem System?** | §7 — die offenen Ziele, Mechanismen und Experimente |

Die Karte ersetzt den Code nicht. Sie macht ihn lesbar. Wer eine einzelne
mathematische Aussage im Detail nachvollziehen will, folgt dem *Lean:*-Verweis
in die Quelle.

### Abgrenzung zur Bibliotheksverifikation

Die Karte erfasst **nur** den Forschungsbereich unter `research/`. Die
Bibliotheksverifikation unter `NERVA/` untersucht die mathematischen
Eigenschaften der bereits implementierten Rust-Regeln und ist ein eigener
Bereich. Beide sind verbunden: die Ebene 4 enthält die Schnittstelle
(`Research.NERVALink`), die aussagt, wo die mathematische Modellierung und der
produktive Code auseinandergehen.

---

## 2 Die sechs Ebenen

Die sechs Ebenen ordnen das Wissen von unten nach oben. Jede Ebene beantwortet
eine eigene Frage und stützt sich auf die darunterliegende.

| # | Ebene | Frage | Lean | Einträge |
|---|---|---|---|---|
| 1 | **Mathematische Grundlagen** | Was ist ein System, ein Zustand, ein Übergang, eine lokale Regel? | `Research.Framework` | 9 |
| 2 | **Funktionale Sollzustände** | Was bedeutet Gedächtnis, Lernen, Vorhersage, Generalisierung? | `Research.Goals` | 18 |
| 3 | **Allgemeine Systemgesetze** | Welche Eigenschaften folgen unabhängig von einer konkreten Implementierung? | `Research.Necessary`, `Research.Dependencies`, `Research.Counterexamples` | 23 |
| 4 | **Mathematische Systemmodelle** | Wie verhalten sich konkrete Kombinationen von Regeln? | `Research.Model.*` | 258 |
| 5 | **Forschungserkenntnisse** | Was ist möglich, was ist unmöglich, was ist notwendig? | — (dokumentarisch) | 11 |
| 6 | **Neue Mechanismen** | Was müssen wir entwickeln, damit das System seine Ziele erreicht? | — (dokumentarisch) | 15 |

**Summe: 334 Einträge.**

Die Ebenen 5 und 6 haben bewusst kein eigenes Lean-Modul: sie sind Verdichtungen
der Ebenen 1–4 zu benannten, referenzierbaren Aussagen. Ebene 5 verdichtet zu
*Erkenntnissen* (`F-1` … `F-11`, siehe `research/findings/`), Ebene 6 zu
*Mechanismen* (`M-1` … `M-11`, siehe `research/mechanisms/`).

### Warum die Ebene 3 wichtig ist

Ebene 3 ist der Ort, an dem *nicht* über eine konkrete Implementierung
gesprochen wird. Aussagen dort gelten für **jedes** `Research.System` und sind
damit die eigentliche mathematische Theorie von NERVA. Sie sind zugleich das,
was eine zukünftige Implementation ändern darf, ohne die Theorie zu verlieren —
und umgekehrt das, was eine neue Implementation erfüllen *muss*.

---

## 3 Beweise sind nicht Erkenntnisse

Die Zahlen des Forschungsbereichs dürfen nicht miteinander verwechselt werden:

```text
 608  bewiesene Sätze in Bibliotheksverifikation und Forschungsbereich
      ├── 123  in der Bibliotheksverifikation (NERVA/)
      └── 485  im Forschungsbereich (research/lean/)
              ├── 278  in der Wissenskarte zitierte Lean-Sätze
              └── 207  Hilfssätze (LEM)
 334  katalogisierte Einträge (DEF/ASM/LAW/NEC/SUF/IMP/HYP/MEC)
  11  Forschungserkenntnisse (F-1 … F-11)
  11  Mechanismen (M-1 … M-11)
```

Die 207 Hilfssätze werden nicht einzeln im Katalog geführt. Die Prüfung
`check_catalog.py` zählt Deklarationen mit `theorem` oder `lemma` in den
Lean-Quellen und gleicht sie mit dem Katalog ab.

### Verteilung der Hilfssätze je Modul

| Modul | Sätze | zitiert | Hilfssätze (LEM) |
|---|---|---|---|
| `Research.Framework` | 4 | 2 | 2 |
| `Research.Goals` | 1 | 1 | 0 |
| `Research.Necessary` | 11 | 11 | 0 |
| `Research.Dependencies` | 15 | 8 | 7 |
| `Research.Counterexamples` | 8 | 4 | 4 |
| `Research.Model.TwoAssociation` | 50 | 8 | 42 |
| `Research.Model.SoftLanding` | 25 | 4 | 21 |
| `Research.Model.Sequential` | 15 | 3 | 12 |
| `Research.Model.Horizon` | 22 | 3 | 19 |
| `Research.Model.Coupling` | 24 | 4 | 20 |
| `Research.Model.PoolProjection` | 6 | 3 | 3 |
| `Research.Model.Combined` | 5 | 3 | 2 |
| `Research.Model.RecruitedNetwork` | 12 | 6 | 6 |
| `Research.Model.RecruitedEvaluation` | 13 | 9 | 4 |
| `Research.Model.RecruitedProtection` | 5 | 5 | 0 |
| `Research.Model.RecruitedTiming` | 3 | 3 | 0 |
| `Research.Model.RecruitedRegulation` | 8 | 5 | 3 |
| `Research.Model.RecruitedDevelopment` | 7 | 5 | 2 |
| `Research.Model.RecruitedScaling` | 3 | 3 | 0 |
| `Research.Model.RecruitedInterleaving` | 6 | 5 | 1 |
| `Research.Model.RecruitedDevelopmentClock` | 5 | 5 | 0 |
| `Research.Model.RecruitedAfferentBudget` | 2 | 2 | 0 |
| `Research.Model.RecruitedPriority` | 4 | 4 | 0 |
| `Research.Model.RecruitedDevelopmentBatch` | 5 | 5 | 0 |
| `Research.Model.RecruitedConsolidation` | 5 | 5 | 0 |
| `Research.Model.RecruitedLateLearning` | 2 | 2 | 0 |
| `Research.Model.RecruitedForecast` | 3 | 3 | 0 |
| `Research.Model.RecruitedForecastAdaptation` | 5 | 5 | 0 |
| `Research.Model.RecruitedGeneralization` | 6 | 6 | 0 |
| `Research.Model.RecruitedRecombination` | 5 | 5 | 0 |
| `Research.Model.RecruitedContextPrediction` | 7 | 7 | 0 |
| `Research.Model.RecruitedForecastGrowth` | 5 | 5 | 0 |
| `Research.Model.RecruitedForecastReplacement` | 6 | 6 | 0 |
| `Research.Model.RecruitedUniqueCover` | 7 | 7 | 0 |
| `Research.Model.RecruitedContextualCover` | 6 | 6 | 0 |
| `Research.Model.RecruitedContinualCover` | 5 | 5 | 0 |
| `Research.Model.RecruitedSaturatedCover` | 6 | 6 | 0 |
| `Research.Model.RecruitedPoolScaling` | 6 | 6 | 0 |
| `Research.Model.RecruitedLearnedRelay` | 6 | 6 | 0 |
| `Research.Model.RecruitedExclusiveRelay` | 6 | 6 | 0 |
| `Research.Model.RecruitedRelayExchange` | 5 | 5 | 0 |
| `Research.Model.RecruitedRelayCycle` | 5 | 5 | 0 |
| `Research.Model.RecruitedRelayFeedback` | 5 | 5 | 0 |
| `Research.Model.RecruitedPrefixFeedback` | 5 | 5 | 0 |
| `Research.Model.RecruitedAmbiguousFeedback` | 5 | 5 | 0 |
| `Research.Model.RecruitedSharedSlotCycle` | 5 | 5 | 0 |
| `Research.Model.RecruitedRankedSlotCycle` | 5 | 5 | 0 |
| `Research.Model.PaddleBall` | 5 | 5 | 0 |
| `Research.Model.PaddlePlasticity` | 3 | 3 | 0 |
| `Research.Model.PaddleForecast` | 6 | 6 | 0 |
| `Research.Model.PaddleMotor` | 6 | 6 | 0 |
| `Research.Model.PaddleTracking` | 3 | 3 | 0 |
| `Research.Model.PaddleIntercept` | 4 | 4 | 0 |
| `Research.Model.PaddleRally` | 4 | 0 | 4 |
| `Research.GuiHomeostasis` | 2 | 0 | 2 |
| `Research.Model.Discovery` | 4 | 0 | 4 |
| `Research.Model.FiniteLoop` | 5 | 0 | 5 |
| `Research.Model.FrozenGraph` | 0 | 0 | 0 |
| `Research.Model.Grounding` | 12 | 7 | 5 |
| `Research.Model.PairedMotor` | 12 | 9 | 3 |
| `Research.Model.Observation` | 9 | 0 | 9 |
| `Research.Model.FrozenPrograms` | 0 | 0 | 0 |
| `Research.Model.GuiNavigation` | 6 | 0 | 6 |
| `Research.Model.GuiRouting` | 7 | 0 | 7 |
| `Research.Model.GuiScaling` | 9 | 0 | 9 |
| `Research.NERVALink` | 8 | 3 | 5 |
| **Summe** | **485** | **278** | **207** |

---

## 4 Die neun Kategorien

Jede Aussage in dieser Karte trägt eine Kategorie. Die Kategorie beantwortet die
Frage, *was für eine Art von Aussage* das ist — nicht, in welcher Datei sie steht.

| Kürzel | Kategorie | Bedeutung | Prüffrage | Beispiel |
|---|---|---|---|---|
| **DEF** | Definition | Was *ist* etwas? | Gibt es eine formale Definition? | `KM-012` G2 — Gedächtnis |
| **ASM** | Annahme | Was wird vorausgesetzt? | Steht die Annahme in `research/assumptions/`? | `KM-146` A2 |
| **LAW** | Allgemeines Gesetz | Was gilt *immer*? | Gilt es ohne weitere Annahmen? | `KM-006` Erreichbarkeit ist lokal abgeschlossen |
| **NEC** | Notwendige Bedingung | Was muss gelten, damit ein Ziel erreichbar ist? | Ist das Gegenstück (SUF oder IMP) auch belegt? | `KM-035` G5 setzt G2 voraus |
| **SUF** | Hinreichende Bedingung | Was *genügt*, damit ein Ziel erreicht ist? | Ist die Bedingung selbst überprüfbar? | `KM-067` `rho·peak ≥ theta` |
| **IMP** | Unmöglichkeitsnachweis | Was kann *nicht* gelten? | Ist der Widerlegungsgegenstand präzise benannt? | `KM-078` TAM speichert A nicht dauerhaft |
| **HYP** | Offene Hypothese | Was vermutet, aber unbewiesen ist? | Ist die Widerlegungsschwelle angebbar? | `KM-131` Kanalzuordnung kann emergieren |
| **MEC** | Mechanismus | Welche konkrete lokale Regel erfüllt eine notwendige Bedingung? | Ist die notwendige Bedingung referenziert? | `KM-121` Spurenerhaltung |
| **LEM** | Hilfssatz | Welcher Zwischenschritt trägt eine Aussage? | Wird er je einzeln geführt? **Nein** — je Modul gezählt. | 207 Stück |

### Die Nichtentartung der Kategorien

Damit die Karte keine neuen trivialen Aussagen aufnimmt, gilt je Kategorie:

- **NEC** ohne **SUF** oder **IMP** ist unvollständig: eine notwendige
  Bedingung ohne Gegenstück ist keine Information.
- **SUF** muss die Bedingung *quantitativ* fassen. Ein „unter bestimmten
  Bedingungen gelingt es" ist keine hinreichende Bedingung.
- **IMP** muss den Widerlegungsgegenstand so genau fassen, dass der
  Unmöglichkeitssatz überprüfbar bleibt.
- **HYP** ist kein Beweis und wird nirgends als Beleg verwendet. Sie steht
  deshalb immer am Ende einer Kette, nie am Anfang.
- **DEF** und **ASM** dürfen nicht dasselbe sein: eine Annahme, die als
  Definition getarnt wird, würde das Ziel als Voraussetzung unterstellen —
  was SPEC §7 verbietet.

---

## 5 Die Einträge Ebene für Ebene

Die folgenden Abschnitte listen alle 334 Einträge. Die Reihenfolge innerhalb einer
Ebene ist thematisch, nicht alphabetisch; die Ebene selbst ist die
Gliederung, weil sie den Erkenntnisstand von unten nach oben abbildet.

Jeder Eintrag nennt:

- **Lean:** den bewiesenen Satz (oder das Modul, in dem er steht),
- **Geltung:** für welche Systeme die Aussage gilt,
- **Annahmen:** die `A#` aus `research/assumptions/`, unter denen sie gilt,
- **Ziele:** die `G0` … `G7`, um die es geht,
- **Hängt ab von:** die `KM-###`, aus denen sie folgt,
- **Status:** *bewiesen*, *offen* oder *widerlegt*,
- **NERVA:** was sich in der praktischen Entwicklung ändert, wenn das gilt.

<!-- BEGIN: generierter Teil — nicht von Hand bearbeiten -->

### 5.1 Mathematische Grundlagen

*Was ist ein System, ein Zustand, ein Übergang, eine lokale Regel?*

**Lean-Module:** `Research.Framework`

**Quellen:** `research/lean/Research/Framework.lean`

**KM-001 · DEF · Der Systembegriff**

> Ein System ist eine Zustandsmenge, ein Anfangszustand, ein elementarer Schritt, eine Reizmessung, eine interne Repräsentation, ein Gedächtnis und eine Antwortfunktion.

*Lean:* `Research.System` · *Geltung:* Der Rahmen selbst; unabhängig von jeder Lernregel. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Signatur von `advance` hat bewusst keinen Platz für eine externe Bewertung. Damit sind R1-R4, R6 und R8 strukturell nicht darstellbar statt geprüft.

**KM-002 · DEF · Der elementare Schritt**

> `advance : State → Obs → State` ist der einzige Ort, an dem sich der Zustand ändert. Es gibt keine zweite, globale Zustandsänderung.

*Lean:* `Research.System.advance` · *Geltung:* Der Rahmen. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Verhindert, dass Außenstehendes (Belohnung, Label) in das System gelangt.

**KM-003 · DEF · Die Reizmessung**

> `reading : Obs → ℝ` gehört zur *Umwelt*, nicht zum System: der Reiz wird gemessen, nicht vom System erzeugt.

*Lean:* `Research.System.reading` · *Geltung:* Der Rahmen. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Trennt Umgebungsrauschen systematisch von der internen Dynamik.

**KM-004 · DEF · Erreichbarkeit**

> `Reachable st` bedeutet: es gibt eine Reizfolge, die `st` erzeugt. Die Sollzustände quantifizieren über *alle* solchen Zustände.

*Lean:* `Research.System.Reachable` · *Geltung:* Der Rahmen; Definition von A3. · *Annahmen:* A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* — · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Verhindert, dass ein Sollzustand durch einen günstigen Moment erfüllt wird.

**KM-005 · DEF · Die lokale Regel**

> `LocalRule` bündelt, was eine lokale Lernregel strukturell ist: eine Funktion von präsynaptischer Aktivität, postsynaptischer Aktivität und eigenem Gewicht.

*Lean:* `Research.System.LocalRule` · *Geltung:* Der Rahmen. · *Annahmen:* A6 Lokalität · *Ziele:* — · *Hängt ab von:* KM-001 · *Status:* bewiesen

*NERVA:* Formale Fassung von R5/R6/R8.

**KM-006 · LAW · Erreichbarkeit ist lokal abgeschlossen**

> Ist `st` erreichbar, so ist auch `advance st o` erreichbar. Damit genügt es, Eigenschaften an lokalen Schritten zu zeigen, um sie über alle Reizfolgen auszuweisen.

*Lean:* `Research.System.reachable_advance` · *Geltung:* Jedes `Research.System`; ohne weitere Annahmen. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Die Brücke von der globalen zur lokalen Analyse — der Kern von SPEC §6.

**KM-007 · LAW · Der Anfangszustand und jede Reizfolge sind erreichbar**

> Der Anfangszustand und das Ergebnis jeder Reizfolge sind erreichbar.

*Lean:* `Research.System.reachable_initial` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Sichert, dass die Anfangslage nicht außerhalb der Betrachtung liegt.

**KM-140 · ASM · A3 — Erreichbarkeit umfasst alle Reizfolgen**

> `System.Reachable st` bedeutet: es gibt *irgendeine* Reizfolge, die `st` erzeugt. Die Sollzustände quantifizieren über alle solchen Zustände.

*Geltung:* Definitionsentscheidung; betrifft alle Sollzustände. · *Annahmen:* A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* — · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Verhindert, dass ein Ziel durch einen günstigen Moment erfüllt wird.

**KM-141 · ASM · A8 — Keine externe Bewertung im Lernpfad**

> `advance : State → Obs → State` hat keinen Platz für Fehlersignal, Belohnung oder Label; die Abwesenheit ist *strukturell*.

*Geltung:* Der Rahmen; fundamental. · *Annahmen:* A8 keine externe Bewertung · *Ziele:* — · *Hängt ab von:* KM-002 · *Status:* bewiesen

*NERVA:* R1-R4, R6, R8 in der Bibliotheksverifikation nachgewiesen.

### 5.2 Funktionale Sollzustände

*Was bedeutet Gedächtnis, Lernen, Vorhersage, Generalisierung?*

**Lean-Module:** `Research.Goals`

**Quellen:** `research/lean/Research/Goals.lean`

**KM-010 · DEF · G0 — Stabilität**

> Die Ausgabe des Systems ist über alle erreichbaren Zustände beschäftigt.

*Lean:* `Research.G0` · *Geltung:* Jedes `Research.System`; die Schranke `B` ist ein Parameter. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Ohne beschäftigte Dynamik ist das Netz nicht dauerhaft einsatzbereit.

**KM-011 · DEF · G1 — Repräsentation**

> Es gibt zwei Reize, die das System intern unterscheidet: ihre Repräsentationen liegen um mindestens `gap` auseinander.

*Lean:* `Research.G1` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Voraussetzung für jede inhaltliche Fähigkeit.

**KM-012 · DEF · G2 — Gedächtnis**

> Der Gedächtnisinhalt des Kanals `k` ändert sich erfahrungsabhängig um mindestens `d` *und* die Änderung überdauert eine Fortsetzung (`persists`).

*Lean:* `Research.G2` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Ohne `persists` wäre bereits jede Zustandsänderung ein 'Gedächtnis'.

**KM-013 · DEF · G3 — Assoziation**

> Zwei Reizumgebungen werden selektiv verknüpft: jede belastet genau einen Gedächtniskanal, und die Antwort auf einen Reiz enthält den Inhalt des passenden Kanals.

*Lean:* `Research.G3` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G3 Assoziation · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Kern der Assoziationsfähigkeit von NERVA.

**KM-014 · DEF · G4 — Vorhersage**

> Die Antwort des Systems auf den *nächsten* Reiz weicht höchstens um `err` von der tatsächlichen Fortsetzung ab.

*Lean:* `Research.G4` · *Geltung:* Jedes `Research.System`; setzt beschäftigte Reizmessung voraus. · *Annahmen:* A4 endliche Meßbarkeit · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Die nötige Grundlage für antizipierendes Verhalten.

**KM-015 · DEF · G5 — Kontinuierliches Lernen**

> Neue Information wird erworben, ohne bestehende Information zu verlieren.

*Lean:* `Research.G5` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Das Ziel, an dem NERVA in der Praxis gemessen wird.

**KM-016 · DEF · G6 — Generalisierung**

> Ein unbekannter Reiz wird strukturell näher an einem bekannten als an einem anderen repräsentiert.

*Lean:* `Research.G6` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G6 Generalisierung · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Der Schritt von Merken zu Verstehen.

**KM-017 · DEF · G7 — Rekombination**

> Die Antwort auf eine Kombination zweier bekannter Reizumgebungen setzt sich aus den Einzelantworten zusammen.

*Lean:* `Research.G7` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-004 · *Status:* bewiesen

*NERVA:* Der Weg von erlernten Bestandteilen zu neuer Ganzheit.

**KM-018 · DEF · Lokalität (Meilensteinform)**

> Es gibt *eine* Regel `f` für alle Kanäle: die Änderung des Gedächtniskanals `k` ist `f (präsynaptisch, postsynaptisch, eigenes Gewicht)`.

*Lean:* `Research.Locality` · *Geltung:* Jedes `Research.System` mit gewählten `pre`, `post`, `f`. · *Annahmen:* A6 Lokalität · *Ziele:* — · *Hängt ab von:* KM-002 · *Status:* bewiesen

*NERVA:* Die mathematische Fassung von R5: keine aufgabenspezifischen Verbindungen.

**KM-019 · DEF · Skalenrelative Nichtentartung**

> Der Erwerb erreicht mindestens den Anteil `ε` einer Referenzskala `scale`: `gap ≥ ε · scale` mit `ε > 0`.

*Lean:* `Research.ScaleRelative` · *Geltung:* Die Meilensteinformulierung; unabhängig vom Modell. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Schließt aus, dass eine beliebig kleine Verbesserung als Erfolg zählt.

**KM-020 · DEF · Gemeinsamer Erwerb und gemeinsamer Abruf**

> Beide Assoziationen werden *nacheinander in derselben Lernhistorie* erworben und anschließend gemeinsam abgerufen.

*Lean:* `Research.JointAcquisition` · *Geltung:* Die Meilensteinformulierung. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Verschärfung, die der erste Meilenstein über die Definition von `Acquisition` vermissen ließ.

**KM-021 · DEF · Trennschärfe des Abrufs**

> Der Abruf des einen Inhalts wird durch den Abruf des anderen nicht verfälscht: jeder Inhalt ist exakt der Inhalt seines Kanals.

*Lean:* `Research.RetrievalSeparable` · *Geltung:* Die Meilensteinformulierung. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Trennt 'die Inhalte sind da' von 'die Inhalte sind unterscheidbar'.

**KM-022 · DEF · Kanalunabhängigkeit**

> Zwei Zustände, die sich nur im Gedächtnisinhalt von `k₂` unterscheiden, tragen nach einem Schritt denselben Inhalt von `k₁`.

*Lean:* `Research.ChannelIndependence` · *Geltung:* Jedes `Research.System`; **nicht** aus `Locality` ableitbar. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-018 · *Status:* bewiesen

*NERVA:* Die stärkere Forderung, die G3 und G5 tatsächlich brauchen (KM-082).

**KM-023 · DEF · Die Meilenstein-Prädikate**

> `Acquisition`, `Retention`, `Selectivity`, `Stability`, `Locality` fassen den ersten Meilenstein von SPEC §8 zusammen.

*Lean:* `Research.Acquisition` · *Geltung:* Die Meilensteinformulierung. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* KM-018 · *Status:* bewiesen

*NERVA:* Der Auftrag, an dem die Übertragbarkeit auf NERVA gemessen wird.

**KM-024 · LAW · G0 gilt lokal**

> Ist das System global stabil, so bleibt jeder einzelne lokale Schritt im stabilen Bereich.

*Lean:* `Research.G0.local_step` · *Geltung:* Jedes `Research.System` mit `G0 s B`. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-006, KM-010 · *Status:* bewiesen

*NERVA:* Macht Stabilität an lokalen Regeln prüfbar (F-6).

**KM-142 · ASM · A4 — Endliche Meßbarkeit der Reize**

> Jeder Reiz hat einen endlichen Messwert `reading : Obs → ℝ`.

*Geltung:* Betrifft alle quantitativen Aussagen, insbesondere G4. · *Annahmen:* A4 endliche Meßbarkeit · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-003 · *Status:* bewiesen

*NERVA:* Die Endlichkeit ist gegeben; die *Beschränktheit* ist eine Annahme über die Umwelt.

**KM-143 · ASM · A6 — Lokalität**

> Es gibt *eine* Regel für alle Kanäle; der Lernpfad sieht keine globalen Größen, Labels oder Bewertungen.

*Geltung:* Betrifft G3, G5 und den Meilenstein. · *Annahmen:* A6 Lokalität · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-018 · *Status:* bewiesen

*NERVA:* Formal überprüft für die isolierten Regeln; für die Kombination noch offen.

**KM-144 · ASM · A5 — Getrennte Kanäle**

> Eine Assoziation benötigt einen eigenen Kanal; zwei Kanäle unterscheiden sich (`k₁ ≠ k₂`) und der Lerndruck eines Kanals wird nicht von einem *fremden Reiz* ausgelöst.

*Geltung:* Betrifft G3, G5 und G7. · *Annahmen:* A5 getrennte Kanäle · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-052 · *Status:* bewiesen

*NERVA:* **Wichtig:** A5 trägt die *Unabhängigkeit der Lernprozesse* nicht (KM-082). Die inhaltliche Forderung ist `ChannelIndependence`.

### 5.3 Allgemeine Systemgesetze

*Welche Eigenschaften folgen unabhängig von einer konkreten Implementierung?*

**Lean-Module:** `Research.Necessary`, `Research.Dependencies`, `Research.Counterexamples`

**Quellen:** `research/lean/Research/Necessary.lean`, `research/lean/Research/Dependencies.lean`, `research/lean/Research/Counterexamples.lean`

**KM-030 · NEC · G0 begrenzt den Abstand von G1**

> Ist das System stabil mit Schranke `B` und repräsentiert es zwei Reize mit Abstand `gap`, so gilt `gap ≤ B`.

*Lean:* `Research.G0_G1_gap_le` · *Geltung:* Jedes `Research.System`; ohne Annahmen über den Lernmechanismus. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation · *Hängt ab von:* KM-010, KM-011 · *Status:* bewiesen

*NERVA:* Stabilität und Repräsentation sind nicht unabhängig wählbar.

**KM-031 · NEC · G0 begrenzt die Gedächtnisstärke**

> Aus `G0 s B` und `G2 s d` folgt `d ≤ B`.

*Lean:* `Research.G0_G2_gap_le` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-010, KM-012 · *Status:* bewiesen

*NERVA:* Ein zu enges Stabilitätsband erlaubt kein Gedächtnis.

**KM-032 · NEC · G0 begrenzt den Lernfortschritt**

> Aus `G0 s B` und `G5 s gap` folgt `gap ≤ B`.

*Lean:* `Research.G0_G5_gap_le` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G0 Stabilität, G5 kontinuierliches Lernen · *Hängt ab von:* KM-010, KM-015 · *Status:* bewiesen

*NERVA:* Lernen und Stabilität teilen sich dieselbe Schranke.

**KM-033 · NEC · Gedächtnis erfordert eine erreichbare Zustandsänderung**

> Ist `G2 s d` erfüllt, so gibt es einen erreichbaren Zustand, dessen Gedächtnisinhalt sich vom Anfangszustand unterscheidet.

*Lean:* `Research.G2_requires_reachable_change` · *Geltung:* Jedes `Research.System`; benötigt die Definition von A3. · *Annahmen:* A3 Erreichbarkeit umfasst alle Reizfolgen · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-004, KM-012 · *Status:* bewiesen

*NERVA:* Die `persists`-Klausel ist nicht Kosmetik (X-2).

**KM-034 · NEC · G4 legt eine Randbedingung an die Umwelt fest**

> Aus `G0 s B` und `G4 s err gap` folgt: die Reizmessungen der Umgebung müssen beschäftigt sein, mit `|reading next| ≤ B + err`.

*Lean:* `Research.G4_reading_bound` · *Geltung:* Jedes `Research.System`; setzt endliche Meßbarkeit voraus. · *Annahmen:* A4 endliche Meßbarkeit · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* KM-010, KM-014 · *Status:* bewiesen

*NERVA:* Vorhersage ist ohne *boundedness* der Umwelt nicht formulierbar.

**KM-035 · NEC · Kontinuierliches Lernen setzt Gedächtnis voraus**

> Aus `G5 s gap` folgt `G2 s gap`.

*Lean:* `Research.G5_implies_G2` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-012, KM-015 · *Status:* bewiesen

*NERVA:* Ohne bestehendes Gedächtnis gibt es nichts zu erweitern.

**KM-036 · NEC · Kontinuierliches Lernen setzt Repräsentation voraus**

> Aus `G5 s gap` folgt `G1 s gap`.

*Lean:* `Research.G5_implies_G1` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-011, KM-015 · *Status:* bewiesen

*NERVA:* Lernen setzt voraus, dass das Gelernte unterscheidbar ist.

**KM-037 · NEC · Assoziation setzt Repräsentation voraus**

> Aus `G3 s gap` folgt `G1 s gap`.

*Lean:* `Research.G3_implies_G1` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* KM-011, KM-013 · *Status:* bewiesen

*NERVA:* Verknüpfung setzt unterscheidbare Bausteine voraus.

**KM-038 · NEC · Assoziation setzt ein Gedächtnis voraus**

> Aus `G3 s gap` folgt: es gibt eine erreichbare Umgebung, in der `G2` gilt.

*Lean:* `Research.G3_implies_G2_exists` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* KM-012, KM-013 · *Status:* bewiesen

*NERVA:* Assoziation ist eine *Änderung* von Gedächtnis, nicht dessen Ersatz.

**KM-039 · NEC · Vorhersage setzt Repräsentation voraus**

> Aus `G4 s err gap` folgt `G1 s gap`.

*Lean:* `Research.G4_implies_G1` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* KM-011, KM-014 · *Status:* bewiesen

*NERVA:* Vorhersagen setzt voraus, dass der nächste Reiz intern unterscheidbar ist.

**KM-040 · NEC · Generalisierung setzt Repräsentation voraus**

> Aus `G6 s gap` folgt `G1 s gap`.

*Lean:* `Research.G6_implies_G1` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G6 Generalisierung · *Hängt ab von:* KM-011, KM-016 · *Status:* bewiesen

*NERVA:* Ohne internen Merkmalsraum gibt es keine Ähnlichkeit.

**KM-041 · NEC · Rekombination setzt Repräsentation voraus**

> Aus `G7 s err gap` folgt `G1 s gap`.

*Lean:* `Research.G7_implies_G1` · *Geltung:* Jedes `Research.System`. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* KM-011, KM-017 · *Status:* bewiesen

*NERVA:* Superposition setzt unterscheidbare Bestandteile voraus.

**KM-042 · LAW · Stabilität impliziert eine lokale Gewichtsschranke**

> Ist das System stabil, so ändert sich der Gedächtnisinhalt eines erreichbaren Kanals pro Schritt um höchstens `2B`.

*Lean:* `Research.G0_local_update_bound` · *Geltung:* Jedes `Research.System` mit `G0 s B`. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-006, KM-010 · *Status:* bewiesen

*NERVA:* Stabilität ist global, aber lokal prüfbar — der Schritt zur Übertragbarkeit.

**KM-043 · LAW · Stabilität impliziert eine lokale Ausgabeschranke**

> Ist das System stabil, so bleibt die Ausgabe jedes erreichbaren Zustands bei `B`.

*Lean:* `Research.G0_local_readout_bound` · *Geltung:* Jedes `Research.System` mit `G0 s B`. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-006, KM-010 · *Status:* bewiesen

*NERVA:* Die Ausgabeseite derselben Brücke.

**KM-044 · LAW · Lokalität schließt direkte Kanalkreuzrede aus**

> Sind präsynaptische Aktivität, postsynaptische Aktivität und eigenes Gewicht gleich, so ist die Aktualisierung des Kanals gleich. Eine Regel, die `k₂` *als Argument* sieht, erfüllt `Locality` nicht.

*Lean:* `Research.Locality_no_cross_talk` · *Geltung:* Jedes `Research.System` mit `Locality`. · *Annahmen:* A6 Lokalität · *Ziele:* — · *Hängt ab von:* KM-018 · *Status:* bewiesen

*NERVA:* Macht 'der Mechanismus ist lokal' zu einer prüfbaren Eigenschaft. **Achtung:** die Aussage gilt nur für *direkte* Kreuzrede (F-8, F-11).

**KM-045 · LAW · Lokalität bestimmt die Aktualisierung vollständig**

> Die Änderung eines Kanals ist eine Funktion der drei lokalen Größen — und nichts sonst.

*Lean:* `Research.Locality_update_determined` · *Geltung:* Jedes `Research.System` mit `Locality`. · *Annahmen:* A6 Lokalität · *Ziele:* — · *Hängt ab von:* KM-018 · *Status:* bewiesen

*NERVA:* Die zweite Hälfte der Folgesätze aus `Locality`.

**KM-046 · LAW · Die Abhängigkeiten zwischen den Zielen sind azyklisch**

> Die acht Abhängigkeiten zwischen G0-G7 bilden einen azyklischen Graphen; es gibt keine zyklische Begründung zwischen den Zielen.

*Lean:* `Research.dependencyEdges_acyclic` · *Geltung:* Die Zielprädikate als abstrakte Implikationen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G1 Repräsentation, G2 Gedächtnis, G3 Assoziation, G4 Vorhersage, G5 kontinuierliches Lernen, G6 Generalisierung, G7 Rekombination · *Hängt ab von:* KM-035, KM-036, KM-037, KM-038, KM-039, KM-040, KM-041 · *Status:* bewiesen

*NERVA:* Erlaubt, die Ziele in einer Reihenfolge zu bearbeiten statt zyklisch.

**KM-047 · IMP · Eine konstante Antwort repräsentiert nichts**

> Ein System mit konstanter Antwort erfüllt G1 nicht, unabhängig vom gewählten Abstand.

*Lean:* `Research.constant_response_no_G1` · *Geltung:* Jedes `Research.System` mit konstanter Antwortfunktion. · *Annahmen:* — · *Ziele:* G1 Repräsentation · *Hängt ab von:* KM-011 · *Status:* bewiesen

*NERVA:* Die Randbedingung, an der sich 'es hat gelernt' messen lässt.

**KM-048 · IMP · Ein eingefrorenes Gedächtnis ist kein Gedächtnis**

> Ein System, dessen Gedächtnis sich nie ändert, erfüllt G2 nicht.

*Lean:* `Research.frozen_memory_no_G2` · *Geltung:* Jedes `Research.System` mit konstantem Gedächtnis. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-012 · *Status:* bewiesen

*NERVA:* Trennt 'das System hat Speicher' von 'das System nutzt ihn'.

**KM-049 · IMP · Das unbewegliche System erfüllt weder G1 noch G2**

> Ein System mit einem einzigen Zustand ist stabil, erfüllt aber weder G1 noch G2.

*Lean:* `Research.rigid_not_G1` · *Geltung:* Das konkrete System `rigidSystem`. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* KM-047, KM-048 · *Status:* bewiesen

*NERVA:* Zeigt: die Rahmenbedingungen allein sind kein Funktionalitätsnachweis (X-1).

**KM-050 · IMP · Das brüchige System erfüllt G2 nicht**

> Ein System, dessen Repräsentation mit jedem Reiz alterniert, erfüllt G2 nicht: es ändert sich, aber die Änderung überdauert keine Fortsetzung.

*Lean:* `Research.brittle_not_G2` · *Geltung:* Das konkrete System `brittleSystem`. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-012 · *Status:* bewiesen

*NERVA:* Begründet die `persists`-Klausel in G2 (X-2).

**KM-051 · IMP · Das wachsende System erfüllt G0 nicht**

> Ein System, dessen Zustand mit jedem Reiz wächst, besitzt keine Schranke `B`.

*Lean:* `Research.growing_not_G0` · *Geltung:* Das konkrete System `growingSystem`. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-010 · *Status:* bewiesen

*NERVA:* Die mathematische Begründung dafür, dass NERVA Schranken braucht (X-3).

**KM-052 · IMP · Gleichförmige Aktualisierung kann nicht assoziieren**

> Wenn alle Gedächtniskanäle denselben Wert tragen, ist die naive Selektivitätsbedingung erfüllt, ohne dass zwei Erfahrungen existieren.

*Lean:* `Research.uniform_update_no_selectivity` · *Geltung:* Jedes `Research.System` mit gleichförmiger Kanalaktualisierung. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-013 · *Status:* bewiesen

*NERVA:* Begründet die verschärfte Formulierung von `Selectivity` (X-4, F-5).

### 5.4 Mathematische Systemmodelle

*Wie verhalten sich konkrete Kombinationen von Regeln?*

**Lean-Module:** `Research.Model.TwoAssociation`, `Research.Model.SoftLanding`, `Research.Model.Sequential`, `Research.Model.Horizon`, `Research.Model.Coupling`, `Research.Model.PoolProjection`, `Research.Model.Combined`, `Research.Model.RecruitedNetwork`, `Research.Model.RecruitedEvaluation`, `Research.Model.RecruitedProtection`, `Research.Model.Grounding`, `Research.Model.PairedMotor`

**Quellen:** `research/lean/Research/Model/TwoAssociation.lean`, `research/lean/Research/Model/SoftLanding.lean`, `research/lean/Research/Model/Sequential.lean`, `research/lean/Research/Model/Horizon.lean`, `research/lean/Research/Model/Coupling.lean`, `research/lean/Research/Model/PoolProjection.lean`, `research/lean/Research/Model/Combined.lean`, `research/lean/Research/Model/RecruitedNetwork.lean`, `research/lean/Research/Model/RecruitedEvaluation.lean`, `research/lean/Research/Model/RecruitedProtection.lean`, `research/lean/Research/Model/Grounding.lean`, `research/lean/Research/Model/PairedMotor.lean`

**KM-060 · DEF · Das Zwei-Assoziations-Modell (TAM)**

> Das kleinste Modell, das den ersten Meilenstein trägt: zwei Gedächtniskanäle, eine BCM-artige Lernregel, eine harte Klemmung.

*Lean:* `Research.Tam.system` · *Geltung:* Nur das TAM; nicht NERVA. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle · *Ziele:* — · *Hängt ab von:* KM-001 · *Träger:* 30 Hilfssätze · *Status:* bewiesen

*NERVA:* Das mathematische Grundlagenmodell des Forschungsbereichs.

**KM-061 · DEF · Die BCM-artige Lernregel des TAM**

> `delta = eta · drive · (spur − theta)`, anschließend auf `[0, wMax]` geklemmt. Der Lerndruck ist positiv oberhalb und negativ unterhalb der Depressionsschwelle `theta`.

*Lean:* `Research.Tam.State.delta` · *Geltung:* Nur das TAM. · *Annahmen:* A1 zulässige Parameter · *Ziele:* — · *Hängt ab von:* KM-060 · *Status:* bewiesen

*NERVA:* Das Modell, in dem der Meilenstein und seine Grenzen untersucht werden.

**KM-062 · LAW · Der postsynaptische Antrieb ist positiv**

> Der Antrieb `traceA·wA + traceB·wB + d` ist unter der Invariante strikt positiv; das Vorzeichen des Lerndrucks wird allein durch `spur − theta` bestimmt.

*Lean:* `Research.Tam.drive_pos` · *Geltung:* Nur das TAM; unter `Params.Valid` und der Zustandsinvariante. · *Annahmen:* A1 zulässige Parameter · *Ziele:* — · *Hängt ab von:* KM-060, KM-061 · *Status:* bewiesen

*NERVA:* Trennt die Rolle der Schwelle von der Rolle des Antriebs.

**KM-063 · LAW · Die Invarianten des TAM**

> Über alle erreichbaren Zustände bleiben Spur, Gewicht und Gewichtsgrenzen in ihren Schranken.

*Lean:* `Research.Tam.inv_reachable` · *Geltung:* Nur das TAM; alle Reizfolgen. · *Annahmen:* A1 zulässige Parameter · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-060 · *Träger:* 8 Hilfssätze · *Status:* bewiesen

*NERVA:* Die formale Grundlage dafür, dass das Modell stabil ist.

**KM-064 · LAW · Die Schranken des TAM**

> Gedächtnisinhalt, Ausgabe und Antwort des TAM sind durch `wMax` beschäftigt.

*Lean:* `Research.Tam.mem_le` · *Geltung:* Nur das TAM; erreichbare Zustände. · *Annahmen:* A1 zulässige Parameter · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-063 · *Status:* bewiesen

*NERVA:* G0 des Modells in quantitativer Form.

**KM-065 · LAW · Das TAM erfüllt Lokalität**

> Es gibt *eine* Regel für alle Kanäle; der Lernpfad sieht keine globale Größe, kein Label, keine Belohnung.

*Lean:* `Research.Tam.tam_locality` · *Geltung:* Nur das TAM. · *Annahmen:* A6 Lokalität · *Ziele:* — · *Hängt ab von:* KM-018, KM-060 · *Status:* bewiesen

*NERVA:* Das TAM erfüllt die Rahmenbedingung R5 — und scheitert trotzdem an Kanalunabhängigkeit (KM-082).

**KM-066 · IMP · Unter `rho·peak < theta` scheitert die Erhaltung**

> Fällt die Spur der zuerst gelernten Assoziation unter die Depressionsschwelle, so wird der Kanal beim Erwerb der zweiten Assoziation deprimiert; der Meilenstein ist in diesem Fall **nicht** erfüllbar.

*Lean:* `Research.Tam.run_ab_wA_lt` · *Geltung:* Nur das TAM; unter `Params.Valid`. · *Annahmen:* A1 zulässige Parameter · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-060, KM-061 · *Status:* bewiesen

*NERVA:* Die Erhaltung ist an eine *quantitative* Randbedingung geknüpft, nicht an das Prinzip (F-2).

**KM-067 · SUF · Unter `rho·peak ≥ theta` gelingt die Erhaltung**

> Erreicht die Spur der ersten Assoziation die Depressionsschwelle, so überlebt ihr Kanal den Erwerb der zweiten Assoziation.

*Lean:* `Research.Tam.run_ab_wA_ge` · *Geltung:* Nur das TAM; unter `Params.Valid`. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-066 · *Status:* bewiesen

*NERVA:* Die hinreichende Seite derselben Bedingung.

**KM-068 · SUF · Der erste Meilenstein ist erfüllbar**

> Es gibt Parameter, unter denen ein lokal lernendes System zwei unabhängige Assoziationen nacheinander erwirbt und gemeinsam abruft.

*Lean:* `Research.Tam.milestone_two_association` · *Geltung:* Nur das TAM; unter `Params.Valid` und `rho·peak ≥ theta`. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle, A6 Lokalität · *Ziele:* G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-019, KM-023, KM-065, KM-067 · *Träger:* 6 Hilfssätze · *Status:* bewiesen

*NERVA:* Der erste Meilenstein von SPEC §8 in quantifizierter Form.

**KM-069 · SUF · Der Meilenstein mit konkretem Parameterset**

> Für `eta=1, rho=1/2, peak=1, theta=1/2, d=1, wMax=1` ist der Meilenstein erfüllt.

*Lean:* `Research.Tam.milestone_concrete` · *Geltung:* Nur das TAM; ein konkretes Parameterset. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle · *Ziele:* G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-068 · *Status:* bewiesen

*NERVA:* Macht die Erhaltungsbedingung numerisch überprüfbar.

**KM-070 · LAW · Die weiche Landung trägt denselben Meilenstein**

> Ersetzt man die harte Klemmung durch die weiche Landung der Produktivbibliothek (`NERVA.softUpdate`), so bleibt der Meilenstein unter derselben Einzelannahme `rho·peak ≥ theta` bestehen.

*Lean:* `Research.Tam.soft_milestone` · *Geltung:* Nur das TAM mit weicher Landung. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle, A6 Lokalität · *Ziele:* G0 Stabilität, G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-068 · *Träger:* 12 Hilfssätze · *Status:* bewiesen

*NERVA:* Entscheidend für die Übertragbarkeit: der Meilenstein ist kein Artefakt der Klemm-Modellierung (F-3).

**KM-071 · LAW · Die weiche Landung erhält die Schranken**

> Die weiche Landung hält die Gewichte in ihren Grenzen und erhält die Stabilität des Modells.

*Lean:* `Research.Tam.soft_stability` · *Geltung:* Nur das TAM mit weicher Landung. · *Annahmen:* A1 zulässige Parameter · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-063 · *Status:* bewiesen

*NERVA:* G0 des Modells unter der Regel der Produktivbibliothek.

**KM-072 · IMP · Die weiche Landung erreicht die obere Schranke nie**

> Unter der weichen Landung ist die obere Gewichtsschranke unerreichbar.

*Lean:* `Research.Tam.softUpdate_lt_max` · *Geltung:* Die Regel `NERVA.softUpdate` für beliebige Schranken. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-070 · *Status:* bewiesen

*NERVA:* Der verbleibende Spielraum für strukturelle Plastizität (F-4, M-7).

**KM-073 · LAW · Ohne Lerndruck bleibt ein Kanal unverändert**

> Ohne Lerndruck bleibt das Gewicht eines Kanals exakt unverändert; die weiche Landung wirkt nicht *revitalisierend*.

*Lean:* `Research.Tam.softUpdate_at_zero_nonpos` · *Geltung:* Nur das TAM mit weicher Landung. · *Annahmen:* A1 zulässige Parameter · *Ziele:* — · *Hängt ab von:* KM-070 · *Status:* bewiesen

*NERVA:* Die Grundlage der Kreuzrede-Ausschlüsse in `Selectivity`.

**KM-074 · SUF · Beide Assoziationen aus *einer* Lernhistorie**

> Es gibt Parameter, unter denen beide Assoziationen nacheinander in derselben Lernhistorie erworben, anschließend gemeinsam abgerufen und dabei kanalrein getrennt werden.

*Lean:* `Research.Tam.milestone_joint` · *Geltung:* Nur das TAM; unter `Params.Valid` und `rho·peak ≥ theta`. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle, A6 Lokalität · *Ziele:* G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-020, KM-021, KM-068 · *Träger:* 8 Hilfssätze · *Status:* bewiesen

*NERVA:* Schließt die Lücke, dass der ursprüngliche Meilenstein den Erwerb von B aus dem *Anfangszustand* bewies, nicht aus der Historie nach A.

**KM-075 · SUF · Der gemeinsame Meilenstein mit skalenrelativer Schwelle**

> Für die Meilensteinparameter erreicht der Erwerb die Hälfte der Spuramplitude (`ε = 1/2`) — eine feste Größe relativ zum Signal, nicht eine beliebig kleine Verbesserung.

*Lean:* `Research.Tam.milestone_joint_concrete` · *Geltung:* Nur das TAM; ein konkretes Parameterset. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle · *Ziele:* G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-019, KM-074 · *Status:* bewiesen

*NERVA:* Schließt die Lücke der frei wählbaren Erfolgsschwellen.

**KM-076 · LAW · Der Depressionsdruck kippt unterhalb der Schwelle**

> Liegt die Spur des Kanals A unter der Depressionsschwelle, so ist der Lerndruck auf A negativ; liegt sie hinreichend weit darunter, ist er mindestens `− eta·d·theta/2`.

*Lean:* `Research.Tam.abSeq_pressure_neg` · *Geltung:* Nur das TAM; unter `Params.Valid`. · *Annahmen:* A1 zulässige Parameter · *Ziele:* — · *Hängt ab von:* KM-061, KM-062 · *Status:* bewiesen

*NERVA:* Der erste Schritt zum zwangsläufigen Vergessen (KM-078).

**KM-077 · LAW · Das Gewicht fällt linear gegen null**

> Ab dem Punkt, an dem der Spur die Hälfte der Schwelle unterschreitet, fällt `wA` in jedem weiteren B-Schritt um mindestens `eta·d·theta/2` und bleibt bei null.

*Lean:* `Research.Tam.abSeq_wA_bound` · *Geltung:* Nur das TAM; unter `Params.Valid` und `theta > 0`. · *Annahmen:* A1 zulässige Parameter, A9 positive Depressionsschwelle · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-076 · *Träger:* 4 Hilfssätze · *Status:* bewiesen

*NERVA:* Die quantitative Form des Vergessens.

**KM-078 · IMP · Das TAM speichert A nicht dauerhaft**

> Unter `theta > 0` gibt es zu jedem positiven Schwellwert eine Fortsetzung, unter der der Inhalt des Kanals A darunter fällt; der Gedächtnisinhalt erreicht sogar exakt null.

*Lean:* `Research.Tam.tam_no_durable_retention_A` · *Geltung:* Nur das TAM; unter `Params.Valid` und `theta > 0`. · *Annahmen:* A1 zulässige Parameter, A9 positive Depressionsschwelle · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-076, KM-077 · *Träger:* 6 Hilfssätze · *Status:* bewiesen

*NERVA:* Die Erhaltung des Meilensteins gilt für *einen* Schritt, nicht für die Zeit. Das ist eine Grenze des Modells, kein Fehler (F-10).

**KM-079 · LAW · Der Antrieb wächst streng mit dem fremden Kanal**

> Der postsynaptische Antrieb ist monoton im Gewicht `wB` des anderen Kanals und bei positiver Spur sogar streng monoton.

*Lean:* `Research.Tam.drive_strict_wB` · *Geltung:* Nur das TAM; die Kopplung ist symmetrisch. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* KM-062 · *Status:* bewiesen

*NERVA:* Die quantifizierte Ursache der Kanalkopplung (KM-082).

**KM-080 · LAW · Die Aktualisierung von Kanal A folgt Kanal B**

> Die begrenzte Aktualisierung von `wA` ist monoton in `wB` und streng monoton, solange beide Rohwerte strikt zwischen den Schranken liegen.

*Lean:* `Research.Tam.updateA_strict` · *Geltung:* Nur das TAM. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* KM-079 · *Status:* bewiesen

*NERVA:* Die Kopplung wirkt sich messbar auf die Aktualisierung aus.

**KM-081 · IMP · Die Kanäle des TAM sind gekoppelt**

> Zwei Zustände, die sich ausschließlich im Gewicht `wB` unterscheiden, führen zu verschiedenen Aktualisierungen von `wA` (`1/2` gegen `3/4`).

*Lean:* `Research.Tam.milestone_update_coupled` · *Geltung:* Nur das TAM; bei den Meilensteinparametern. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-079, KM-080 · *Status:* bewiesen

*NERVA:* Das formale Gegenbeispiel X-5.

**KM-082 · IMP · Das TAM erfüllt Kanalunabhängigkeit nicht**

> Das TAM erfüllt `Locality` und verletzt dennoch `ChannelIndependence`.

*Lean:* `Research.Tam.locality_not_sufficient` · *Geltung:* Nur das TAM; bei den Meilensteinparametern. · *Annahmen:* A6 Lokalität · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-065, KM-081 · *Status:* bewiesen

*NERVA:* Die Antwort auf die offene Frage: Lokalität schließt *indirekte* Wechselwirkungen über die postsynaptische Aktivität nicht aus (F-8, F-11).

**KM-083 · LAW · Der Spurabfall der Bibliothek ist der des Modells**

> `NERVA.decayFactor` liegt in `(0,1]`, ist monoton in der verstrichenen Zeit und halbiert sich nach der Zeitkonstante `tau·ln2`.

*Lean:* `NERVALink.decayFactor_half` · *Geltung:* Die Bibliotheksregel `NERVA.decayFactor`; setzt `tau > 0` voraus. · *Annahmen:* A7 positive Zeitkonstante · *Ziele:* — · *Hängt ab von:* KM-060 · *Status:* bewiesen

*NERVA:* Die Brücke: der Parameter `rho` des TAM ist in NERVA realisierbar.

**KM-084 · LAW · Die weiche Landung erhält die Schranken der Bibliothek**

> `NERVA.softUpdate` hält die Gewichte in den von `NERVA.WeightBounds` gesetzten Grenzen und erzeugt ohne Lerndruck keine Revitalisierung.

*Lean:* `NERVALink.soft_landing_preserves_bounds` · *Geltung:* Die Bibliotheksregel `NERVA.softUpdate`. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-070 · *Status:* bewiesen

*NERVA:* Die Brücke für die Schrankenerhaltung unter der Produktivregel.

**KM-085 · IMP · Die Produktivregel erreicht die Schranke nie**

> Auch `NERVA.softUpdate` erreicht die obere Schranke nicht.

*Lean:* `NERVALink.soft_landing_never_reaches_bound` · *Geltung:* Die Bibliotheksregel `NERVA.softUpdate`. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-084 · *Status:* bewiesen

*NERVA:* Der Spielraum für strukturelle Plastizität ist auch in der Bibliothek vorhanden.

**KM-145 · ASM · A1 — Zulässige Parameter des TAM**

> `0 < eta`, `0 < rho < 1`, `0 ≤ theta < peak`, `0 < d`, `0 < wMax`.

*Geltung:* Nur das TAM; der Rahmen selbst ist parameterfrei. · *Annahmen:* A1 zulässige Parameter · *Ziele:* — · *Hängt ab von:* KM-060 · *Status:* bewiesen

*NERVA:* Technische Zulässigkeitsbedingung; `rho < 1` ist *nicht* beliebig.

**KM-146 · ASM · A2 — Die Spur überlebt die Depressionsschwelle**

> `rho · peak ≥ theta`.

*Geltung:* Nur das TAM; die entscheidende Randbedingung des Meilensteins. · *Annahmen:* A2 Spur überlebt Depressionsschwelle · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-066, KM-067 · *Status:* bewiesen

*NERVA:* In der Rust-Konfiguration **nicht** explizit garantiert — ein Übergabepunkt an die Praxis.

**KM-147 · ASM · A9 — Positive Depressionsschwelle**

> `0 < theta`.

*Geltung:* Nur das TAM; `Params.Valid` erlaubt bisher nur `0 ≤ theta`. · *Annahmen:* A9 positive Depressionsschwelle · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-078 · *Status:* bewiesen

*NERVA:* `theta = 0` wäre ein Entartungsfall: ohne Depression kann der Kanal nicht vergessen.

**KM-148 · ASM · A7 — Positive Dämpfungszeitkonstante**

> `tau > 0` bei der Dämpfung.

*Geltung:* Die Bibliotheksregel `NERVA.decayFactor`. · *Annahmen:* A7 positive Zeitkonstante · *Ziele:* — · *Hängt ab von:* KM-083 · *Status:* bewiesen

*NERVA:* Technische Zulässigkeitsbedingung; in der Bibliothek geprüft.

**KM-149 · LAW · Budgeterhaltung der gesättigten Konkurrenzprojektion**

> Die projizierten Gewichte summieren sich zum effektiven Budget.

*Lean:* `Research.PoolProjection.normalize_sum` · *Geltung:* Endlicher eingehender Pool, nichtnegatives Budget, Rechnung über ℝ. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erfasst die Sättigung je positiver Synapse bei Gewicht 2.

**KM-150 · LAW · Nullgewichte unter Konkurrenz**

> Eine ursprünglich gewichtlose Synapse bleibt nach der Projektion gewichtslos.

*Lean:* `Research.PoolProjection.normalize_zero` · *Geltung:* Endlicher eingehender Pool und nichtnegatives Budget. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-149 · *Status:* bewiesen

*NERVA:* Die Normalisierung weist einem Nullgewicht auch bei Budgetüberschuss keine Masse zu.

**KM-151 · LAW · Eindeutiger Output der gesättigten Projektion**

> Alle gemeinsamen Skalierungen, die das effektive Budget erreichen, ergeben dieselben Gewichte.

*Lean:* `Research.PoolProjection.normalize_eq_of_sum` · *Geltung:* Endlicher eingehender Pool, Rechnung über ℝ. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-149 · *Status:* bewiesen

*NERVA:* Erlaubt Vergleich mit konkreten Skalierungen trotz möglicher Mehrdeutigkeit des Skalierungsfaktors.

**KM-152 · LAW · Schranken über Folgen gemeinsamer Zeitstapel**

> Gewicht, intrinsischer Strom und struktureller Antrieb bleiben in ihren jeweiligen Intervallen.

*Lean:* `Research.Combined.sequence_inBounds` · *Geltung:* Ein Zielneuron mit Pool und reduzierter LIF-Dynamik, direkte Pair-STDP-Publikation über ℝ. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-149 · *Status:* bewiesen

*NERVA:* Sichert die drei Teilinvarianten bei kombinierter Plastizität und Wartung.

**KM-153 · LAW · Wartung folgt der Spike-Entscheidung**

> Eine Änderung der Wartungsdaten ändert die Spike-Entscheidung desselben Zeitstapels im Modell nicht.

*Lean:* `Research.Combined.spike_independent_of_current_maintenance` · *Geltung:* Ein Zeitstapel der reduzierten Zell- und Pooldynamik. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Prüft eine kausale Folge der Rust-Ereignisreihenfolge.

**KM-154 · LAW · Konkurrenz koppelt Lernen an die übrigen Poolgewichte**

> Ein positiver Paarbeitrag an der ersten Synapse schwächt die zweite durch das gemeinsame Budget.

*Lean:* `Research.Combined.single_pair_competition_interference` · *Geltung:* Zweierpool mit positiven Gewichten, erstes Gewicht unter 2 und Budget in (0, 2]. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-149, KM-151 · *Status:* bewiesen

*NERVA:* Die zweite Synapse verliert Gewicht auch ohne eigenen Paarbeitrag.

**KM-155 · LAW · Gewichtsschranken im 4×8×4-Netz**

> Alle Gewichte bleiben nach beliebigen endlichen Folgen sensorischer Reize im Intervall [0,2].

*Lean:* `Research.RecruitedNetwork.run_inBounds` · *Geltung:* Diskretes Rekrutierungsnetz mit ganzzahligen Gewichten und leerer Initialisierung. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Sichert die Gewichtsinvariante des Kandidaten über alle Lernfolgen.

**KM-156 · LAW · Gebildete Verbindungen bleiben gewichtet**

> Ein Lernschritt vermindert kein Gewicht in einer der beiden Schichten.

*Lean:* `Research.RecruitedNetwork.step_preserves_connections` · *Geltung:* Diskretes 4×8×4-Modell mit additiver lokaler Koinzidenzregel. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Liefert eine strukturelle Erhaltungsaussage für den Modellkandidaten.

**KM-157 · LAW · Positive Träger bestimmen die native Ausgabe**

> Zustände mit denselben positiven Verbindungen ergeben bei gleichem Reiz denselben Ausgang.

*Lean:* `Research.RecruitedNetwork.readout_sameSupport` · *Geltung:* Diskretes Rekrutierungsnetz bei festen Zellprioritäten. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Reduziert den Erhaltungsbeweis für den Modellkandidaten auf den Träger seiner Gewichte.

**KM-158 · LAW · Äquivarianz der Zellzuordnung**

> Gleichzeitige Umbenennung der Zellen und ihrer Prioritäten kommutiert mit jeder Lernfolge.

*Lean:* `Research.RecruitedNetwork.run_reindex` · *Geltung:* Beliebige Reizfolgen und unabhängige Permutationen beider lernender Schichten. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Zellindizes legen keine semantischen Gedächtnisrollen fest.

**KM-159 · LAW · Stille Einzelreiz-Kontrolle vor Erwerb**

> Ein Teilreiz allein löst vor dem Erwerb an keiner Ausgangszelle Aktivität aus.

*Lean:* `Research.RecruitedNetwork.initial_singleton_silent` · *Geltung:* Leere Initialisierung, die vier möglichen Einzelreize und alle Zellprioritäten. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Kontrolliert, dass der native Teilreizabruf erst durch Erfahrung verfügbar wird.

**KM-160 · SUF · Getrennte Verarbeitungszellen für zwei disjunkte Reizpaare**

> Bei allen Zellprioritäten aktivieren die Teilreize zweier gelernter Paare unterschiedliche Verarbeitungszellen.

*Lean:* `Research.RecruitedNetwork.disjoint_pair_hidden_recall_all_seeds` · *Geltung:* Zwei disjunkte Zweikanalreize in festgelegter Erwerbsreihenfolge, anschließende Einzelreize. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* KM-158, KM-159 · *Status:* bewiesen

*NERVA:* Ein positives Spezialisierungsbeispiel für das 4×8×4-Modell.

**KM-161 · SUF · Nativer Teilreizabruf**

> Jeder Teilreiz aktiviert nach dem Erwerb genau den zugehörigen nativen Ausgang.

*Lean:* `Research.RecruitedNetwork.disjoint_pair_output_recall_all_seeds` · *Geltung:* Zwei disjunkte Zweikanalreize mit vier möglichen Einzelreizabfragen und allen Seeds. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* KM-158, KM-160 · *Status:* bewiesen

*NERVA:* Der Abruf läuft im Netzwerk bis zur Ausgangszelle.

**KM-162 · LAW · Abruf des ersten Paars vor dem zweiten Erwerb**

> Teilreiz 0 aktiviert nach dem ersten Paar den Ausgang 3 bei Identitätspriorität.

*Lean:* `Research.RecruitedNetwork.first_pair_recall_before_second` · *Geltung:* Identitätsseed, Erwerb von (0,1), Abfrage von Eingang 0. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-159, KM-161 · *Status:* bewiesen

*NERVA:* Der Ausgang erlaubt einen Vorher-Nachher-Vergleich für den zweiten Erwerb.

**KM-163 · LAW · Erwerbsreihenfolge beeinflusst die Ausgangszuordnung**

> Beim Tausch der beiden Lernereignisse wird Eingang 0 am zuvor zweiten Ausgang abrufbar.

*Lean:* `Research.RecruitedNetwork.reversed_order_recall` · *Geltung:* Identitätsseed und vertauschte Reihenfolge der beiden disjunkten Paare. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* KM-161 · *Status:* bewiesen

*NERVA:* Dieselbe Initialisierung kann je nach Erfahrung verschiedene Gedächtniszuordnungen erwerben.

**KM-164 · SUF · Exakte Vorhersagepartition für die Testumwelt**

> Zwei Teilreize haben genau dann dieselbe native Ausgabe, wenn ihre Referenzverteilungen des künftigen Gruppensymbols gleich sind.

*Lean:* `Research.RecruitedNetwork.native_readout_exact_predictive_partition` · *Geltung:* Äußere paarweise Gruppensymbolreferenz und die vier Einzelreizabfragen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* KM-161 · *Status:* bewiesen

*NERVA:* Verbindet den nativen Ausgang mit einem unabhängigen Maßstab für Informationserhalt.

**KM-165 · SUF · Erhalt unter beliebigen Wiederholungsfolgen**

> Weitere Präsentationen beliebiger Folgen der beiden gelernten Paare erhalten den nativen Ausgang für jede spätere Abfrage.

*Lean:* `Research.RecruitedNetwork.repeated_pairs_preserve_readout` · *Geltung:* Disjunkte erworbene Paare, alle Zellprioritäten, beliebig viele Wiederholungen und jede binäre Vierkanalabfrage. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-157, KM-158, KM-161 · *Status:* bewiesen

*NERVA:* Der Abruf ist bei aktivem Lernen unter diesem Wiederholungsprotokoll invariant.

**KM-166 · IMP · Überlappende Erfahrung kann den Abruf umlenken**

> Ein neuer überlappender Reiz kann bei monotonen Gewichten eine andere native Ausgangszelle für einen früheren Teilreiz bewirken.

*Lean:* `Research.RecruitedNetwork.overlap_alters_readout` · *Geltung:* Überlappungsregel, Identitätsseed, Erwerb von (0,1) und (2,3) und zusätzlicher Reiz (0,2). · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-156, KM-161 · *Status:* bewiesen

*NERVA:* Prüft eine funktionale Interferenz durch neue Verbindungen trotz struktureller Erhaltung.

**KM-167 · LAW · Koinzidenzkontrolle mit getrennten Einzelreizen**

> Beliebige Folgen getrennter Einzelreize lassen die leere Initialisierung unverändert.

*Lean:* `Research.RecruitedNetwork.split_singletons_control` · *Geltung:* Diskretes 4×8×4-Modell mit leerer Initialisierung und allen Zellprioritäten. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* KM-159, KM-160 · *Status:* bewiesen

*NERVA:* Kontrolliert die kausale Bedeutung der sensorischen Koinzidenz im Modell.

**KM-168 · LAW · Lokaler Abgleich erhält gebildete eingehende Träger**

> Bei vollständiger Deckung aktiver Afferenzen bleibt der positive Träger einer bereits belegten Verarbeitungszelle invariant.

*Lean:* `Research.RecruitedNetwork.covered_occupied_input_support` · *Geltung:* Lokale Deckungsregel, beliebige binäre Eingabe, bereits gebildete Afferenz. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-156, KM-166 · *Status:* bewiesen

*NERVA:* Schützt die Zugehörigkeit eines gelernten Reizes und lässt weitere Verstärkung zu.

**KM-169 · LAW · Schicht mit genau einem Gewinner erhält bestehende Ausgänge**

> Die bereits gebildete Ausgangsafferenzmenge bleibt unverändert, wenn der Hemmpool höchstens eine aktive Afferenz liefert.

*Lean:* `Research.RecruitedNetwork.occupied_output_support` · *Geltung:* 4×8×4-Netz für beide Eingangsregeln und beliebige binäre Eingabe. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-156 · *Status:* bewiesen

*NERVA:* Erhält die native Verbindung des erworbenen Pfads zur Ausgangsschicht.

**KM-170 · SUF · Deckungsregel erhält alte Teilreizabrufe unter beliebigem Weiterlernen**

> Nach den zwei disjunkten Lernpaaren führt jeder alte Einzelreiz auch nach weiteren beliebigen Eingaben zum selben nativen Ausgang.

*Lean:* `Research.RecruitedNetwork.covered_recall_preserved` · *Geltung:* Lokale Deckungsregel, zwei definierte disjunkte Lernpaare, alle Zellprioritäten und jede endliche Folge binärer Vierkanalreize. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-158, KM-168, KM-169 · *Status:* bewiesen

*NERVA:* Der Nachweis schließt den zuvor konstruierten Interferenzfall für diese Teilreize aus.

**KM-171 · SUF · Mischreiz erwirbt einen dritten Ausgang**

> Der volle Mischreiz erreicht nach seiner Präsentation einen neuen dritten nativen Ausgang.

*Lean:* `Research.RecruitedNetwork.covered_mixed_pair_new_output` · *Geltung:* Zuerst (0,1) und (2,3), dann (0,2), für alle Zellprioritäten. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-168, KM-170 · *Status:* bewiesen

*NERVA:* Der Erhalt alter Abrufe lässt weiteren Erwerb bei freier Kapazität zu.

**KM-172 · SUF · Erhalt der Vorhersagepartition bei weiterem Training**

> Die Deckungsregel erhält die exakte Vorhersagepartition der vier ursprünglichen Einzelreize nach jeder weiteren Lernfolge.

*Lean:* `Research.RecruitedNetwork.covered_predictive_partition_preserved` · *Geltung:* Ursprüngliche Testumwelt und Einzelreizabfragen, beliebige binäre Folgereize. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-164, KM-170 · *Status:* bewiesen

*NERVA:* Verbindet den Erhalt nativer Ausgaben mit dem vorab definierten Informationserhalt.

**KM-173 · SUF · Der Mischreiz bildet einen neuen synaptischen Pfad**

> Beide Eingangsafferenzen und die Ausgangsafferenz des neuen Pfads wechseln von null zu einem positiven Gewicht.

*Lean:* `Research.RecruitedNetwork.covered_mixed_pair_forms_path` · *Geltung:* Zuerst (0,1) und (2,3), dann (0,2), für alle Zellprioritäten. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-168, KM-171 · *Status:* bewiesen

*NERVA:* Belegt den Erwerb des Pfads zusätzlich zu seinem sichtbaren Ausgang.

**KM-174 · IMP · Grenze eines Decoders allein auf der physischen Ausgangs-ID**

> Ein fester Decoder der nativen Ausgabe kann den beiden Reizpaaren nicht unter allen Permutationen der Zellprioritäten zwei verschiedene feste Referenzwerte zuordnen.

*Lean:* `Research.RecruitedNetwork.no_seed_blind_class_decoder` · *Geltung:* Diskretes 4×8×4-Modell mit Abgleich nach zwei disjunkten Paaren. Der Decoder erhält ausschließlich den nativen Ausgangsvektor. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-170, KM-172 · *Status:* bewiesen

*NERVA:* Eine seedübergreifende Referenz kann die Vorhersagepartition über Gleichheit prüfen. Benannte Klassen oder Posteriorwerte benötigen zusätzliche, vorab spezifizierte Information.

**KM-175 · SUF · Beobachtungsäquivalenz innerhalb eines Koinzidenzfensters**

> Wenn alle Ankünfte im jeweiligen geschlossenen Fenster liegen, stimmt ihre beobachtete Quellenfolge mit der Zeitstempel-freien Quellenfolge überein.

*Lean:* `Research.RecruitedNetwork.timed_observation_eq_sources` · *Geltung:* Endliche Vierkanalfolgen mit einem expliziten Startzeitpunkt pro Fenster. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-172 · *Status:* bewiesen

*NERVA:* Formuliert, wann ein Pool bei Zeitversatz dieselbe boolesche Eingabe erhält.

**KM-176 · SUF · Lernzustand bleibt unter Zeitversatz im Beobachtungsfenster gleich**

> Der diskrete Lernschritt liefert bei gleicher Quellenfolge und vollständig enthaltenen Ankünften denselben Zustand.

*Lean:* `Research.RecruitedNetwork.timed_run_eq_sources` · *Geltung:* Alle Anfangszustände, Zellprioritäten und endlichen Folgen vollständig erfasster Fenster. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-175 · *Status:* bewiesen

*NERVA:* Begrenzt den formalen Übergang von zeitgestempelten Ereignissen zum diskreten Modell.

**KM-177 · SUF · Erhalt der Teilreizabrufe unter zeitgestempeltem Weiterlernen**

> Sobald die ersten Fenster die zwei disjunkten Lernpaare erfassen, bleibt der Einzelreizabruf unter jeder endlichen beobachteten Folge erhalten.

*Lean:* `Research.RecruitedNetwork.covered_timed_recall_preserved` · *Geltung:* Diskretes 4×8×4-Modell mit Abgleich. Lernereignisse sind die Quellenmengen beobachteter Zeitfenster. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-170, KM-175 · *Status:* bewiesen

*NERVA:* Trennt die Garantie über beobachtete Folgeereignisse von der Entscheidung, welche Spike-Ankünfte ein reales Fenster erfasst.

**KM-178 · LAW · Direkte Berechnung des Gewichtsrests bei Depression**

> Der Abstand zur unteren Gewichtsgrenze nach einem reellen depressiven Schritt ist der vorherige Abstand multipliziert mit exp(delta/Abstand).

*Lean:* `Research.RecruitedRegulation.soft_update_down_residue` · *Geltung:* Weiche LTP/LTD-Aktualisierung für ein Gewicht oberhalb der unteren Schranke und negatives Delta. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begründet die äquivalente numerische Restberechnung nahe der unteren Schranke.

**KM-179 · SUF · Summenbudget für synapsenlokale Depression**

> Der kumulierte Gewichtsverlust ist höchstens die Summe der negativen Lernbeiträge als positive Beträge.

*Lean:* `Research.RecruitedRegulation.fold_loss_bound` · *Geltung:* Einzelne Afferenz mit reeller weicher Aktualisierung bei beliebiger endlicher Folge vorzeichenbehafteter Lernbeiträge. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-178 · *Status:* bewiesen

*NERVA:* Liefert eine prüfbare Untergrenze für den Gewichtsrest.

**KM-180 · SUF · Maximaler Verlust bei begrenzter Dosis pro Aktualisierung**

> Bei begrenzter Depressionsdosis pro Schritt unterschreitet das Gewicht den Startwert minus Anzahl mal Höchstdosis nicht.

*Lean:* `Research.RecruitedRegulation.fold_loss_bound_of_uniform_dose` · *Geltung:* Reelle endliche Lernfolge mit Untergrenze für jeden angeforderten Lerndruck. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-179 · *Status:* bewiesen

*NERVA:* Ergibt die konservative Vergleichsgrenze für den nativen Dosisversuch.

**KM-181 · SUF · Reeller Gewichtsrest nach jeder endlichen Lernfolge**

> Ein Startgewicht strikt oberhalb der unteren Schranke bleibt nach jeder endlichen Folge weicher reeller Updates strikt oberhalb dieser Schranke.

*Lean:* `Research.RecruitedRegulation.fold_above_min` · *Geltung:* Isolierte reelle Gewichtsaktualisierung ohne Poolumverteilung und ohne strukturelle Entfernung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-178 · *Status:* bewiesen

*NERVA:* Gibt einen exakten Vergleich für native Unterläufe und Rundungseffekte.

**KM-182 · SUF · Selektiver Teilreizabruf nach einem reellen LTP/LTD-Block**

> Der alte Teilreizabruf bleibt nach lokalen reellen Gewichtsaktualisierungen erhalten, wenn stumme Afferenzen keinen positiven Beitrag erhalten.

*Lean:* `Research.RecruitedRegulation.covered_recall_after_local_weight_updates` · *Geltung:* Beide Schichten des 4×8×4-Modells nach Erwerb der disjunkten Paare und weiterer diskreter Lernfolge. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-170, KM-181 · *Status:* bewiesen

*NERVA:* Verbindet Gewichtsrest, Trägerinvarianz und nativen Abruf unter reeller Aktualisierung.

**KM-183 · SUF · Poolentscheidung bei vollständiger struktureller Sichtbarkeit**

> Wenn jede aktive Quelle bei jedem Ziel sichtbar ist, stimmt die lokale Poolentscheidung mit der Entscheidung bei vollständigen Ankünften überein.

*Lean:* `Research.RecruitedNetwork.visible_activity_eq_of_complete` · *Geltung:* Diskreter Pool mit lokaler Sichtbarkeitsmaske, Abgleich und fester Rangfolge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* KM-168 · *Status:* bewiesen

*NERVA:* Gibt einen Übergang vom sparsamen Afferenzmodell zum vollständigen Ankunftsmodell.

**KM-184 · SUF · Einzelreizabruf trotz Entfernung stummer Afferenzen**

> Ein bereits verbundener Einzelreiz behält seinen Ausgang, wenn allein stumme Afferenzen entfernt werden und die Verarbeitung den bekannten Einzelzellzustand liefert.

*Lean:* `Research.RecruitedNetwork.visible_readout_singleton_eq` · *Geltung:* Beide Schichten des diskreten 4×8×4-Modells bei erhaltener positiver Unterstützung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-170, KM-183 · *Status:* bewiesen

*NERVA:* Erklärt stabile alte Teilabrufe trotz einer sparsamer werdenden Topologie.

**KM-185 · IMP · Pruning kann einen Reizbestandteil verbergen**

> Das Entfernen einer stummen Afferenz kann einen Mischreiz bei unveränderten positiven Gewichten in einen erkannten Einzelreiz verwandeln.

*Lean:* `Research.RecruitedNetwork.pruning_can_mask_novel_input` · *Geltung:* Gegenbeispiel eines lokalen Abgleichs mit gebildeter Zeile (0,1) und aktivem Mischreiz (0,2). · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-168, KM-183 · *Status:* bewiesen

*NERVA:* Begründet den Erhalt der Beobachtung an stummen Afferenzen, die einen Teiltreffer sperren.

**KM-186 · SUF · Lokales Gradbudget für atomare Entwicklung**

> Der Eingangsgrad bleibt unter der Grenze, wenn jede Wachstumsentscheidung höchstens das freie Budget nutzt und darauf nur Entfernungen folgen.

*Lean:* `Research.RecruitedNetwork.incoming_degree_bound` · *Geltung:* Gradrechnung für einen einzelnen Knoten und einen validierten atomaren Topologieblock. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Formuliert die prüfbare Kapazitätsgrenze der vorgeschlagenen lokalen Formation.

**KM-187 · SUF · Nutzenevidenz schützt eine Afferenz während einer Abklingphase**

> Wenn der abgeklungene Mindestrest einer lokalen Probe am Ende eines Intervalls die Pruning-Schwelle erreicht, unterschreitet die Nutzbarkeit sie während des Intervalls nicht.

*Lean:* `Research.RecruitedNetwork.veto_utility_above_threshold` · *Geltung:* Reelle Nutzengedächtnisgleichung bei einer lokalen Evidenzprobe und anschließend reinem Zerfall. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-185 · *Status:* bewiesen

*NERVA:* Bindet die Haltedauer einer stummen Beobachtungsafferenz an die vorhandene lokale Nutzengedächtnisgleichung.

**KM-188 · NEC · Ausgangskapazität für Paare und Mischreize**

> Selektiv abrufbare Paare und Mischreize benötigen zusammen mindestens so viele einzelne Ausgänge wie unterscheidbare Klassen.

*Lean:* `Research.RecruitedScaling.pair_and_mixture_output_budget` · *Geltung:* Endliche Klassensummen und native Einzelzellantworten, ohne Festlegung einer Zellzuordnung. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Liefert eine unabhängige Kapazitätsgrenze für die Beobachtung im Skalierungsversuch.

**KM-189 · NEC · Mindestzahl positiver Kanten für zwei Teilreize je Pfad**

> Bei getrennten Verarbeitungszellen benötigen vollständige Pfade für zwei Teilreize mindestens drei positive Kanten je Klasse.

*Lean:* `Reference.FiniteReadout.positive_edge_count_lower_bound` · *Geltung:* Endliche Mengen von Vorwärtsverbindungen, ein eigener Verarbeitungszustand und zwei verschiedene Sensorquellen je Klasse. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-188 · *Status:* bewiesen

*NERVA:* Ermöglicht den Vergleich der gemessenen Kantenanzahl mit einem unabhängigen Mindestbedarf.

**KM-190 · NEC · Endliche Haltedauer einer unaufgefrischten Nutzenspur**

> Nach der aus dem maximalen Startnutzen 1 berechneten Kreuzungszeit liegt jede seitdem rein zerfallene Spur unter der Pruning-Schwelle.

*Lean:* `Research.RecruitedScaling.utility_below_threshold_after_upper_crossing` · *Geltung:* Reelle Exponentialdynamik, Nutzenspur höchstens 1 und positive Schwelle unter 1. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-187 · *Status:* bewiesen

*NERVA:* Trennt die endliche zeitliche Haltedauer von der Zahl verfügbarer Ausgangsneuronen.

**KM-191 · SUF · Beobachtete Nutzenspur bleibt bis zur Kreuzungszeit geschützt**

> Bis zur aus dem beobachteten Startnutzen berechneten Kreuzungszeit erreicht die Nutzenspur mindestens die Pruning-Schwelle.

*Lean:* `Research.RecruitedScaling.utility_above_threshold_before_crossing` · *Geltung:* Reeller Zerfall ohne neue Evidenz und Startnutzen oberhalb der positiven Schwelle. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-187, KM-190 · *Status:* bewiesen

*NERVA:* Bindet die experimentelle Wahl einer längeren lokalen Nutzenspur an einen überprüfbaren Zeithorizont.

**KM-192 · SUF · Gemeinsame Formation mit lokalem Gradbudget**

> Eine Formation schließt die Zeile unter allen aktiven Quellen oder lässt sie unverändert.

*Lean:* `Research.RecruitedInterleaving.close_complete_or_unchanged` · *Geltung:* Endliche Quellmengen und atomare Aufnahme der fehlenden Afferenzen. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation · *Hängt ab von:* KM-186 · *Status:* bewiesen

*NERVA:* Verhindert unvollständige Ergänzungen bei unzureichendem Platz.

**KM-193 · SUF · Exakte Formation einer kompatiblen Reservierung**

> Eine reservierte Zeile enthält nach bezahlbarer Formation genau die beobachteten Quellen, sofern ihre vorhandenen Afferenzen eine Teilmenge dieser Quellen sind.

*Lean:* `Research.RecruitedInterleaving.close_reserved` · *Geltung:* Endliche Quellmengen und eine Gradgrenze, die für alle aktiven Quellen ausreicht. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation · *Hängt ab von:* KM-192 · *Status:* bewiesen

*NERVA:* Beschreibt die neu gebildete Beobachtungsstruktur einer freien Zeile.

**KM-194 · SUF · Inkompatibilität disjunkter Reservierungen**

> Eine nichtleere Afferenzmenge eines disjunkten früheren Reizes ist keine Teilmenge der aktiven Quellen.

*Lean:* `Research.RecruitedInterleaving.disjoint_reservation_unavailable` · *Geltung:* Disjunkte endliche Quellmengen und mindestens eine vorhandene Afferenz. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-193 · *Status:* bewiesen

*NERVA:* Die belegte Teilstruktur bleibt beim aktuellen Reiz von der freien Rekrutierung ausgeschlossen.

**KM-195 · IMP · Fragmentierte Zeile bei Einzelkantenbildung**

> Vier einzelne Afferenzen können das Budget von vier Eingängen ausschöpfen, während jede der vier beobachteten Zweiergruppen unvollständig bleibt.

*Lean:* `Research.RecruitedInterleaving.single_edge_fragmentation` · *Geltung:* Vier disjunkte Zweiergruppen mit je einer gebildeten Afferenz. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-186 · *Status:* bewiesen

*NERVA:* Belegt einen strukturellen Engpass bei der Einzelkantenbildung unter verschachtelter Exposition.

**KM-196 · SUF · Probezeit überbrückt den Wiederbesuchsabstand**

> Beginnt die unterschwellige Zeitmessung frühestens bei der Formation, schützt eine Probezeit oberhalb des Wiederbesuchsabstands die Kante bis zur nächsten Darbietung.

*Lean:* `Research.RecruitedInterleaving.probation_spans_revisit` · *Geltung:* Diskrete Zeit und Entfernung erst nach Erreichen der Pruning-Probezeit. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Macht die Voraussetzung für den Erhalt provisorischer Afferenzen bis zur ersten Verstärkung prüfbar.

**KM-197 · LAW · Lokale Beobachtung direkt nach dem jüngsten Spike**

> Beim jüngsten Spike ist eine frühere Quelle sichtbar genau dann, wenn ihr Abstand höchstens dem Minimum aus Fensterbreite und Altersgrenze entspricht.

*Lean:* `Research.RecruitedDevelopmentClock.visible_at_newest` · *Geltung:* Exakte diskrete Zeitstempel zweier Quellen in derselben Schicht. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bestimmt die tauglichen Quellen beim Spike-gesteuerten Auslöser.

**KM-198 · SUF · Gleiche Quellensichtbarkeit bis zum Ablauf der Altersgrenze**

> Bei gleichbleibendem jüngstem Spike und eingehaltenem Maximalalter ist die spätere Sichtbarkeit dieselbe wie beim jüngsten Spike.

*Lean:* `Research.RecruitedDevelopmentClock.visible_before_expiry` · *Geltung:* Ein fester Spike-Zeitstempel pro Quelle und eine beibehaltene rechte Fenstergrenze. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-197 · *Status:* bewiesen

*NERVA:* Beschreibt die Bedingung, unter der beide Auslöser dieselben Afferenzen betrachten.

**KM-199 · LAW · Zeitverschiebung der spike-gesteuerten Beobachtung**

> Eine gemeinsame Verschiebung aller beobachteten Zeitstempel erhält die lokale Sichtbarkeit.

*Lean:* `Research.RecruitedDevelopmentClock.visible_shift` · *Geltung:* Exakte diskrete Zeitstempel ohne Überlauf. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-197 · *Status:* bewiesen

*NERVA:* Schließt eine Abhängigkeit der Quellenauswahl von der absoluten Reizphase aus.

**KM-200 · SUF · Aufnahme am geschlossenen Fensterrand**

> Beim unmittelbaren Spike-Auslöser bleibt ein früherer Spike am Koinzidenzrand sichtbar, wenn das maximale Alter mindestens der Fensterbreite entspricht.

*Lean:* `Research.RecruitedDevelopmentClock.visible_at_closed_edge` · *Geltung:* Zwei Spikes mit exakt der Fensterbreite als Zeitabstand. · *Annahmen:* — · *Ziele:* G3 Assoziation · *Hängt ab von:* KM-197 · *Status:* bewiesen

*NERVA:* Prüft die inklusive Grenze bei zeitversetzten Paaren.

**KM-201 · NEC · Ausschluss außerhalb des Koinzidenzfensters**

> Überschreitet der Abstand zum jüngsten Spike die Fensterbreite, bleibt die Quelle zu jedem Prüfzeitpunkt ausgeschlossen.

*Lean:* `Research.RecruitedDevelopmentClock.outside_window_remains_excluded` · *Geltung:* Fester jüngster Spike in einer Quellschicht und geschlossene Zeitgrenze. · *Annahmen:* — · *Ziele:* G3 Assoziation · *Hängt ab von:* KM-197 · *Status:* bewiesen

*NERVA:* Begründet den Vergleich mit zeitlich getrennten Sensorspikes.

**KM-202 · NEC · Notwendige Beobachtung für den Ausschluss eines Zweierreizes**

> Ein Zweierreiz mit sichtbarer positiver Afferenz lässt sich durch den lokalen Abgleich nur ausschließen, wenn die andere Quelle sichtbar ist.

*Lean:* `Research.RecruitedNetwork.pair_veto_requires_observation` · *Geltung:* Zwei aktive Quellen, lokale Sichtmaske und die bestehende Regel Recognizes.covered. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-184, KM-185 · *Status:* bewiesen

*NERVA:* Ermittelt eine notwendige Kante zur Beobachtung eines überlappenden Reizes.

**KM-203 · NEC · Sechs Afferenzen für den eigenständigen Ausschluss aller Nachbarn**

> Eine Verarbeitungszelle braucht sechs sichtbare Afferenzen, wenn sie einen inneren Mischreiz über zwei positive Afferenzen erkennt und alle vier überlappenden Nachbarn selbst ausschließt.

*Lean:* `Research.RecruitedNetwork.interior_mixture_requires_six_afferents` · *Geltung:* Ein innerer Mischreiz einer Kette mit zwei alten Paaren und zwei benachbarten Mischreizen. Sechs verschiedene Quellen und der lokale Abgleich mit sichtbaren Ankünften. · *Annahmen:* — · *Ziele:* G0 Stabilität, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-202 · *Status:* bewiesen

*NERVA:* Leitet die erhöhte Gradgrenze im gepaarten Rust-Vergleich aus den überlappenden Reizen ab.

**KM-204 · SUF · Vorrang bei mehr sichtbaren Stützquellen**

> Ein bereits akzeptierter Kandidat hat Vorrang, wenn sein aktueller Reiz von mehr verschiedenen positiven Quellen gestützt wird.

*Lean:* `Research.RecruitedPriority.stronger_evidence_preferred` · *Geltung:* Vergleich zweier akzeptierter Kandidaten nach Quellenzahl, Alter und festem Rang. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* KM-202 · *Status:* bewiesen

*NERVA:* Ermöglicht den getrennten Vollreizabruf trotz einer älteren überlappenden Repräsentation.

**KM-205 · SUF · Frühere Stütze bei gleich vielen Quellen**

> Bei gleich vielen sichtbaren Stützquellen entscheidet der frühere Beginn der positiven Stütze unabhängig vom festen Rang.

*Lean:* `Research.RecruitedPriority.earlier_support_preferred` · *Geltung:* Zwei bereits akzeptierte Kandidaten mit gleicher Quellenzahl und verschiedenem Beginn der positiven Stütze. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-204 · *Status:* bewiesen

*NERVA:* Erhält den Vorrang eines früher gelernten Teilreizpfads bei gleich starker aktueller Evidenz.

**KM-206 · SUF · Vorrang eines etablierten Pfads im Pool**

> Ein akzeptierter früherer Pfad hat Vorrang im ganzen Pool, wenn seine Evidenzzahl mindestens so groß ist wie die jedes anderen Kandidaten.

*Lean:* `Research.RecruitedPriority.established_path_wins` · *Geltung:* Ein Kandidat mit früherem Beginn der positiven Stütze als alle anderen akzeptierten Kandidaten. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-204, KM-205 · *Status:* bewiesen

*NERVA:* Formuliert die Konkurrenzbedingung für den Erhalt eines alten Pfades bei weiteren Lernerfahrungen.

**KM-207 · IMP · Mehrdeutigkeit eines identischen Teilreizes**

> Ein identischer Hinweis kann unter deterministischer Einzelantwort höchstens einer von zwei unterschiedlichen Ausgabeklassen zugeordnet sein.

*Lean:* `Research.RecruitedPriority.shared_cue_cannot_select_two_classes` · *Geltung:* Ein festgehaltener Netzzustand, ein gemeinsamer Hinweis und verschiedene erwartete Ausgaben. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* KM-188 · *Status:* bewiesen

*NERVA:* Begrenzt die mögliche Selektivität bei gemeinsam genutzten Eingängen und begründet getrennte Vollreizabfragen.

**KM-208 · LAW · Pruning-Frist als nächstes Periodenvielfaches**

> Die nach einem abgeschlossenen Batch berechnete Frist ist das nächste Vielfache der positiven Pruning-Periode.

*Lean:* `Research.RecruitedDevelopmentBatch.nextDeadline_eq_multiple` · *Geltung:* Exakte diskrete Zeitstempel ohne Überlauf und ganzzahlige Restrechnung. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-196 · *Status:* bewiesen

*NERVA:* Bindet den nativen Pruning-Takt an die Simulationszeit.

**KM-209 · SUF · Nächste Strukturfrist liegt in der Zukunft**

> Nach einer fälligen Prüfung liegt die nächste Frist bei positiver Periode strikt hinter der aktuellen Zeit.

*Lean:* `Research.RecruitedDevelopmentBatch.nextDeadline_future` · *Geltung:* Diskrete Zeit und positive Periode. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-208 · *Status:* bewiesen

*NERVA:* Vermeidet weitere Prüfungen zur selben Frist nach einem verarbeiteten Batch.

**KM-210 · SUF · Keine Strukturentscheidung im stillen Batch vor Frist**

> Ein Batch mit Spikezahl null vor der nächsten Pruning-Frist fordert weder Formation noch Entfernung an.

*Lean:* `Research.RecruitedDevelopmentBatch.quiet_before_deadline` · *Geltung:* Auslöser des nativen Strukturcontrollers für einen abgeschlossenen Ereignisbatch. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-197, KM-209 · *Status:* bewiesen

*NERVA:* Hält Formation an Spike-Ereignisse und Pruning an fällige Zeitprüfungen gebunden.

**KM-211 · LAW · Pruning-Frist gilt einschließlich Randzeit**

> Ein abgeschlossener Batch auf der nächsten Frist löst die Pruning-Prüfung aus.

*Lean:* `Research.RecruitedDevelopmentBatch.pruning_due_at_boundary` · *Geltung:* Inklusive diskrete Fristprüfung bei beliebiger Spikezahl. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-208 · *Status:* bewiesen

*NERVA:* Legt die Grenzbehandlung des nativen Prüftermins fest.

**KM-212 · LAW · Strukturtakt bei verschiedenen Laufhorizonten**

> Bei identischer Folge abgeschlossener Batches ergibt zusammenhängende oder abschnittsweise Verarbeitung denselben Endzustand des Pruning-Takts.

*Lean:* `Research.RecruitedDevelopmentBatch.deadline_replay_append` · *Geltung:* Deterministische Faltung über dieselben Batchsignale in derselben Reihenfolge. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-208, KM-211 · *Status:* bewiesen

*NERVA:* Begründet die Unabhängigkeit des nativen Takts von den Laufgrenzen des Harness.

**KM-213 · NEC · Konsolidierung erfordert frühere Evidenz**

> Beim ersten Nutzensignal fehlt die frühere Bestätigung für den Wechsel der Zeitkonstante.

*Lean:* `Research.RecruitedConsolidation.first_sample_unconfirmed` · *Geltung:* Lokaler Zeitanker und Nutzenspur einer einzelnen Synapse. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-187 · *Status:* bewiesen

*NERVA:* Hält die erste Evidenz einer provisorischen Afferenz auf der schnellen Spur.

**KM-214 · NEC · Spätere Bestätigung setzt einen neuen Zeitstempel voraus**

> Hinweise zum selben Zeitstempel erfüllen die zeitliche Bestätigungsbedingung nicht.

*Lean:* `Research.RecruitedConsolidation.same_timestamp_unconfirmed` · *Geltung:* Exakte diskrete Zeitstempel in einem abgeschlossenen Ereignisbatch. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-213, KM-212 · *Status:* bewiesen

*NERVA:* Bindet den Wechsel der Zeitkonstante an wiederholte lokale Erfahrung.

**KM-215 · LAW · Wert am Zeitanker bleibt beim Ratenwechsel erhalten**

> Bei verstrichener Zeit null stimmen die Nutzenspuren für beide Zeitkonstanten überein.

*Lean:* `Research.RecruitedConsolidation.time_constant_change_at_anchor` · *Geltung:* Reelle Exponentialspur am gemeinsamen Zeitanker. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-187 · *Status:* bewiesen

*NERVA:* Verwendet den aktualisierten Wert als kontinuierlichen Anfang der neuen Abklingphase.

**KM-216 · SUF · Langsame Spur hält positive Nutzbarkeit länger**

> Bei nichtnegativem Startwert ist die langsamere Nutzenspur mindestens so groß wie die schnellere mit demselben Zeitanker.

*Lean:* `Research.RecruitedConsolidation.slower_decay_preserves_utility` · *Geltung:* Reiner passiver Zerfall seit einem gemeinsamen Zeitanker bei positiven geordneten Zeitkonstanten. · *Annahmen:* — · *Ziele:* G2 Gedächtnis · *Hängt ab von:* KM-215 · *Status:* bewiesen

*NERVA:* Erklärt den verlängerten Erhalt bestätigter Afferenzen.

**KM-217 · SUF · Erhaltshorizont aus einem Nutzbarkeitsmindestwert**

> Wenn der langsam abgeklungene Mindeststartwert am Ende einer Pause die Pruning-Schwelle erreicht, erreicht sie jede Spur mit mindestens diesem Startwert.

*Lean:* `Research.RecruitedConsolidation.passive_horizon_of_gate` · *Geltung:* Reelle Abklingphase seit einem gemeinsamen Anker mit unterer Schranke für den Startwert. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-191, KM-216 · *Status:* bewiesen

*NERVA:* Bindet die Wahl der langsamen Zeitkonstante an den geprüften Erhaltshorizont.

**KM-218 · SUF · Eindeutige Zuordnung über zwei Lernphasen**

> Selektive Antworten beider Phasen bilden gemeinsam eine selektive Zuordnung, wenn beide Phasen getrennte Ausgangsmengen belegen.

*Lean:* `Research.RecruitedLateLearning.selective_of_disjoint_phases` · *Geltung:* Zwei beobachtete endliche oder unendliche Reizklassen mit eindeutiger Einzelantwort je Reiz. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-188 · *Status:* bewiesen

*NERVA:* Präzisiert die Prüfung, ob eine spät erworbene Antwort einen früheren Ausgang wiederverwendet.

**KM-219 · NEC · Ausgangskapazität ohne Wiederverwendung alter Zuordnungen**

> Bei selektiven Antworten beider Phasen und ausgeschlossener Wiederverwendung belegen alte und neue Reize zusammen mindestens einen Ausgang je Reiz.

*Lean:* `Research.RecruitedLateLearning.historical_output_budget` · *Geltung:* Endliche Reizklassen und Ausgänge. Die alten Antworten werden beim anfänglichen Erwerb gemessen. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-188, KM-218 · *Status:* bewiesen

*NERVA:* Begrenzt den späteren Erwerb unter Ausschluss historisch belegter Ausgänge auch bei zwischenzeitlichem Vergessen.

**KM-220 · SUF · Zeitlich vorauseilende Afferenz im lokalen Lernfenster**

> Eine zulässige Afferenz trifft vor dem nächsten Reiz und innerhalb des Paar-STDP-Fensters von dessen lokaler Antwort ein.

*Lean:* `Research.RecruitedForecast.arrival_precedes_observation_and_pairs` · *Geltung:* Ganzzahlige Zeitstempel bei gleicher Motorlatenz beider Reize und fester verzögerter Afferenz. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Bindet den nativen Vorlauf und die lokale Lernmöglichkeit an messbare Verzögerungen.

**KM-221 · NEC · Existenzgrenze für einen lernbaren Vorlauf**

> Es gibt genau dann eine positive ganzzahlige Verzögerung mit Vorlauf und lokalem Paarabstand, wenn der Reizabstand größer als Motorlatenz plus ein Schritt und das Lernfenster größer als beide Antwortlatenzen plus ein Schritt ist.

*Lean:* `Research.RecruitedForecast.usable_delay_exists_iff` · *Geltung:* Diskrete Zeit mit streng positivem Leitungsschritt und exklusivem Ende des Paarfensters. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-220 · *Status:* bewiesen

*NERVA:* Identifiziert Konfigurationen, bei denen keine Wahl der Leitungsverzögerung für die untersuchte lokale Regel genügt.

**KM-222 · SUF · Zeitfenster der nativen Einzelreizprobe**

> Motorlatenz 500 µs, Kopierverzögerung 50 µs, Reizabstand 3650 µs, Lernfenster 800 µs und Leitungsverzögerung 3000 µs erfüllen die Zeitbedingungen.

*Lean:* `Research.RecruitedForecast.configured_delay_usable` · *Geltung:* Konkret konfigurierte synchrone Reizprobe. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-220, KM-221 · *Status:* bewiesen

*NERVA:* Legt die geprüfte Zeitkonfiguration als explizites Lean-Beispiel fest.

**KM-223 · NEC · Bestätigung verlangt einen späteren Zeitstempel**

> Eine zum selben Zeitstempel eintreffende Beobachtung bestätigt die Kandidatenankunft nicht.

*Lean:* `Research.RecruitedForecastAdaptation.same_time_cannot_confirm` · *Geltung:* Ganzzahlige Zeitstempel lokal empfangener Ereignisse. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-220 · *Status:* bewiesen

*NERVA:* Bindet die Bestätigung an eine nachfolgende Beobachtung.

**KM-224 · NEC · Abgelaufene Vorhersagespur ist nicht mehr bestätigbar**

> Eine Beobachtung zum Ende oder nach Ende des lokalen Zeitfensters kann die Kandidatenankunft nicht mehr bestätigen.

*Lean:* `Research.RecruitedForecastAdaptation.expired_arrival_cannot_confirm` · *Geltung:* Striktes Zeitfenster mit diskreten Ankunftszeiten. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-220, KM-223 · *Status:* bewiesen

*NERVA:* Begrenzt den Einfluss zeitlich entfernter Beobachtungen auf die Vorhersageafferenz.

**KM-225 · LAW · Weiche Depression beschränkt den nächsten Abstand zur Untergrenze**

> Bei maximalem Abstand C bleibt nach einem negativen Schritt d höchstens der vorherige Abstand multipliziert mit exp(-d/C) übrig.

*Lean:* `Research.RecruitedForecastAdaptation.remaining_le_scaled` · *Geltung:* Reelles Gewichtsupdate mit nichtnegativem verbleibendem Abstand und angeforderter Depression. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Liefert eine Kontraktionsschranke für eine unbestätigte Übergangsafferenz.

**KM-226 · SUF · Geometrische Schranke für wiederholte fehlende Bestätigung**

> Der Restabstand zur unteren Schranke bleibt nichtnegativ und liegt nach n gleichen Depressionsschritten höchstens bei C mal exp(-d/C) hoch n.

*Lean:* `Research.RecruitedForecastAdaptation.repeated_depression_bound` · *Geltung:* Reelle Iteration der weichen Depression an derselben Afferenz. · *Annahmen:* — · *Ziele:* G0 Stabilität, G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-225 · *Status:* bewiesen

*NERVA:* Erfasst die Abnahme über wiederholte unbestätigte Ankünfte.

**KM-227 · SUF · Unterdrückung eines alten Vorhersagepfads unter der Schwelle**

> Liegt die obere Schranke der Gewichtsspur unter der betrachteten Schwelle, liegt auch das tatsächliche reelle Gewicht darunter.

*Lean:* `Research.RecruitedForecastAdaptation.obsolete_weight_below_threshold` · *Geltung:* Reelle Synapsenspur nach wiederholten abgeschlossenen Depressionsereignissen. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-226 · *Status:* bewiesen

*NERVA:* Gibt eine prüfbare hinreichende Bedingung für die Abschwächung veralteter Vorhersagen.

**KM-228 · LAW · Fester Abstand zweier nativer Einzelantworten**

> Zwei verschiedene Einzelzellantworten unterscheiden sich an genau zwei Koordinaten.

*Lean:* `Research.RecruitedGeneralization.distinct_motor_distance` · *Geltung:* Binärer Motorvektor mit genau einer aktiven Zelle je Antwort. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation, G6 Generalisierung · *Hängt ab von:* KM-188 · *Status:* bewiesen

*NERVA:* Legt die absolute Hamming-Marge für den Generalisierungstest fest.

**KM-229 · IMP · Stille liefert keine Generalisierungsmarge**

> Ein vollständig stummer Motorvektor hat Abstand eins zu jeder Einzelzellantwort.

*Lean:* `Research.RecruitedGeneralization.silence_motor_distance` · *Geltung:* Stummer binärer Vektor und native Einzelzellantwort. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* KM-228 · *Status:* bewiesen

*NERVA:* Schließt eine Gleichsetzung der stummen Ausgabe mit selektiver Generalisierung aus.

**KM-230 · SUF · Ungezeigte Zeitabstände können den nativen Ausgang erhalten**

> Ankünfte derselben zwei Quellen innerhalb des geschlossenen Beobachtungsfensters liefern denselben Ausgang wie der entsprechende diskrete Vollreiz.

*Lean:* `Research.RecruitedGeneralization.within_window_motor_transfer` · *Geltung:* Diskreter Abgleich mit gegebenem Fensterstart und unverändertem Zustand. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begründet den Vergleich der zurückgehaltenen Zeitvarianten innerhalb des Fensters.

**KM-231 · NEC · Ein beobachtetes Paar benötigt gemeinsame Stütze**

> Eine positive Ankunftsmenge ohne beide Quellen kann die gemeinsame Beobachtung beider Quellen nicht abdecken.

*Lean:* `Research.RecruitedGeneralization.reject_pair_without_joint_support` · *Geltung:* Endliche Mengen sichtbarer Quellen desselben Pools. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Präzisiert die Abweisung einer neuen Kombination aus zwei im Pool sichtbaren Quellen.

**KM-232 · SUF · Eine gestützte Einzelquelle erfüllt die Abdeckung**

> Die Abdeckung einer beobachteten Einzelquelle bleibt erfüllt, wenn die Quelle positiv vertreten ist.

*Lean:* `Research.RecruitedGeneralization.covered_singleton_accepted` · *Geltung:* Einzelne sichtbare Quelle und endliche positive Ankunftsmenge. · *Annahmen:* — · *Ziele:* G3 Assoziation, G6 Generalisierung · *Hängt ab von:* KM-231 · *Status:* bewiesen

*NERVA:* Erhält die Möglichkeit des Teilreizabrufs bei der gemeinsamen Quellenabdeckung.

**KM-233 · SUF · Formaler Generalisierungszeuge mit ungezeigtem Teilreiz**

> Das diskrete rekrutierte Netz erfüllt G6 an einem festen nativen Ausgang mit Marge eins und ungezeigtem Teilreiz.

*Lean:* `Research.RecruitedGeneralization.g6_unseen_partial_cue` · *Geltung:* Diskretes 4×8×4-Netz nach zwei disjunkten Paaren mit fester Zellpriorität und demselben erreichbaren Auswertungszustand. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation, G6 Generalisierung · *Hängt ab von:* KM-161 · *Status:* bewiesen

*NERVA:* Liefert einen konstruktiven Zeugen für die Existenz von Generalisierung bei lokal erlernten Gewichten.

**KM-234 · SUF · Zwei disjunkte Stützen geben gemeinsam zwei Antworten**

> Sind zwei nichtleere Stützen disjunkt und bilden die gesamte Beobachtung, aktiviert die Abdeckungsregel beide.

*Lean:* `Research.RecruitedRecombination.two_disjoint_supports_activate_both` · *Geltung:* Zwei Kandidaten in einem Pool mit endlichen Quellenmengen. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Formuliert die hinreichende Bedingung für die gleichzeitige Rekombination.

**KM-235 · NEC · Eine unbelegte beobachtete Quelle unterdrückt die Kombination**

> Eine vollständige erste Stütze und eine weitere Quelle ohne vollständige zweite Stütze liefern keine kombinierte Antwort.

*Lean:* `Research.RecruitedRecombination.uncovered_source_rejects_combination` · *Geltung:* Zwei Kandidaten mit einer überzähligen beobachteten Quelle. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-234 · *Status:* bewiesen

*NERVA:* Legt ein Kontrollkriterium für unvollständige Kombinationen fest.

**KM-236 · IMP · Ein Einzelsieger-Ausgang verfehlt die Summe zweier Antworten**

> Eine kombinierte Antwortzahl von höchstens eins weicht von der Summe zweier Einzelantworten um mindestens eins ab.

*Lean:* `Research.RecruitedRecombination.single_winner_cannot_sum` · *Geltung:* Skalarer Ausgabewert als Zahl aktiver Motorzellen. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begründet die Kontrolle mit Mehrfachauswahl nur in der Verarbeitungsschicht.

**KM-237 · LAW · Überlappende Stütze kann eine mögliche Abdeckung blockieren**

> Eine priorisierte Stütze aus je einer Quelle zweier disjunkter Paare kann die zulässige Abdeckung der vier Quellen blockieren.

*Lean:* `Research.RecruitedRecombination.greedy_overlap_counterexample` · *Geltung:* Vier Quellen und eine geordnete Liste von zwei beziehungsweise drei Kandidaten. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-234 · *Status:* bewiesen

*NERVA:* Grenzt die Geltung der lokalen Prioritätenregel bei überlappenden Erfahrungen ab.

**KM-238 · SUF · Formaler G7-Zeuge mit ungezeigtem kombinierten Reiz**

> Ein reduzierter Pool erfüllt G7 mit Fehler null und Trennmarge eins für zwei separat erworbene disjunkte Reize.

*Lean:* `Research.RecruitedRecombination.g7_disjoint_volleys` · *Geltung:* Vier Quellen und zwei lokal belegte Plätze. Der kombinierte Reiz wurde vorher nie gezeigt. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G7 Rekombination · *Hängt ab von:* KM-234 · *Status:* bewiesen

*NERVA:* Belegt die Existenz exakter Superposition bei lokaler Belegung.

**KM-239 · IMP · Fehlergrenze bei identischer Vorhersage**

> Zwei Ziele mit demselben skalaren Vorhersagewert haben bei Fehlertoleranz err einen Abstand von höchstens 2 · err.

*Lean:* `Research.RecruitedContextPrediction.shared_readout_error_bound` · *Geltung:* Reelle Zielwerte und deterministischer skalarer Ausgang. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Der aktuelle Reiz allein kann verschiedene kontextabhängige Folgen unter dieser Fehlerschranke nicht vorhersagen.

**KM-240 · SUF · Zwei beschränkte Afferenzen können gemeinsam auslösen**

> Die Gewichtsobergrenze liegt unter der Schwelle. Jede der beiden Afferenzen bleibt einzeln darunter und ihre Summe erreicht die Schwelle.

*Lean:* `Research.RecruitedContextPrediction.both_afferents_needed` · *Geltung:* Zwei Impulse ohne zusätzliche gespeicherte Membranspannung. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beschreibt die Schwellenbedingung der beiden zeitlich abgestimmten Pfade.

**KM-241 · LAW · Verzögerte Pfade synchronisieren zwei Reize**

> Ein längerer Pfad mit zusätzlicher Verzögerung um ein Reizintervall trifft mit dem kurzen Pfad des nächsten Reizes zusammen.

*Lean:* `Research.RecruitedContextPrediction.two_delay_paths_align` · *Geltung:* Gleiche Motorlatenz und fester Abstand zwischen Reizen. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-220 · *Status:* bewiesen

*NERVA:* Bestimmt, wann ältere und aktuelle Aktivität gemeinsam vor der nächsten Eingabe ankommen.

**KM-242 · SUF · Lokal gelernte Kontextfolgen haben exakte Vorhersagen**

> Nach vier beobachteten Folgen geben zwei an jeder Zielzelle erworbene Stützen je Kontext exakt den erwarteten Folgereiz aus.

*Lean:* `Research.RecruitedContextPrediction.four_contextual_predictions_exact` · *Geltung:* Zwei Kontextreize, zwei aktuelle Reize und vier getrennte Folgereize im diskreten Modell. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-240, KM-241 · *Status:* bewiesen

*NERVA:* Erzeugt verschiedene Vorhersagen für denselben aktuellen Reiz in unterschiedlichen Kontexten.

**KM-243 · NEC · Ein allein gezeigter Kontextreiz gibt keine Vorhersage aus**

> Wird nur einer der beiden Reize gezeigt, bleibt die Vorhersage im reduzierten Modell null.

*Lean:* `Research.RecruitedContextPrediction.context_ablations_silent` · *Geltung:* Isolierte ältere und jüngere Eingabe nach denselben vier Lernfolgen. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-242 · *Status:* bewiesen

*NERVA:* Gibt ein Gegenkriterium zur Erklärung durch einen einzelnen Hinweisreiz.

**KM-244 · SUF · G4-Zeugen für vier lokal gelernte Folgen**

> Jede beobachtete Folge erfüllt G4 mit Toleranz eins und Trennmarge vier. Nach den beiden Kontextreizen ist der Fehler null.

*Lean:* `Research.RecruitedContextPrediction.g4_after_local_context_learning` · *Geltung:* Erreichbarer Lernzustand und feste Messskala für acht diskrete Reize. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* KM-242 · *Status:* bewiesen

*NERVA:* Beweist das formale Vorhersageziel für mehrere Folgen mit gemeinsamem aktuellen Reiz.

**KM-245 · SUF · Vorhersage und Zeittransfer im selben System**

> Dasselbe gelernte System erfüllt G4 mit Fehlertoleranz eins und G6 mit Trennmarge vier bei einer ungezeigten zeitlichen Verschiebung.

*Lean:* `Research.RecruitedContextPrediction.joint_context_prediction_generalization` · *Geltung:* Diskretes Zeitfenster und zwei lokal gespeicherte Quellstützen am Ziel. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* KM-244 · *Status:* bewiesen

*NERVA:* Belegt die formale Kopplung von Vorhersage und Generalisierung.

**KM-246 · LAW · Quellzeitindex entspricht der strikten Bestätigung**

> Das geschlossene Intervall im Quellzeitindex erfasst genau die Impulse, deren verzögerte Ankunft im strikten Bestätigungsfenster liegt.

*Lean:* `Research.RecruitedForecastGrowth.source_range_iff_confirmation` · *Geltung:* Ganzzahlige Zeit, Verzögerung kleiner als Beobachtungszeit und Fenster von mindestens zwei Zeitschritten. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* KM-223, KM-224 · *Status:* bewiesen

*NERVA:* Erlaubt lokal bestätigte Bildung auch vor der Existenz des betreffenden Kontakts.

**KM-247 · SUF · Einfügen erhält die Kontaktquote**

> Eine neue Quelle wird bei freier Quote als einzelner Kontakt eingetragen. Die Quote bleibt erfüllt.

*Lean:* `Research.RecruitedForecastGrowth.single_admission_preserves_quota` · *Geltung:* Endliche Menge vorhandener Quellen an einem Ziel für dieselbe Verzögerung. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Legt die lokale Prüfvorschrift beim Einfügen fest.

**KM-248 · LAW · Wiederholte Einfügung erhält die Quote**

> Eine Folge von Quellauswahlen wahrt die Quote, wenn die Ausgangsmenge die Quote wahrt.

*Lean:* `Research.RecruitedForecastGrowth.repeated_admission_preserves_quota` · *Geltung:* Endliche Liste von Quellereignissen und feste Quote. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* KM-247 · *Status:* bewiesen

*NERVA:* Begrenzt die Anzahl der gespeicherten Kandidaten während weiteren Lernens.

**KM-249 · SUF · Kontaktbudget wächst linear in der Zielzahl**

> Die Anzahl der Kandidaten ist höchstens Zielzahl mal Anzahl der Verzögerungen mal Quote je Ziel und Verzögerung.

*Lean:* `Research.RecruitedForecastGrowth.candidate_contact_budget` · *Geltung:* Endliche Ziel- und Verzögerungsmengen sowie dieselbe lokale Obergrenze. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* KM-248 · *Status:* bewiesen

*NERVA:* Gibt eine strukturelle Obergrenze für die dünn besetzte Vorhersageschicht.

**KM-250 · LAW · Unbestätigte Nullgewichte bleiben null**

> Aus Gewicht null ergibt jede Anzahl aufeinanderfolgender unbestätigter Ankünfte wieder Gewicht null.

*Lean:* `Research.RecruitedForecastGrowth.only_unconfirmed_keeps_zero` · *Geltung:* Reelle weiche Gewichtsänderung mit unterer Schranke null. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* KM-226 · *Status:* bewiesen

*NERVA:* Erklärt, warum vorab angelegte Kandidaten ohne Bestätigung keine positive Vorhersage tragen.

**KM-252 · LAW · Geänderter Kandidat beginnt eine neue Konkurrenzspur**

> Eine abweichende Beobachtung mit einer anderen Quelle startet ihren eigenen Zähler bei eins.

*Lean:* `Research.RecruitedForecastReplacement.different_challenger_restarts` · *Geltung:* Ein beobachteter Zielkontakt und zwei verschiedene zulässige Quellidentitäten. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-246 · *Status:* bewiesen

*NERVA:* Verhindert, dass wechselnde einzelne Hinweise denselben Bestandskontakt verdrängen.

**KM-253 · LAW · Bestätigung löscht die Konkurrenzspur**

> Eine Bestätigung des Bestandskontakts beendet seine offene Konkurrenzspur.

*Lean:* `Research.RecruitedForecastReplacement.confirmation_resets` · *Geltung:* Eine lokale Beobachtung mit passender Ankunft des Bestandskontakts. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-246 · *Status:* bewiesen

*NERVA:* Erhält einen Pfad, der beim lokalen Folgereiz weiterhin wirksam ist.

**KM-254 · SUF · Gleiche abweichende Beobachtungen bauen Evidenz auf**

> Aufeinanderfolgende Beobachtungen für dieselbe Alternative erhöhen ihren Zähler auf die genaue Beobachtungszahl.

*Lean:* `Research.RecruitedForecastReplacement.repeated_challenger_counts` · *Geltung:* Ein Bestandskontakt ohne Bestätigung und eine gleichbleibende Alternative. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-252, KM-253 · *Status:* bewiesen

*NERVA:* Legt die Bedingung für Ersatz bei fortgesetzter Änderung fest.

**KM-255 · LAW · Austausch lässt die Kontaktquote unverändert**

> Das Entfernen eines vorhandenen Kontakts und Einfügen einer neuen Quelle bewahrt die Kardinalität.

*Lean:* `Research.RecruitedForecastReplacement.full_replacement_preserves_quota` · *Geltung:* Endliche Quellenmenge an einem Ziel und einer Verzögerung, frische Alternative. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-249 · *Status:* bewiesen

*NERVA:* Ermöglicht strukturelles Umlernen bei bereits ausgeschöpfter Quote.

**KM-256 · LAW · Stille erhöht die lokale Evidenz nicht**

> Ohne Beobachtung bleibt der Zustand einer offenen Konkurrenzspur erhalten.

*Lean:* `Research.RecruitedForecastReplacement.silence_preserves_evidence` · *Geltung:* Diskreter Zustand zwischen lokalen Beobachtungsereignissen. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-254 · *Status:* bewiesen

*NERVA:* Verhindert strukturelles Umlernen allein aufgrund einer Reizpause.

**KM-257 · LAW · Ein lokaler Ersatz erhält andere Pfade**

> Der Ersatz eines langen Pfads ändert weder kurze Pfade noch lange Pfade an anderen Zielzellen.

*Lean:* `Research.RecruitedForecastReplacement.replacement_preserves_other_paths` · *Geltung:* Je ein langer und kurzer Pfad pro Ziel im diskreten Modell. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-255 · *Status:* bewiesen

*NERVA:* Präzisiert den Erhalt der anderen Kontaktidentitäten bei selektivem Umlernen.

**KM-258 · LAW · Eine exklusive Quelle hat genau einen Kandidaten**

> Unter den zulässigen Zellen stützt genau eine Zelle die Quelle, wenn jede stützende Zelle mit ihr übereinstimmt.

*Lean:* `Research.RecruitedUniqueCover.private_source_iff_one_candidate` · *Geltung:* Endliche Kandidatenmenge und eine gegebene beobachtete Quelle. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verbindet die Beobachtung einer exklusiven Quelle mit der Besitzerzählung im Pool.

**KM-259 · NEC · Jede Abdeckung enthält die erzwungenen Zellen**

> Jede vollständige Auswahl innerhalb der zulässigen Kandidaten enthält die Zellen mit mindestens einer exklusiven Quelle.

*Lean:* `Research.RecruitedUniqueCover.forced_cell_in_every_cover` · *Geltung:* Endliche Quellmengen und vollständig beobachtete Stützen. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-258 · *Status:* bewiesen

*NERVA:* Beweist die notwendige Auswahl aus lokalen Besitzern.

**KM-260 · SUF · Eine vollständige erzwungene Abdeckung ist eindeutig**

> Decken die erzwungenen Zellen alle beobachteten Quellen ab, ist ihre Auswahl die einzige irredundante Abdeckung.

*Lean:* `Research.RecruitedUniqueCover.forced_cover_is_unique_irredundant` · *Geltung:* Irredundanz über echte Teilmengen. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-259 · *Status:* bewiesen

*NERVA:* Erlaubt ein gemeinsames Auslösen ohne willkürliche Auswahl zwischen Kandidaten.

**KM-261 · LAW · Eindeutigkeit entspricht vollständiger erzwungener Abdeckung**

> Genau dann gibt es eine einzige irredundante Abdeckung, wenn die erzwungenen Zellen zusammen alle beobachteten Quellen abdecken.

*Lean:* `Research.RecruitedUniqueCover.unique_irredundant_iff_forced_cover` · *Geltung:* Beliebige endliche Kandidatenfamilie und sichtbare Quellmenge. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-259, KM-260 · *Status:* bewiesen

*NERVA:* Begründet die Zählregel sowie die Unterdrückung mehrdeutiger und unvollständiger Eingaben.

**KM-262 · LAW · Gemeinsame Quelle erlaubt eindeutige Rekombination**

> Zwei Paarstützen mit gemeinsamer Quelle werden zusammen ausgewählt. Die dritte Paarstütze über dieselben drei Eingänge macht die Auswahl mehrdeutig.

*Lean:* `Research.RecruitedUniqueCover.shared_source_selection` · *Geltung:* Drei Quellen und zwei beziehungsweise drei vollständig sichtbare Zweierstützen. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-261 · *Status:* bewiesen

*NERVA:* Erfasst das Zusammenwirken zweier gelernter Muster sowie die Dreieckskontrolle.

**KM-263 · LAW · Entbehrliche Brücke wird übergangen**

> Die äußeren Stützen einer Viererkette decken die Eingabe eindeutig ab. Die mittlere Stütze bleibt ungewählt.

*Lean:* `Research.RecruitedUniqueCover.redundant_bridge_is_omitted` · *Geltung:* Vier Quellen und drei vollständig beobachtete Stützen in einer Kette. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-237, KM-261 · *Status:* bewiesen

*NERVA:* Behebt die zuvor nachgewiesene Blockade durch priorisierte Überlappung.

**KM-264 · SUF · G7-Zeuge für zwei Reize mit gemeinsamer Quelle**

> Ein reduzierter Pool erfüllt G7 mit Fehler null und Trennmarge eins für zwei getrennt gelernte Reize mit gemeinsamer Eingangsquelle.

*Lean:* `Research.RecruitedUniqueCover.g7_overlapping_volleys` · *Geltung:* Drei Quellen, zwei lokal belegte Plätze und gemeinsamer ungezeigter Dreierreiz. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-238, KM-262 · *Status:* bewiesen

*NERVA:* Belegt die exakte Superposition überlappender Gedächtnisinhalte im geprüften Modell.

**KM-266 · LAW · Vollständige Stütze erfordert ihren Kontext**

> Eine kontextgebundene Stütze ist genau dann vollständig, wenn alle ihre Nutzquellen und ihre Kontextquelle anwesend sind.

*Lean:* `Research.RecruitedContextualCover.eligible_in_context_iff` · *Geltung:* Disjunkte Quellkoordinaten für Nutzreiz und Kontext. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-261 · *Status:* bewiesen

*NERVA:* Begründet den Ausschluss einer mit einem anderen Kontext erworbenen Zelle.

**KM-267 · NEC · Fehlender Kontext lässt die Stütze unvollständig**

> Ohne beobachtete Kontextquelle kann keine kontextgebundene Stütze vollständig sein.

*Lean:* `Research.RecruitedContextualCover.without_prefix_no_contextual_support` · *Geltung:* Eine oder mehrere gespeicherte Stützen mit jeweils einer Kontextquelle. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination · *Hängt ab von:* KM-266 · *Status:* bewiesen

*NERVA:* Erfasst die selektive Abweisung eines unvollständigen Abrufreizes.

**KM-268 · SUF · Beschränkter Zeitversatz passt ins Koinzidenzfenster**

> Nutzreizdauer und maximaler Versatz der Kontextquelle begrenzen die gemeinsame Ankunftsspanne.

*Lean:* `Research.RecruitedContextualCover.jitter_fits_coincidence_window` · *Geltung:* Geordnete erste und letzte Ankunft des Nutzreizes und symmetrische Schranke für den Versatz des Relais. · *Annahmen:* — · *Ziele:* G6 Generalisierung, G7 Rekombination · *Hängt ab von:* KM-266 · *Status:* bewiesen

*NERVA:* Verbindet Zeitvariation mit vollständiger Beobachtung im Koinzidenzfenster.

**KM-269 · LAW · Kontext unterscheidet zwei Rekombinationen derselben Eingabe**

> Vier kontextgebundene Lernereignisse ergeben zwei verschiedene eindeutige Antworten auf denselben Dreierreiz.

*Lean:* `Research.RecruitedContextualCover.context_refines_ambiguous_payload` · *Geltung:* Drei Nutzquellen, zwei erworbene Kontextquellen und vier überlappende Paarmuster. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-262, KM-266 · *Status:* bewiesen

*NERVA:* Zeigt die Auswahl zweier gelernten Teilantworten per früherem Reiz.

**KM-270 · LAW · Unvollständige oder konkurrierende Kontextreize bleiben stumm**

> Fehlender, ungesehener oder gleichzeitig konkurrierender Kontext sowie ein Präfix allein lassen die Ausgabe stumm.

*Lean:* `Research.RecruitedContextualCover.incomplete_or_competing_cues_are_silent` · *Geltung:* Vier gelernte kontextgebundene Stützen im reduzierten Modell. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-267, KM-269 · *Status:* bewiesen

*NERVA:* Erklärt die definierten Negativkontrollen der vollständigen Abdeckung.

**KM-271 · IMP · Ein fester Nutzreiz-Ausleser kann beide Antworten nicht liefern**

> Jede feste Funktion desselben Nutzreizes verfehlt mindestens eines der beiden geforderten kontextabhängigen Ergebnisse.

*Lean:* `Research.RecruitedContextualCover.fixed_payload_readout_cannot_reproduce_both_contexts` · *Geltung:* Derselbe gespeicherte Zustand und zwei verschiedene Kontextreize. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-269 · *Status:* bewiesen

*NERVA:* Formuliert, warum eine zustandsabhängige Antwort auf denselben sensorischen Nutzreiz nötig ist.

**KM-272 · LAW · Ein breiterer Reiz belegt keinen weiteren Platz**

> Eine Quellmenge oberhalb der Erwerbsgröße verändert die gespeicherten Einzelstützen nicht.

*Lean:* `Research.RecruitedContinualCover.wide_volley_does_not_reserve_slot` · *Geltung:* Abgeschlossene lokale Koinzidenzfenster und feste Erwerbsgröße. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-269 · *Status:* bewiesen

*NERVA:* Erhält freie Plätze für Einzelerfahrungen, während breitere Reize abgerufen werden.

**KM-273 · LAW · Eine späte Quelle kann vorzeitigen Erwerb verhindern**

> Eine weitere verschiedene Quelle lässt einen vorläufig passenden Reiz über die Erwerbsgröße wachsen und verhindert die Reservierung.

*Lean:* `Research.RecruitedContinualCover.late_source_prevents_premature_reservation` · *Geltung:* Ein beobachteter Teilreiz mit freier Kapazität und eine weitere Quelle im selben Fenster. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-272 · *Status:* bewiesen

*NERVA:* Begründet, warum die Strukturentwicklung das Ende des Koinzidenzfensters abwartet.

**KM-274 · LAW · Neue Bestätigung erhält die alten Stützen**

> Die frühere Liste bleibt Präfix der Liste nach lokaler Bestätigung.

*Lean:* `Research.RecruitedContinualCover.confirmation_preserves_old_supports` · *Geltung:* Erwerb in freien Plätzen ohne Pruning im reduzierten Modell. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-272 · *Status:* bewiesen

*NERVA:* Isoliert die Erhaltung alter Stützen durch die Bestätigungsregel.

**KM-275 · LAW · Eine beim Abruf unvollständige neue Stütze verändert die Auswahl nicht**

> Wird einem Speicher eine Stütze hinzugefügt, deren Quellenmenge nicht vollständig im Reiz liegt, bleibt seine Auswahl gleich.

*Lean:* `Research.RecruitedContinualCover.unrelated_support_preserves_selection` · *Geltung:* Beliebige endliche beobachtete Quellenmenge und vollständige Stützenwahl. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-261, KM-266 · *Status:* bewiesen

*NERVA:* Verbindet isolierte Bestätigung und Erhalt des Abrufs früher gelernter Erfahrungen.

**KM-276 · SUF · Weiterlernen vervollständigt B bei erhaltenem A-Abruf**

> Das reduzierte Modell erwirbt die fehlende B-Stütze bei erhaltenem A-Abruf und gibt anschließend beide B-Stützen gemeinsam aus.

*Lean:* `Research.RecruitedContinualCover.live_context_acquisition_and_preservation` · *Geltung:* Zwei Kontexte, drei ursprüngliche Stützen und ein freier Platz. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-269, KM-272, KM-274, KM-275 · *Status:* bewiesen

*NERVA:* Belegt eine kontrollierte Verbindung von kontinuierlichem Lernen und Rekombination.

**KM-277 · LAW · Ein Austausch erhält die Größe der Stütze**

> Wenn bei zwei Stützen auf jeder Seite genau eine Quelle fehlt, besitzen beide dieselbe Anzahl an Quellen.

*Lean:* `Research.RecruitedSaturatedCover.one_exchange_preserves_degree` · *Geltung:* Endliche Quellmengen für einen belegten Platz. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-274 · *Status:* bewiesen

*NERVA:* Begründet den Erhalt der Kontaktzahl bei Umschreibung eines belegten Platzes.

**KM-278 · LAW · Wiederholte übereinstimmende Fenster zählen weiter**

> Ein Lauf gleichartiger Beobachtungen erhöht den lokalen Zähler genau um die Zahl dieser Fenster.

*Lean:* `Research.RecruitedSaturatedCover.matching_windows_accumulate` · *Geltung:* Ein abwesender Kontakt und eine feste alternative Quelle. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* KM-254 · *Status:* bewiesen

*NERVA:* Bestimmt die Zahl koinzidenter Wiederholungen vor dem Austausch.

**KM-279 · LAW · Erneute alte Erfahrung löscht den Ausreißer**

> Die Rückkehr des alten Reizes löscht die vorherige Evidenz. Zwei weitere übereinstimmende Fenster ergeben anschließend genau Evidenz zwei.

*Lean:* `Research.RecruitedSaturatedCover.incumbent_resets_outlier` · *Geltung:* Lokaler Zähler für einen Austausch und ein dazwischenliegendes unabhängiges Fenster. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* KM-278 · *Status:* bewiesen

*NERVA:* Verhindert, dass eine durch den alten Reiz unterbrochene Folge vorzeitig einen Kontakt verdrängt.

**KM-280 · SUF · Wechsel und Rückwechsel bestimmen denselben Platz**

> Der Wechsel und sein Rückwechsel wählen jeweils die eindeutige kontextgebundene Stütze und erhalten die drei anderen Plätze.

*Lean:* `Research.RecruitedSaturatedCover.reversible_exchange_has_unique_slot` · *Geltung:* Vier belegte Stützen, fünf Nutzquellen und zwei Präfixe. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-266, KM-277 · *Status:* bewiesen

*NERVA:* Belegt die selektive Änderung und Wiederherstellung derselben lokalen Assoziation.

**KM-281 · LAW · Mehrdeutige Umschreibung bleibt aus**

> Passen zwei belegte Stützen zum gleichen einstelligen Austausch, gibt der Selektor keinen Austausch zurück.

*Lean:* `Research.RecruitedSaturatedCover.ambiguous_exchange_abstains` · *Geltung:* Kontrollreiz in einem vollen reduzierten Pool. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-277, KM-280 · *Status:* bewiesen

*NERVA:* Vermeidet die Verdrängung eines von zwei gleichberechtigten Gedächtnisplätzen.

**KM-282 · SUF · Andere Rekombinationen bleiben nach dem Austausch erhalten**

> A behält seine beiden Antworten. B gibt beide passenden Teile für die neue Kombination aus und weist die ersetzte gemeinsame Eingabe ab.

*Lean:* `Research.RecruitedSaturatedCover.replacement_preserves_other_joint_recall` · *Geltung:* Ein bestätigter Austausch bei vier belegten Stützen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-269, KM-275, KM-280 · *Status:* bewiesen

*NERVA:* Prüft Abruf und Interferenzbegrenzung nach bestätigtem Umlernen.

**KM-283 · LAW · Sammelstornierung entspricht einzelnen Stornierungen**

> Einzelne Stornierungen und ein gemeinsamer Filter behalten dieselbe Ereignisfolge.

*Lean:* `Research.RecruitedPoolScaling.batch_equals_individual` · *Geltung:* Geordnete Folge aus Ankünften mit Kontakt-ID und anderen Ereignissen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-277 · *Status:* bewiesen

*NERVA:* Begründet die gemeinsame Stornierung nach mehreren Kontaktwechseln in derselben Transaktion.

**KM-284 · LAW · Externe Ereignisse bleiben bei Kontaktwechsel erhalten**

> Ein Ereignis ohne zugeordnete Kontakt-ID wird durch eine Kontaktstornierung nicht entfernt.

*Lean:* `Research.RecruitedPoolScaling.external_event_is_retained` · *Geltung:* Abstrakte Ereignisfolge mit optionaler Kontakt-ID. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* KM-283 · *Status:* bewiesen

*NERVA:* Erhält externe Reize und lokale Taktsignale bei der Strukturtransaktion.

**KM-285 · LAW · Ankünfte auf erhaltenen Kontakten bleiben im Fahrplan**

> Ein geplantes Ereignis auf einem unberührten Kontakt bleibt nach der Stornierung in der Ereignisfolge.

*Lean:* `Research.RecruitedPoolScaling.untouched_arrival_is_retained` · *Geltung:* Abstrakte Ereignisfolge und bekannte Menge abgelöster Kontakt-IDs. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-283 · *Status:* bewiesen

*NERVA:* Erhält bereits unterwegs befindliche Spikes auf unberührten Pfaden.

**KM-286 · LAW · Stornierung erhält die Reihenfolge der verbleibenden Ereignisse**

> Die nach der Stornierung erhaltenen Ereignisse bilden eine Teilfolge in derselben Reihenfolge.

*Lean:* `Research.RecruitedPoolScaling.cancellation_preserves_queue_order` · *Geltung:* Geordnete Ereignisfolge vor Verarbeitung der nächsten Zeitpunkte. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen · *Hängt ab von:* KM-283 · *Status:* bewiesen

*NERVA:* Bewahrt die Einfügereihenfolge bei gemeinsamen Zeitstempeln.

**KM-287 · LAW · Unabhängige Pools sehen ihre eigene Reizfolge**

> Jeder Pool erreicht denselben Zustand wie unter der auf ihn projizierten Reizfolge.

*Lean:* `Research.RecruitedPoolScaling.run_projects_to_each_domain` · *Geltung:* Produktzustand mit strukturell unabhängigen lokalen Komponenten. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-282 · *Status:* bewiesen

*NERVA:* Begründet einen replizierten Lasttest für viele lokale Schaltkreise ohne Querpfade.

**KM-288 · LAW · Gleiche lokale Reihenfolgen bestimmen denselben Endzustand**

> Zwei globale Folgen mit identischer Projektion pro Pool ergeben denselben Produktzustand.

*Lean:* `Research.RecruitedPoolScaling.equal_local_streams_give_equal_state` · *Geltung:* Unabhängige Poolzustände mit identischen lokalen Ereignisfolgen und demselben Anfangszustand. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-287 · *Status:* bewiesen

*NERVA:* Schränkt die Geltung der Parallelisierung auf unabhängig verarbeitete Ereignisse ein.

**KM-289 · SUF · Ein getrenntes Raster bestimmt eine passende Verzögerung**

> Eine Beobachtung im Bestätigungsfenster identifiziert die passende Verzögerung eindeutig, wenn die Rasterabstände hinreichend groß sind.

*Lean:* `Research.RecruitedLearnedRelay.separated_grid_identifies_arrival` · *Geltung:* Ganzzahlige Zeitstempel, endliches Laufzeitraster und strikt begrenztes Bestätigungsfenster. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G7 Rekombination · *Hängt ab von:* KM-268 · *Status:* bewiesen

*NERVA:* Verbindet lokale Beobachtungen mit dem Erwerb genau einer Laufzeit für den Kontexthinweis.

**KM-290 · LAW · Ein vorzeitiger Nutzreiz bestätigt keinen Querpfad**

> Liegt die Beobachtung zu früh und sind die Rasterzeiten ausreichend getrennt, bestätigt sie keinen Laufzeitkandidaten.

*Lean:* `Research.RecruitedLearnedRelay.earlier_payload_cannot_form_cross_route` · *Geltung:* Früher sekundärer Nutzreiz vor der passenden virtuellen Ankunft. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G7 Rekombination · *Hängt ab von:* KM-289 · *Status:* bewiesen

*NERVA:* Erklärt die getrennte Bindung der beiden Relais anhand der Reihenfolge der Nutzspikes.

**KM-291 · NEC · Ein gerade vorhandener Nutzreiz ist kein früherer Hinweis**

> Liegt die mögliche Laufzeit über dem verstrichenen Abstand, landet der Kandidat nicht vor der beobachteten Afferenz.

*Lean:* `Research.RecruitedLearnedRelay.recent_payload_cannot_supply_long_route` · *Geltung:* Kandidat aus dem aktuellen Nutzreiz außerhalb der kausalen Bestätigungsspanne. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-289 · *Status:* bewiesen

*NERVA:* Schließt die aktuellen Nutzsensoren als lange Präfixafferenzen im Prüfprotokoll aus.

**KM-292 · LAW · Ein gemeinsames Zeitfenster kann zwei Relais bestätigen**

> Liegen zwei Beobachtungen strikt im passenden Fenster, kann dieselbe Laufzeit an beiden Relais bestätigt werden.

*Lean:* `Research.RecruitedLearnedRelay.shared_window_can_confirm_two_relays` · *Geltung:* Zwei lokale Bestätigungsstellen und ein gemeinsamer früherer Quellspike. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-289 · *Status:* bewiesen

*NERVA:* Erklärt, wie bei laufender Formation ein Querpfad für einen kombinierten Abruf entsteht.

**KM-293 · SUF · Zwei Bestätigungen können die Relaisschwelle erreichen**

> Ausgehend von null ist ein einzelner Anstieg unterschwellig und zwei Anstiege überschreiten die Schwelle oder erreichen sie, wenn die Kappung mindestens an der Schwelle liegt.

*Lean:* `Research.RecruitedLearnedRelay.two_confirmations_can_cross_threshold` · *Geltung:* Zwei aufeinanderfolgende Gewichtserhöhungen einer zuvor stillen Leitung ohne Abnahme. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G7 Rekombination · *Hängt ab von:* KM-289 · *Status:* bewiesen

*NERVA:* Trennt die erste strukturelle Anlage von der späteren Fähigkeit, selbst einen Relaisspike auszulösen.

**KM-294 · SUF · Das Versuchsraster trennt passendes und verschobenes Timing**

> Jeder der vier Versuchsabstände führt genau zur passenden Laufzeit. Früher Nutzspike und verschobenes Raster lassen die Kandidatenmenge leer.

*Lean:* `Research.RecruitedLearnedRelay.protocol_grid_and_controls` · *Geltung:* Vier Laufzeiten sowie zwei zeitliche Negativkontrollen aus LR-0044. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G7 Rekombination · *Hängt ab von:* KM-289, KM-290 · *Status:* bewiesen

*NERVA:* Bindet die nativen Kontrollbedingungen an die strikte lokale Bestätigungsregel.

**KM-295 · LAW · Ein leeres Beobachtungsfenster verändert die Bindung nicht**

> Ohne bestätigende Zielbeobachtung bleiben die Bindung und die bisherige lokale Wechselspur erhalten.

*Lean:* `Research.RecruitedExclusiveRelay.silence_preserves_binding` · *Geltung:* Abstrakter Zustand eines Quell-Laufzeit-Paars. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-278 · *Status:* bewiesen

*NERVA:* Trennt reine Stille von aktiver Wechselbestätigung.

**KM-296 · LAW · Konkurrierende Zielbeobachtungen setzen die Wechselspur zurück**

> Bei mindestens zwei unterschiedlichen Kandidaten bleibt die Bindung erhalten und offene Evidenz wird gelöscht.

*Lean:* `Research.RecruitedExclusiveRelay.competing_targets_cancel_challenge` · *Geltung:* Ein abgeschlossenes Fenster und ein lokaler Quell-Laufzeit-Zustand. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-292 · *Status:* bewiesen

*NERVA:* Verhindert eine Reihenfolgeentscheidung zwischen zwei im Fenster bestätigten Relais.

**KM-297 · LAW · Die beobachtete alte Bindung hat Bestand**

> Sobald das bisherige Ziel im abgeschlossenen Fenster erscheint, bleibt die Bindung erhalten und offene Umleitungsevidenz wird gelöscht.

*Lean:* `Research.RecruitedExclusiveRelay.incumbent_observation_preserves_binding` · *Geltung:* Eine bindende Leitung im reduzierten Modell mit möglichen weiteren Zielbeobachtungen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-279, KM-296 · *Status:* bewiesen

*NERVA:* Schützt den bestehenden Präfixpfad beim erneut präsentierten kombinierten Nutzreiz.

**KM-298 · LAW · Ganzzahlige Zeitstempel bestimmen den genauen Fensterrand**

> Das offene Bestätigungsintervall entspricht auf der ganzzahligen Zeitachse den inklusiven Grenzen von Ankunft plus eins bis zum Fensterrand minus eins.

*Lean:* `Research.RecruitedExclusiveRelay.confirmation_boundary` · *Geltung:* Ganzzahlige Zeitstempel und strikte Bestätigung. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G7 Rekombination · *Hängt ab von:* KM-289 · *Status:* bewiesen

*NERVA:* Bestimmt den Zeitpunkt, an dem alle zulässigen Zielbeobachtungen vorliegen.

**KM-299 · LAW · Ein bekräftigtes Ziel setzt die Bestätigung nach einem Ausreißer zurück**

> Nach einem Ausreißer und einer erneuten Beobachtung des alten Ziels benötigt die Alternative wieder drei eindeutige Beobachtungen.

*Lean:* `Research.RecruitedExclusiveRelay.a_reaffirmed_incumbent_blocks_early_rebinding` · *Geltung:* Zwei Relais und eine Bestätigungsschwelle von drei. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-297 · *Status:* bewiesen

*NERVA:* Erfasst den Unterschied zwischen einem einzelnen Ausreißer und einer anhaltenden Umlenkung.

**KM-300 · SUF · Dieselbe Regel ermöglicht Umleitung und Rückwechsel**

> Drei eindeutige alternative Fenster ändern das Ziel und drei spätere Fenster für das erste Ziel stellen dessen Bindung wieder her.

*Lean:* `Research.RecruitedExclusiveRelay.three_unambiguous_windows_allow_round_trip` · *Geltung:* Zwei Relais, ein Quell-Laufzeit-Paar und eindeutig bestätigende Fenster. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-299 · *Status:* bewiesen

*NERVA:* Prüft die Anpassbarkeit der Zeitbindung ohne ein dauerhaft festgeschriebenes Ziel.

**KM-301 · LAW · Die gemeinsame Zulassung erhält das Kontaktbudget**

> Bei gültigem Anfangsbestand ist die verbleibende Kapazität nach Abzug der Abgänge genau die Obergrenze für neue Quellen.

*Lean:* `Research.RecruitedRelayExchange.fits_iff_capacity` · *Geltung:* Ein Ziel und eine Laufzeit im Zählmodell. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-300 · *Status:* bewiesen

*NERVA:* Prüft die Kapazitätsbedingung während eines gebündelten Routentauschs.

**KM-302 · NEC · Ein volles Ziel braucht eine Freigabe je neuer Quelle**

> Wenn der Platz vollständig belegt ist, darf die Zahl der Zugänge die Zahl der tatsächlich freigegebenen Plätze nicht überschreiten.

*Lean:* `Research.RecruitedRelayExchange.saturated_requires_departure` · *Geltung:* Ein belegter Ziel-Laufzeit-Platz mit gültiger Zahl an Abgängen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-301 · *Status:* bewiesen

*NERVA:* Erfasst die Abhängigkeit eines Wechsels von den benachbarten Abgängen.

**KM-303 · LAW · Eine ausgeglichene Umbuchung bewahrt die Belegung**

> Wenn jedes Ziel ebenso viele Zugänge wie Abgänge hat, hat es danach genau so viele Quellen wie zuvor.

*Lean:* `Research.RecruitedRelayExchange.balanced_exchange_preserves_occupancy` · *Geltung:* Beliebige Menge von Ziel-Laufzeit-Plätzen und tatsächliche Abgänge. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-301 · *Status:* bewiesen

*NERVA:* Begründet den Erhalt der Belegung für geschlossene Tauschzyklen.

**KM-304 · SUF · Zwei volle Relais können bestätigte Quellen tauschen**

> Bei Budget eins sind für das Paar entweder keine Änderung oder zwei wechselseitige Änderungen zulässig.

*Lean:* `Research.RecruitedRelayExchange.full_pair_requires_both_moves` · *Geltung:* Zwei voll belegte Relaisplätze bei gemeinsamer Laufzeit. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-302, KM-303 · *Status:* bewiesen

*NERVA:* Verbindet zwei getrennte bestätigte Beobachtungsfolgen mit einem gemeinsamen Umbau.

**KM-305 · NEC · Ein blockiertes Kettenende verhindert vorgelagerte Ankünfte**

> Eine bestätigte Route kann an einem belegten Kettenende ohne Abgang keinen Platz freimachen. Damit ist auch die Ankunft an ihrem Ursprung blockiert.

*Lean:* `Research.RecruitedRelayExchange.blocked_tail_propagates` · *Geltung:* Zwei aufeinanderfolgende Reservierungen mit Platzbudget eins. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-302 · *Status:* bewiesen

*NERVA:* Erfasst, warum ein abgelehnter Wechsel auch seine zugesagte Freigabe zurückzieht.

**KM-306 · NEC · Ein voller Relaisnachfolger muss beim Zugriff freigeben**

> Wenn der Vorgänger seinen Kontakt im Ziel beantragt und die Umbuchung zulässig ist, muss der Nachfolger seinen bisherigen Kontakt abgeben.

*Lean:* `Research.RecruitedRelayCycle.follow` · *Geltung:* Ein voll belegter Relaisplatz mit Kapazität eins in einer Zielpermutation. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-302 · *Status:* bewiesen

*NERVA:* Erfasst die Abhängigkeit zwischen zwei aufeinanderfolgenden Relaiswechseln.

**KM-307 · NEC · Die Freigabepflicht setzt sich entlang der Umlaufbahn fort**

> Von einem beantragten Abgang aus sind bei zulässiger Umbuchung alle endlich vielen Nachfolger auf dem Weg ebenfalls als Abgänge gesetzt.

*Lean:* `Research.RecruitedRelayCycle.follow_iterate` · *Geltung:* Beliebige Iteration einer Relaispermutation, Kapazität eins. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-306 · *Status:* bewiesen

*NERVA:* Erklärt die Kopplung über mehr als zwei Relaisplätze.

**KM-308 · LAW · Ein voller Einzelzyklus lässt nur einen vollständigen oder leeren Tausch zu**

> Erreicht jeder Platz jeden anderen durch Iteration der Permutation, ist die Kapazitätsbedingung genau dann erfüllt, wenn alle oder keine vorgesehenen Abgänge gewählt sind.

*Lean:* `Research.RecruitedRelayCycle.full_cycle_all_or_none` · *Geltung:* Ein zusammenhängender Permutationszyklus voll belegter Plätze mit Kapazität eins. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-303, KM-307 · *Status:* bewiesen

*NERVA:* Verallgemeinert die Kapazitätsaussage über den paarweisen Tausch hinaus.

**KM-309 · IMP · Eine fehlende Freigabe blockiert den unvollständigen Zyklus**

> Bei mindestens einer angeforderten und einer ausbleibenden Freigabe ist die Teilumbuchung eines vollen Zyklus unmöglich.

*Lean:* `Research.RecruitedRelayCycle.missing_release_blocks_cycle` · *Geltung:* Eine einzige volle Umlaufbahn und mindestens ein bestätigter Kandidat. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-308 · *Status:* bewiesen

*NERVA:* Formuliert die Kapazitätserwartung für den Kontrollarm mit fehlender dritter Bestätigung.

**KM-310 · LAW · Kontaktbuchungen disjunkter Domänen kommutieren**

> Zwei Buchungen, die jeweils nur ihre eigenen Zielplätze ändern, erzeugen in beiden Reihenfolgen dieselbe Belegung.

*Lean:* `Research.RecruitedRelayCycle.independent_domain_updates_commute` · *Geltung:* Disjunkte Zielzuordnung und gegebene Änderungen der Belegungszahlen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-301 · *Status:* bewiesen

*NERVA:* Erfasst im Zählmodell die Unabhängigkeit der Buchung nach Kandidatendomänen.

**KM-311 · LAW · Zwei unterschwellige Eingänge lösen gemeinsam den lokalen Marker aus**

> Liegt die Summe zweier Beiträge über der Schwelle oder genau darauf, während jeder einzeln unterschwellig bleibt, benötigt der Marker beide Ankünfte.

*Lean:* `Research.RecruitedRelayFeedback.marker_iff_coincidence` · *Geltung:* Summation zweier Beiträge am selben Zeitpunkt bei positiver Schwelle. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-298 · *Status:* bewiesen

*NERVA:* Prüft die getrennte Notwendigkeit des Nachbarspikes und des lokalen Takts.

**KM-312 · SUF · Die nachgeschaltete Marker-Afferenz kann den Kandidaten bestätigen**

> Liegt die Summe aus Markerversatz und Beobachtungslaufzeit strikt zwischen null und Fensterbreite, fällt die Beobachtung in das gültige Bestätigungsfenster.

*Lean:* `Research.RecruitedRelayFeedback.marker_arrival_confirmed` · *Geltung:* Ganzzahlige Zeitstempel im lokalen Kandidatenfenster. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-298, KM-311 · *Status:* bewiesen

*NERVA:* Bindet den nativen Markerzeitpunkt an die anschließende Laufzeit der Beobachtungsafferenz.

**KM-313 · NEC · Eine zu späte Beobachtung liefert in diesem Fenster keine Evidenz**

> Ab dem Fensterrand fällt die nachgeschaltete Beobachtung außerhalb des offenen Bestätigungsintervalls.

*Lean:* `Research.RecruitedRelayFeedback.delayed_observation_beyond_window` · *Geltung:* Ganzzahlige Zeitstempel mit striktem Fensterschluss. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-298, KM-312 · *Status:* bewiesen

*NERVA:* Bestimmt die zeitliche Grenze der lokalen Rückkopplungswirkung.

**KM-314 · LAW · Die gleiche Eingabe kann nach dem Lernen einen anderen Nachbarvorschlag auslösen**

> Wenn bei gleicher Eingabe zwei Senderzustände verschiedene Relais ausgeben, unterscheiden sich die von ihnen bestätigten Zielvorschläge auch beim Empfänger.

*Lean:* `Research.RecruitedRelayFeedback.sender_change_changes_proposal` · *Geltung:* Bindungsprojektion einer vollständig bestätigten und kapazitätsgültigen Permutation. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-308, KM-311 · *Status:* bewiesen

*NERVA:* Trennt die feste externe Präfixfolge vom beobachteten gelernten Zustand des Nachbarn.

**KM-315 · SUF · Die Richtung der Unterbrechung trennt beide Lernphasen**

> Bei beiden intakten Richtungen rotiert jede Domäne. Eine Unterbrechung des Hinwegs lässt beide Zuordnungen bestehen, eine Unterbrechung des Rückwegs lässt nur die zweite Domäne rotieren.

*Lean:* `Research.RecruitedRelayFeedback.paired_ablation_separates_directions` · *Geltung:* Zwei nacheinander bestätigte Permutationen bei gemeinsamem Anfangszustand und fester Präfixfolge. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-308, KM-314 · *Status:* bewiesen

*NERVA:* Erfasst die Vorhersage für beide gerichteten Unterbrechungen des nativen Versuchs.

**KM-316 · LAW · Die Präfixspur und der Nachbarspike bleiben einzeln unterschwellig**

> Die abfallende Präfixspur und der Nachbarbeitrag sind für jedes nichtnegative Spuralter jeweils kleiner als die Schwelle eins.

*Lean:* `Research.RecruitedPrefixFeedback.individual_contributions_below_threshold` · *Geltung:* Exponentielle Spur mit Zeitkonstante 20 ms, Präfixgewicht 0,65 und Nachbargewicht 0,60. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-311 · *Status:* bewiesen

*NERVA:* Zeigt, dass ein getrenntes Signal an einem ruhenden Marker keine Aktivierung verursacht.

**KM-317 · SUF · Die verbleibende Präfixspur genügt zusammen mit dem Nachbarspike**

> Bis zu einem Spuralter von 6.945 µs erreicht die Summe aus Präfixspur und Nachbarbeitrag die Schwelle eins.

*Lean:* `Research.RecruitedPrefixFeedback.trace_and_feedback_reach_threshold` · *Geltung:* Ein Präfiximpuls, ein Nachbarimpuls und der Zeitbereich des nativen Versuchs. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-311, KM-316 · *Status:* bewiesen

*NERVA:* Erfasst auch die Markeremission in der verspäteten Kontrolle.

**KM-318 · LAW · Gleiche Leitungszeiten heben sich beim relativen Beobachtungszeitpunkt auf**

> Bei gleicher Laufzeit der beiden Wege hängt die relative Beobachtungszeit vom Abstand der Rohpräfixe und von den lokalen Weiterleitungen ab.

*Lean:* `Research.RecruitedPrefixFeedback.common_delay_cancels` · *Geltung:* Zwei gleich lange Präfixwege und ganzzahlige Zeitstempel. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-312 · *Status:* bewiesen

*NERVA:* Erlaubt dieselbe Präfixdifferenz für die vier im Versuch gelernten Laufzeiten.

**KM-319 · SUF · Der geprüfte zeitliche Versatz bleibt innerhalb des Bestätigungsfensters**

> Bei nominalem Beobachtungsversatz von 70 µs und Abweichung bis 25 µs bleibt die Beobachtung strikt nach Ankunft und vor Fensterschluss bei 150 µs.

*Lean:* `Research.RecruitedPrefixFeedback.jitter_grid_confirmed` · *Geltung:* Ganzzahlige Zeitstempel und die geprüften Zeitabstände. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-312, KM-318 · *Status:* bewiesen

*NERVA:* Begründet, warum die drei verschiedenen Rohpräfixabstände Evidenz für dieselbe Bindung liefern.

**KM-320 · IMP · Die verspätete Beobachtung trifft auch keinen anderen Rasterpunkt**

> Der zusätzliche Brückenversatz von 200 µs hebt die Bestätigung der gelernten Laufzeit auf und erreicht beim geprüften Abstand keinen anderen Kandidaten.

*Lean:* `Research.RecruitedPrefixFeedback.delayed_bridge_misses_delay_grid` · *Geltung:* Striktes 150-µs-Fenster, Versatz bis 25 µs und Mindestabstand der Laufzeiten von 1.300 µs. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-313, KM-317, KM-319 · *Status:* bewiesen

*NERVA:* Trennt die Markeremission von der eigentlichen Lernbestätigung.

**KM-321 · LAW · Ein stummes Fenster kann das Gewicht weiter senken**

> Ohne beobachtetes Ziel führt der vollendete Gewichtsschritt unabhängig vom Konfliktschutz zur üblichen begrenzten Abwertung.

*Lean:* `Research.RecruitedAmbiguousFeedback.silence_still_depresses` · *Geltung:* Gewicht eines Altpfads und ein stummes Beobachtungsfenster. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-295, KM-313 · *Status:* bewiesen

*NERVA:* Begrenzt den Schutz auf Konflikte mit vorhandener alternativer Evidenz.

**KM-322 · LAW · Die direkt bestätigte Altverbindung behält die Potenzierung**

> Wenn das bisherige Ziel beobachtet wird, erzeugt der vollendete Schritt seinen normalen begrenzten Zuwachs, auch bei zusätzlichen Beobachtungen.

*Lean:* `Research.RecruitedAmbiguousFeedback.direct_confirmation_still_potentiates` · *Geltung:* Gewicht eines exklusiven Altpfads mit rechtzeitiger eigener Beobachtung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-297 · *Status:* bewiesen

*NERVA:* Trennt den neutralen Konfliktschutz von direkter Nutzungsbestätigung.

**KM-323 · LAW · Die alte Regel senkt das Gewicht auch bei Streit zwischen Alternativen**

> Ohne eigene Bestätigung und ohne Schutz ist das neue Gewicht bei positivem Gewicht und positivem Abwertungsschritt streng kleiner.

*Lean:* `Research.RecruitedAmbiguousFeedback.legacy_loses_weight_without_incumbent` · *Geltung:* Ein Gewichtsschritt mit positiver Abwertung und gegebenen lokalen Beobachtungen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-296, KM-321 · *Status:* bewiesen

*NERVA:* Erklärt, warum der Erhalt der Kontakt-ID im Kontrollarm den Abruf nicht erhält.

**KM-324 · LAW · Eine Folge widersprüchlicher Fenster lässt das geschützte Gewicht konstant**

> Wenn in jedem Fenster mindestens zwei unterschiedliche Alternativen und kein Altziel beobachtet werden, erhält der Schutz das Gewicht nach jeder endlichen Fensterfolge exakt.

*Lean:* `Research.RecruitedAmbiguousFeedback.repeated_ambiguity_preserves_weight` · *Geltung:* Abgeschlossene, dem Altpfad zugeordnete Gewichtsschritte ohne andere Gewichtseingriffe. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-296, KM-321, KM-322 · *Status:* bewiesen

*NERVA:* Gibt die lokale Erhaltungsbedingung für die widersprüchlichen nativen Rückmeldungen an.

**KM-325 · SUF · Nach einem Konflikt benötigt die Alternative wieder drei Fenster**

> Zwei bereits gesammelte Stimmen werden durch zwei verschiedene Alternativen verworfen. Die ersten zwei nachfolgenden eindeutigen Fenster lassen die Bindung bestehen, das dritte lässt wechseln.

*Lean:* `Research.RecruitedAmbiguousFeedback.conflict_requires_fresh_unambiguous_windows` · *Geltung:* Drei Zielplätze und Bestätigungsschwelle drei, abstrahiert vom Platzbudget. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-296, KM-300 · *Status:* bewiesen

*NERVA:* Verknüpft den erhaltenen Abruf mit der weiter bestehenden Fähigkeit zur erneuten Anpassung.

**KM-326 · LAW · Eine volle Zweierbelegung braucht einen Abgang für jeden Zugang**

> Bei zwei belegten Kontakten lässt die Kapazitätsregel eine Eingangsgruppe genau dann zu, wenn mindestens so viele Kontakte tatsächlich abgehen.

*Lean:* `Research.RecruitedSharedSlotCycle.full_slot_fits_iff` · *Geltung:* Ein Ziel, eine Laufzeit und eine Kapazität von zwei Kontakten. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-301, KM-302 · *Status:* bewiesen

*NERVA:* Spezialisiert die lokale Freigabebilanz auf den verwendeten Vier-Relais-Versuch.

**KM-327 · LAW · Überlappende Zyklen haben genau drei kapazitätsgültige Teilmengen**

> Zwei dreiteilige Zyklen mit gemeinsamem Abgang erlauben jeweils einen vollständigen Zyklus oder die leere Änderung. Ihre Vereinigung würde den gemeinsamen Eingangsplatz überbuchen.

*Lean:* `Research.RecruitedSharedSlotCycle.feasible_batches` · *Geltung:* Vier volle Plätze und die fünf vorgesehenen Umleitungen des Versuchs. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-308, KM-326 · *Status:* bewiesen

*NERVA:* Trennt die Kapazitätsfrage von der Auswahl einer gültigen Teilmenge.

**KM-328 · LAW · Die konservative Streichung lässt bei beiden Bestätigungen alles warten**

> Wenn beide Rückwege dieselbe Freigabe beanspruchen, streicht die Regel beide und anschließend die Umleitungen, die auf deren Freigaben angewiesen sind.

*Lean:* `Research.RecruitedSharedSlotCycle.overlapping_cycles_block_without_priority` · *Geltung:* Rundenweise Streichung im konkreten Modell der beiden überlappenden Zyklen. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-305, KM-327 · *Status:* bewiesen

*NERVA:* Erfasst den dokumentierten Fall ohne Priorität zwischen gültigen Teilzyklen.

**KM-329 · NEC · Ohne den gemeinsamen Abgang kann keiner der vorbereiteten Äste wechseln**

> Vor Bestätigung der gemeinsamen Leitung gibt es am vollen Ziel keinen freien Kontakt für einen Rückweg. Die vorbereiteten Äste finden dadurch keine vollständige Umbuchung.

*Lean:* `Research.RecruitedSharedSlotCycle.no_cycle_without_shared_release` · *Geltung:* Beide vorbereiteten Äste vor der Bestätigung der gemeinsamen Abfahrt. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-306, KM-326 · *Status:* bewiesen

*NERVA:* Erklärt den Topologieerhalt in der ersten Hälfte der nativen Beobachtungen.

**KM-330 · SUF · Ein widerrufener Rückweg macht den jeweils anderen Zyklus ausführbar**

> Nach Widerruf eines Rückwegs bleibt der andere Zyklus vollständig kapazitätsgültig. Der vorgelagerte Teil des widerrufenen Astes wird in derselben Entscheidung verworfen.

*Lean:* `Research.RecruitedSharedSlotCycle.one_revocation_unblocks_the_other` · *Geltung:* Vier volle Ziele mit gemeinsamem Abgang und einer zurückgenommenen Rückverbindung. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-327, KM-328 · *Status:* bewiesen

*NERVA:* Formuliert den erwarteten nativen Wechsel beider symmetrischer Widerrufsarme.

**KM-331 · LAW · Gleiche Evidenz hält zwei konkurrierende Rückwege offen**

> Bei geschlossenem Fenster und gleichem Bestätigungsstand erhält keiner der beiden Rückwege die einzelne Freigabe.

*Lean:* `Research.RecruitedRankedSlotCycle.equal_evidence_waits` · *Geltung:* Zwei qualifizierte Rückwege, ein gemeinsamer Platz. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-327 · *Status:* bewiesen

*NERVA:* Definiert den Gleichstandsarm des nativen Versuchs.

**KM-332 · LAW · Ein laufendes Folgefenster vertagt die Entscheidung**

> Ein noch offenes Folgefenster an einem schon qualifizierten Rückweg hält den gemeinsamen Zielplatz unabhängig von den bisherigen Bestätigungszahlen.

*Lean:* `Research.RecruitedRankedSlotCycle.open_window_waits` · *Geltung:* Zwei qualifizierte Rückwege mit mindestens einem laufenden Folgefenster. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-331 · *Status:* bewiesen

*NERVA:* Formuliert den Aufschub bei zeitlich versetzten Fensterabschlüssen.

**KM-333 · LAW · Strikt mehr lokale Bestätigungen entscheiden bei geschlossenen Fenstern**

> Die einzelne Freigabe wird genau dann für einen Rückweg eingeplant, wenn sein Bestätigungsstand strikt über dem des anderen liegt.

*Lean:* `Research.RecruitedRankedSlotCycle.strict_evidence_chooses` · *Geltung:* Zwei qualifizierte Rückwege mit geschlossenen Fenstern. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-331, KM-332 · *Status:* bewiesen

*NERVA:* Legt beide Auswahlrichtungen ohne Priorität durch Kontakt-ID fest.

**KM-334 · SUF · Die gewählte Seite kann den vollständigen Zyklus schließen**

> Bei bestehendem gemeinsamen Abgang bleibt nach der Kapazitätsprüfung der gewählte Dreierzyklus oder bei Aufschub die leere Änderung. Alle Ergebnisse erfüllen die Platzgrenzen.

*Lean:* `Research.RecruitedRankedSlotCycle.settled_batches` · *Geltung:* Vier volle Plätze und die vorbereiteten Äste des Versuchs. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-327, KM-328, KM-333 · *Status:* bewiesen

*NERVA:* Legt die exakten kapazitätsgültigen Zielzuordnungen für die Rust-Prüfung fest.

**KM-335 · NEC · Evidenz ersetzt keine tatsächliche Freigabe**

> Ohne gemeinsamen Abgang wird jeder eingeplante Rückweg bei der Kapazitätsprüfung gestrichen. Die Entscheidung bleibt leer.

*Lean:* `Research.RecruitedRankedSlotCycle.rank_cannot_replace_release` · *Geltung:* Vier volle Plätze ohne den gemeinsam benötigten Abgang. · *Annahmen:* — · *Ziele:* G5 kontinuierliches Lernen, G7 Rekombination · *Hängt ab von:* KM-329, KM-334 · *Status:* bewiesen

*NERVA:* Begrenzt die Wirkung selbst stark bestätigter Umleitungen.

**KM-336 · LAW · Die Schlägerbewegung respektiert die Feldgrenzen**

> Die begrenzte Schlägermitte liegt nach jeder horizontalen Aktion im zulässigen Intervall.

*Lean:* `Research.PaddleBall.paddle_step_bounds` · *Geltung:* Ganzzahlige Schlägermitte und geordnete Feldgrenzen. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Spezifiziert den Motorport der Welt unabhängig vom neuronalen Ausgang.

**KM-337 · LAW · Ein gespiegelter Übertritt bleibt im Spielfeld**

> Die Spiegelung eines Schritts, der höchstens eine Feldbreite über einen Rand reicht, landet im zulässigen Intervall.

*Lean:* `Research.PaddleBall.reflection_bounds` · *Geltung:* Ganzzahlige Position eines Balls nach einem Subschritt. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Spezifiziert die Gegenwirkung des sichtbaren Feldrands.

**KM-338 · LAW · Eine Rechtsaktion gewinnt Treffer genau im rechts hinzugekommenen Intervall**

> Ein Ball wird erst nach Bewegung nach rechts abgefangen, wenn er im neuen Abdeckungsintervall und rechts der alten Kante liegt.

*Lean:* `Research.PaddleBall.right_step_gains_iff` · *Geltung:* Ein Kontakt derselben Ballbahn und eine effektive horizontale Aktion. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-336 · *Status:* bewiesen

*NERVA:* Formuliert den kausalen Vergleich einer ausgeführten Rechtsaktion mit Stillhalten.

**KM-339 · LAW · Eine Linksaktion gewinnt Treffer genau im links hinzugekommenen Intervall**

> Ein Ball wird erst nach Bewegung nach links abgefangen, wenn er im neuen Abdeckungsintervall und links der alten Kante liegt.

*Lean:* `Research.PaddleBall.left_step_gains_iff` · *Geltung:* Ein Kontakt derselben Ballbahn und eine effektive horizontale Aktion. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-336 · *Status:* bewiesen

*NERVA:* Formuliert den gespiegelten kausalen Vergleich einer ausgeführten Linksaktion.

**KM-340 · SUF · Die langsamste Angabe erreicht die Schlägerebene innerhalb des Zeitbudgets**

> Von der höchsten zulässigen Startposition mit der kleinsten abwärts gerichteten Geschwindigkeit sind höchstens 128 Subschritte bis zur Schlägerebene nötig.

*Lean:* `Research.PaddleBall.first_contact_in_serve` · *Geltung:* Konstante Vertikalbewegung während der ersten Abwärtsbahn der Versuchswelt. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-337 · *Status:* bewiesen

*NERVA:* Begründet den Vergleich einer ersten Gelegenheit pro Angabe trotz abweichender Schlägeraktionen.

**KM-341 · LAW · Drei einzelne Schaltkontraste ergeben den vollständigen Unterschied**

> Die Differenz zwischen vollständig aktiven und eingefrorenen Regeln zerfällt exakt in drei bedingte Einzeleffekte entlang einer Einschaltreihenfolge.

*Lean:* `Research.PaddlePlasticity.joint_change_decomposes` · *Geltung:* Ganzzahlige Messwerte für drei unabhängig schaltbare Regeln. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Stellt den Vergleich aller aktiven Regeln mit einer kontrollierten Folge gepaarter Änderungen in Beziehung.

**KM-342 · SUF · Einheitliche Dämpfung in vier Hintergründen erzwingt einen negativen Mittelwert**

> Wenn der Effekt in jedem der vier Hintergründe strikt negativ ist, ist auch ihr gleich gewichteter Mittelwert negativ.

*Lean:* `Research.PaddlePlasticity.consistent_suppression` · *Geltung:* Ein Mechanismus mit zwei weiteren unabhängig schaltbaren Regeln. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-341 · *Status:* bewiesen

*NERVA:* Erfasst die stärkere Aussage, dass ein Motoraktivitätseffekt bei denselben Seeds über mehrere Hintergründe erhalten bleibt.

**KM-343 · IMP · Ein negativer Mittelwert lässt positive bedingte Effekte zu**

> Selbst bei nichtnegativen Pulszahlen kann ein Mechanismus im Mittel dämpfen und unter einer der vier Bedingungen mehr Pulse auslösen.

*Lean:* `Research.PaddlePlasticity.negative_average_allows_increase` · *Geltung:* Ein ganzzahliges Gegenbeispiel mit vier Hintergrundbedingungen. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-342 · *Status:* bewiesen

*NERVA:* Begrenzt die Schlussfolgerung aus zusammengefassten Ablationseffekten.

**KM-344 · LAW · Der erste Kontakt fällt ins sechste Bildintervall**

> Die Abwärtsbahnen mit den verwendeten Subpixelstarts erreichen die Schlägerebene nach dem vierzigsten und spätestens beim achtundvierzigsten Subschritt.

*Lean:* `Research.PaddleForecast.contact_in_sixth_frame` · *Geltung:* Zwischen 32 und 56 Subpixeln Startversatz ab der gemeinsamen Ansicht und konstante vertikale Schrittweite acht. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-340 · *Status:* bewiesen

*NERVA:* Sichert den verbleibenden Bewegungshorizont in der gepaarten Ballaufgabe.

**KM-345 · LAW · Die beiden ersten Kontaktintervalle liegen auf getrennten Seiten**

> Unter den geprüften Startbedingungen liegt der linke Kontakt bei höchstens vier Pixeln und der rechte bei mindestens zehn Pixeln.

*Lean:* `Research.PaddleForecast.separated_contacts` · *Geltung:* Mittlere Bildspuren sechs und acht mit gespiegelten seitlichen Feldgrenzen. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-337, KM-344 · *Status:* bewiesen

*NERVA:* Verknüpft die Richtung im Bildverlauf mit unterschiedlichen Aufgaben für den Schläger.

**KM-346 · IMP · Das gemeinsame Bild legt keine Schlägerstellung für beide Kontakte fest**

> Die Flugrichtungen teilen die aktuelle beobachtbare Mitte und dieselbe Schlägerposition. Keine einzelne Schlägerstellung deckt beide möglichen ersten Kontaktpunkte ab.

*Lean:* `Research.PaddleForecast.current_view_ambiguous` · *Geltung:* Die zwei Richtungen pro getesteter Bildspur bei unveränderter Abdeckungsbreite. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-345 · *Status:* bewiesen

*NERVA:* Motiviert die kausale Abfrage mit gleicher aktueller Ansicht und anderer zeitlicher Vorgeschichte.

**KM-347 · LAW · Fünf A/D-Schritte erreichen die beiden Abfangstellungen**

> Von der Schlägermitte sieben führen fünf gleichgerichtete Schritte bei geklemmten Feldgrenzen zu zwei beziehungsweise zwölf.

*Lean:* `Research.PaddleForecast.five_moves_reach_centers` · *Geltung:* Der feste A/D-Prüfcontroller mit Schlägergrenzen zwei und dreizehn. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-336 · *Status:* bewiesen

*NERVA:* Stellt die konkrete Aktion des Prüfcontrollers formal dar.

**KM-348 · SUF · Die rechtzeitig erreichten Stellungen fangen die zugehörigen Bälle**

> Die Zielmitte zwei deckt den linken und die Zielmitte zwölf den rechten Kontakt im geprüften Bereich ab.

*Lean:* `Research.PaddleForecast.five_moves_cover` · *Geltung:* Erster Kontakt für die beiden mittleren Bildspuren und den geprüften Subpixelbereich. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-345, KM-347 · *Status:* bewiesen

*NERVA:* Trennt die Machbarkeit des Eingriffs von der gelernten Bestimmung seiner Richtung.

**KM-349 · LAW · Der geprüfte Bildversatz erhält zeitlichen Vorlauf und Bestätigung**

> Ein Versatz der älteren Ansicht um höchstens 55 Mikrosekunden lässt die verzögerte Ankunft vor dem nächsten Bild und innerhalb des verwendeten Bestätigungsfensters.

*Lean:* `Research.PaddleForecast.jitter_keeps_arrival_early` · *Geltung:* Die festen Leitungszeiten und der begrenzte zeitliche Versatz des Versuchs. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Spezifiziert das Zeitfenster für den nativen Frühspike bei zeitlich variierter Probe.

**KM-350 · SUF · Die beobachtete Wirkung bestimmt den passenden Motorport**

> Im bijektiven Zweikanalfall reicht die beobachtete Wirkung eines Ports, um für jede gewünschte Richtung einen wirksamen Port zu bestimmen.

*Lean:* `Research.PaddleMotor.observed_effect_is_sufficient` · *Geltung:* Zwei Ports, zwei Richtungen und eine feste normale oder vertauschte Belegung. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begründet die inverse Zuordnung aus natürlichen Aktionsfolgen.

**KM-351 · LAW · Das Gegenlayout kehrt die Wirkung eines gelernten Ports um**

> Eine für die bisherige Belegung richtige Aktion bewegt den Schläger nach Vertauschung in die Gegenrichtung.

*Lean:* `Research.PaddleMotor.crossed_layout_moves_opposite` · *Geltung:* Ein unveränderter Motorpuls und eine vertauschte symmetrische Schlägersteuerung. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-350 · *Status:* bewiesen

*NERVA:* Spezifiziert den gepaarten Eingriff bei derselben nativen Motorspur.

**KM-352 · LAW · Zeitgerechte Wirkung bestätigt die lokale Aktionskopie**

> Die normale Ankunft liegt im Bestätigungsfenster. Eine um 1.200 Mikrosekunden versetzte Bildfolge erreicht es zu spät.

*Lean:* `Research.PaddleMotor.timed_effect_confirms` · *Geltung:* Die festen Leitungszeiten und der Kontrollversatz der beiden Praxisbilder. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-349 · *Status:* bewiesen

*NERVA:* Trennt die sichtbare Bewegung von ihrer zeitgerechten Verbindung mit dem ausgeführten Port.

**KM-353 · LAW · Unbestätigte Ankünfte summieren sich zur gekappten Depression**

> Wiederholt gekappte Verringerung ohne Bestätigung entspricht in der diskreten Abstraktion der einmaligen Abziehung des Gesamtbetrags.

*Lean:* `Research.PaddleMotor.residual_after_misses` · *Geltung:* Ganzzahliges nichtnegatives Gewicht und konstanter Depressionsschritt. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Beschreibt die Abnahme früher brauchbarer Afferenzen nach Ausbleiben ihrer Bestätigung.

**KM-354 · SUF · Sechzehn unbestätigte Ankünfte können einen alten Pfad abbauen**

> Bei Skalierung auf Gewicht 200 und Depressionsschritt 18 fällt der alte Kandidat nach 16 unbestätigten Ankünften auf null.

*Lean:* `Research.PaddleMotor.old_binding_expires_after_sixteen` · *Geltung:* Diskrete Abstraktion der Gewichte des Umstellungsversuchs. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-353 · *Status:* bewiesen

*NERVA:* Gibt eine hinreichende Schranke für das Verschwinden der alten Zuordnung im Modell.

**KM-355 · LAW · Jeder Motorpuls bleibt bei geprüftem Versatz im zugehörigen Bildfenster**

> Die mechanische Zuordnung der fünf zeitlich getrennten Motorpulse bleibt bei bis zu 55 Mikrosekunden Prüfversatz eindeutig.

*Lean:* `Research.PaddleMotor.burst_pulse_in_its_frame` · *Geltung:* Zeitlicher Teil der Schlägeraktion mit 50 Millisekunden pro Bild. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G5 kontinuierliches Lernen · *Hängt ab von:* KM-349 · *Status:* bewiesen

*NERVA:* Verknüpft nativen Motorzeitpunkt mit der physischen Aktion im korrekten Bildfenster.

**KM-356 · SUF · Die Bildtoleranz deckt die aktuelle Subpixelposition ab**

> Wenn der Bildvergleich Halten ergibt, liegt jede Subpixelposition der aktuellen Ballspalte innerhalb der Fangbreite.

*Lean:* `Research.PaddleTracking.hold_covers_current_pixel` · *Geltung:* Diskrete Rasterspalten mit 64 Subpixeleinheiten und einer Fanghalbbreite von zwei Pixeln. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Gibt eine geometrische Bedingung für Halten bei einem senkrechten Aufschlag.

**KM-357 · LAW · Ein ausgeführter Bildbefehl verringert den aktuellen Spaltenabstand**

> Bei sichtbarem Ball und gültiger Schlägerposition verkürzt jeder ausgeführte Befehl außerhalb der Bildtoleranz den aktuellen Spaltenabstand um eins.

*Lean:* `Research.PaddleTracking.motion_reduces_current_error` · *Geltung:* Ein Bewegungsschritt mit Randbegrenzung und mit festgehaltener Ballspalte. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Charakterisiert die unmittelbare geometrische Wirkung vor der nächsten Ballbewegung.

**KM-358 · LAW · Ein Seitenwechsel im Sensorbild kehrt den Bewegungsbefehl um**

> Liegt die sichtbare Ballspalte zuerst links und später rechts jenseits der Toleranz, folgen entgegengesetzte Bewegungsbefehle.

*Lean:* `Research.PaddleTracking.new_view_reverses_drive` · *Geltung:* Zwei Sensorbilder mit beliebigen Schlägerpositionen. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verbindet aktualisierte Sicht mit dem Richtungswechsel nach einer abweichenden Ballbewegung.

**KM-359 · LAW · Beim Halten ist die Vorhersage höchstens ein Pixel entfernt**

> Wenn der Bildvergleich Halten ergibt, beträgt der Abstand des Schlägerzentrums zum Ziel höchstens eine Spalte.

*Lean:* `Research.PaddleIntercept.hold_distance` · *Geltung:* Ganzzahliger Bildvergleich mit einer Toleranz von einem Pixel. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verbindet motorische Ruhe mit der erreichten Zieltoleranz.

**KM-360 · SUF · Ausreichend viele Schritte erreichen das vorhergesagte Ziel**

> Bei einer konstanten Zielspalte reicht eine Schrittzahl ab dem anfänglichen Abstand minus eins, um den Schläger innerhalb der Toleranz auszurichten.

*Lean:* `Research.PaddleIntercept.forecast_reachable_in` · *Geltung:* Ganzzahlige Schlägerbewegung pro Bild bei gültigem Schlägerzentrum und konstantem gültigem Ziel. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-357, KM-359 · *Status:* bewiesen

*NERVA:* Gibt den nötigen Vorlauf für die geführte Schlägerbewegung an.

**KM-361 · SUF · Ein genauer und rechtzeitiger Zielspike genügt für den Ballkontakt**

> Bei ausreichendem Vorlauf und einem Fehler von höchstens 64 Subpixeleinheiten liegt der tatsächliche Kontakt innerhalb der Fangbreite.

*Lean:* `Research.PaddleIntercept.catch_with_accurate_forecast` · *Geltung:* Konstante gültige Vorhersage mit begrenztem Fehler und genügend Bewegungsschritten bis zur Kontaktebene. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-360 · *Status:* bewiesen

*NERVA:* Verbindet die Genauigkeit und den Vorlauf einer visuell gelernten Region mit dem physischen Kontakt.

**KM-362 · LAW · Die frühere Motorleitung und die reaktive Sperre liegen im selben Bildfenster**

> Frische Vorhersage und Kurzzeitspur hemmen die reaktive Leitung beim Eintreffen ihres Eingangs. Eine frische Vorhersage hemmt zusätzlich die Kurzzeitspur rechtzeitig.

*Lean:* `Research.PaddleIntercept.predictive_pulse_precedes_reactive` · *Geltung:* Ganzzahlige Zeitkonstanten im Pfad vom visuellen Bereich zum Motor. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeigt die relative Laufzeit der beiden Wege in der Probe mit Vorhersage.

**KM-363 · LAW · Identifizierbarkeit aus einer Beobachtung**

> Ein fehlerfreier Leser existiert genau dann, wenn gleiche Beobachtungen immer dasselbe Ziel erfordern.

*Lean:* `Research.Grounding.identifiable_iff` · *Geltung:* Beliebige deterministische Beobachtung mit mindestens einer möglichen Antwort. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Zeichen können über Schriftarten hinweg unterscheidbar bleiben. Die Existenz eines Lesers lässt den Lernweg offen.

**KM-364 · LAW · Obergrenze der Treffer bei Reizkollisionen**

> Die Trefferzahl ist höchstens die Summe der häufigsten Zielhäufigkeiten je identischer Eingabe.

*Lean:* `Research.Grounding.hits_le_ceiling` · *Geltung:* Endlich viele indizierte Proben und eine feste Antwort je vollständiger Beobachtung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Macht Informationsverluste der Bildverarbeitung auch bei ungleich häufigen Zielen messbar.

**KM-365 · SUF · Schärfe der Trefferschranke**

> Auf einer nichtleeren Stichprobe erreicht ein freier Leser die Summe der Gruppenmaxima exakt.

*Lean:* `Research.Grounding.ceiling_attained` · *Geltung:* Rückblickende Auswahl mit vollständigen Zielwerten. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* KM-364 · *Status:* bewiesen

*NERVA:* Sichert die Rechengrenze ab. Der Leser bleibt von Training und Steuerung getrennt.

**KM-366 · IMP · Verlust durch deterministische Verdichtung**

> Eine weitere deterministische Abbildung der Beobachtungen kann die maximal erreichbare Trefferzahl nicht erhöhen.

*Lean:* `Research.Grounding.projection_bound` · *Geltung:* Feste nichtleere Stichprobe ohne zusätzliche Information. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G4 Vorhersage · *Hängt ab von:* KM-364, KM-365 · *Status:* bewiesen

*NERVA:* Erlaubt den Vergleich von Rohpixeln, Sensorwerten und neuronalen Antworten bei gleichen Startbedingungen.

**KM-367 · NEC · Evidenz vor einer abweichenden Tastenfolge**

> Verschiedene korrekt ausgegebene Folgen erfordern einen Unterschied in der Wahrnehmung an einem tatsächlich gemeinsam erreichten Präfix.

*Lean:* `Research.Grounding.sequence_needs_evidence` · *Geltung:* Gleicher Anfangszustand einschließlich Zufallszustand, Rückmeldung nach jedem Einzelereignis, fester Zeithorizont. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verlangt einen Vergleich der bereits verfügbaren Bilder vor jeder abweichenden Taste.

**KM-368 · LAW · Trennende Interventionen**

> Eine feste Probenfolge genügt zur Bestimmung einer Eigenschaft genau dann, wenn jede Paarung widersprechender Welten mindestens eine andere Antwort liefert.

*Lean:* `Research.Grounding.intervention_criterion` · *Geltung:* Vorgegebene Klasse möglicher Welten und nichtleere Zielmenge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation, G4 Vorhersage · *Hängt ab von:* KM-363 · *Status:* bewiesen

*NERVA:* Begründet den gekreuzten Vergleich von Tasteneffekt und Ausgangskontext.

**KM-369 · IMP · Fehlende Garantie für unbeobachtete Wirkungen**

> Jeder Vorhersager scheitert in mindestens einer möglichen Welt an einer vorher ungetesteten Abfrage.

*Lean:* `Research.Grounding.no_unrestricted_transfer` · *Geltung:* Alle Wirkungsgesetze sind zulässig, mindestens zwei Ergebnisse sind möglich. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verlangt unabhängige Tests der angenommenen Regel in neuen Verzeichnissen, Schriftarten und Tastenzuordnungen.

**KM-380 · LAW · Identische Eingaben im geschlossenen Kreis**

> Wenn die tatsächlich aufgenommenen Sensorfolgen bis zur Entscheidung gleich sind, stimmen vollständiger Zustand und bisherige Tastenfolge überein.

*Lean:* `Research.PairedMotor.indistinguishable` · *Geltung:* Paarweise gleicher Start, einschließlich Zufallszustand, und dieselbe Übergangsfunktion. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis, G3 Assoziation · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Vergleicht die tatsächlich verfügbaren Sensorwerte vor einer Aktion einschließlich aller früheren Reaktionen.

**KM-381 · IMP · Grenze der Wiederholung ohne unterscheidbare Erfahrung**

> Verdeckt der Sensor alle Unterschiede an den in einem Arm erreichten Aktionspräfixen, bleiben die beiden Endzustände und Aktionsfolgen gleich.

*Lean:* `Research.PairedMotor.repetition` · *Geltung:* Beliebig viele endliche Runden mit gleichem Start und anhaltender Kollision in jedem Fenster. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Begründet die Suche nach unterscheidbaren Wirkungen vor einer längeren identischen Darbietung.

**KM-382 · LAW · Zusammensetzung selbst erzeugter Einzeltasten**

> Die ausgegebene Folge stimmt genau dann mit dem Prüfwort überein, wenn jede nächste Taste nach den eigenen vorigen Entscheidungen stimmt.

*Lean:* `Research.PairedMotor.sequence_iff` · *Geltung:* Ein physisches Ereignis je Fenster, Ruheschritte als eigene Ereignisse. · *Annahmen:* — · *Ziele:* G3 Assoziation, G7 Rekombination · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Verlangt eine fortgesetzte Eigenhandlung für den Nachweis der Ausführung einer Folge.

**KM-383 · NEC · Kontext vor einer abweichenden Fortsetzung**

> Bei gleicher aktueller Ansicht und richtig gewählten verschiedenen Fortsetzungen nach gleichem Präfix müssen sich der innere Zustand und mindestens eine frühere Eingabe unterscheiden.

*Lean:* `Research.PairedMotor.branch_requires_context` · *Geltung:* Zwei erfolgreiche Folgen ab identischem Start, beliebig lange und auch unterschiedlich lange Restfolgen. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis, G3 Assoziation, G7 Rekombination · *Hängt ab von:* KM-380, KM-382 · *Status:* bewiesen

*NERVA:* Trennt frühe Kontextbindung von einer bloßen Reaktion auf die letzte Ansicht.

**KM-384 · LAW · Erster unterscheidbarer Zeitpunkt aus zwei Aufzeichnungen**

> Ein Sensorunterschied vor der Grenze existiert genau dann, wenn ein erster Unterschied bei noch gleichem innerem Zustand und gleicher Aktionshistorie auftritt.

*Lean:* `Research.PairedMotor.contrast_iff` · *Geltung:* Synchron indizierte Modellfenster, entscheidbare Gleichheit der Eingaben und vollständige Kopplung am Start. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G2 Gedächtnis · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Erlaubt ein passives Zählen anhand der beiden tatsächlichen Verläufe.

**KM-385 · IMP · Treffergrenze bei widersprechenden Paarzielen**

> Bei N Paaren mit unvereinbaren Erfolgskriterien und D Paaren mit sensorischem Unterschied bis zur Wahl gelingen höchstens N + D der 2N Einzelprüfungen.

*Lean:* `Research.PairedMotor.paired_budget` · *Geltung:* Gekoppelte Startzustände und Horizonte je Paar, beliebig adaptive Steuerung und externe Bewertung von Zustand und Aktionsfolge. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation, G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* KM-384 · *Status:* bewiesen

*NERVA:* Eine Überschreitung verlangt eine Prüfung auf zusätzliche Eingaben, abweichende Startzustände oder Fehler der Auswertung.

**KM-386 · IMP · Unbeobachteter Porttausch**

> Eine Vertauschung zweier zuvor unbetätigter Ports lässt den Zustand und die nächste Aktion unverändert.

*Lean:* `Research.PairedMotor.hidden_swap` · *Geltung:* Die Ansicht hängt über die permutierte Wirkungsgeschichte von den Eingaben ab. Es gibt keine weiteren Hinweise auf die Belegung. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G3 Assoziation, G4 Vorhersage · *Hängt ab von:* — · *Status:* bewiesen

*NERVA:* Die Wirkung eines erstmals gedrückten Ports kann frühestens im Folgefenster zur Korrektur beitragen.

**KM-387 · NEC · Abdeckung bei vollständiger Identifikation**

> Um jede unbekannte Permutation von K Ports vollständig zu bestimmen, müssen vor der letzten Beobachtung mindestens K−1 verschiedene Ports erprobt sein.

*Lean:* `Research.PairedMotor.coverage` · *Geltung:* Endlich viele Ports mit bijektiver Zuordnung, gleicher Anfangszustand und ausschließlich sichtbare Rückmeldung über die Wirkungsgeschichte. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation, G6 Generalisierung · *Hängt ab von:* KM-386 · *Status:* bewiesen

*NERVA:* Trennt die Vielfalt der eigenen Erfahrungen von der Zahl wiederholter Tastenimpulse.

**KM-388 · SUF · Exakte Abdeckungsschwelle bei eindeutigen Einzelwirkungen**

> Bei injektiv sichtbaren Wirkungen erlaubt eine feste Folge die Bestimmung jeder Portpermutation genau dann, wenn höchstens ein Port fehlt.

*Lean:* `Research.PairedMotor.ideal_layout_iff` · *Geltung:* Feste Einzelproben mit sichtbarer Antwort je Port und freier externer Dekodierung. · *Annahmen:* — · *Ziele:* G1 Repräsentation, G3 Assoziation, G6 Generalisierung · *Hängt ab von:* KM-363 · *Status:* bewiesen

*NERVA:* Liefert eine ideale Positivkontrolle für die Informationsgrenze. Der neuronale Lernweg bleibt offen.

### 5.5 Forschungserkenntnisse

*Was ist möglich, was ist unmöglich, was ist notwendig?*

**Lean-Module:** — (diese Ebene ist dokumentarisch; die zugehörigen Aussagen stehen in den Ebenen 1–4)

**Quellen:** `research/findings/`

**KM-100 · LAW · Der Rahmen selbst erzwingt die Rahmenbedingungen**

> Die Einhaltung der lokalen Lernbedingungen ist im Forschungsbereich nicht zu *prüfen*, sondern strukturell nicht darstellbar: `advance` hat keinen Platz für eine externe Bewertung.

*Lean:* `Research.System` · *Geltung:* Der Rahmen; unabhängig von jeder konkreten Regel. · *Annahmen:* — · *Ziele:* — · *Hängt ab von:* KM-001, KM-002 · *Erkenntnis:* `F-1` · *Status:* bewiesen

*NERVA:* R1-R4, R6, R8 sind keine Checkliste, sondern eine Eigenschaft der Form.

**KM-101 · NEC · Erhaltung ist bedingt, nicht universell**

> Die Erhaltung einer zuerst gelernten Assoziation beim Erwerb einer zweiten ist keine Eigenschaft des Prinzips 'lokal lernen', sondern an `rho·peak ≥ theta` geknüpft.

*Lean:* `Research.Tam.run_ab_wA_lt` · *Geltung:* Nur das TAM. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-066, KM-067 · *Erkenntnis:* `F-2` · *Status:* bewiesen

*NERVA:* Die Bedingung muss in der Rust-Konfiguration *sichergestellt* sein (A2).

**KM-102 · LAW · Der Meilenstein ist kein Artefakt der Klemm-Modellierung**

> Der Meilenstein gilt auch mit der weichen Landung, also der Regel, die die produktive Bibliothek tatsächlich verwendet.

*Lean:* `Research.Tam.soft_milestone` · *Geltung:* Nur das TAM mit weicher Landung. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle · *Ziele:* G0 Stabilität, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-070 · *Erkenntnis:* `F-3` · *Status:* bewiesen

*NERVA:* Die zentrale Voraussetzung für die Übertragbarkeit auf NERVA.

**KM-103 · LAW · Spielraum an der Grenze**

> Unter der weichen Landung wird die obere Gewichtsschranke nie erreicht: es bleibt Raum für strukturelle Plastizität.

*Lean:* `Research.Tam.softUpdate_lt_max` · *Geltung:* Die weiche Landung. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-072 · *Erkenntnis:* `F-4` · *Status:* bewiesen

*NERVA:* Der mathematische Spielraum, in dem R7 (strukturelle Anpassung) wirken könnte.

**KM-104 · IMP · 'Zwei große Kanäle' ist keine Assoziation**

> Die naive Formulierung von Selektivität ist durch ein System erfüllbar, das nur *eine* Erfahrung trägt; die verschärfte Form schließt das aus.

*Lean:* `Research.uniform_update_no_selectivity` · *Geltung:* Jedes `Research.System` mit gleichförmiger Kanalaktualisierung. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-052 · *Erkenntnis:* `F-5` · *Status:* bewiesen

*NERVA:* Verhindert, dass die Erfolgsmeldung einer Größenmessung mit einer Fähigkeit verwechselt wird.

**KM-105 · LAW · Die Rückführungsbrücke**

> G0 ist global formuliert, impliziert aber eine lokale Aussage: die Schranke kann an jedem einzelnen Schritt geprüft werden.

*Lean:* `Research.G0_local_update_bound` · *Geltung:* Jedes `Research.System` mit `G0 s B`. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-006, KM-042 · *Erkenntnis:* `F-6` · *Status:* bewiesen

*NERVA:* Erlaubt, eine lokale Rust-Regel gegen eine globale Zusage zu prüfen.

**KM-106 · NEC · G4 legt eine Randbedingung an die Umwelt fest**

> Vorhersage setzt beschäftigte Reizmessungen voraus: `|reading| ≤ B + err`.

*Lean:* `Research.G4_reading_bound` · *Geltung:* Jedes `Research.System` mit `G0 s B` und `G4 s err gap`. · *Annahmen:* A4 endliche Meßbarkeit · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-034 · *Erkenntnis:* `F-7` · *Status:* bewiesen

*NERVA:* Vor der Implementierung von G4 ist zu klären, wie die Umwelt begrenzt ist.

**KM-107 · LAW · Was Lokalität an Konsequenzen hat**

> Aus `Locality` folgt: keine *direkte* Kanalkreuzrede und vollständige Bestimmung der Aktualisierung durch die drei lokalen Größen.

*Lean:* `Research.Locality_no_cross_talk` · *Geltung:* Jedes `Research.System` mit `Locality`. · *Annahmen:* A6 Lokalität · *Ziele:* — · *Hängt ab von:* KM-044, KM-045 · *Erkenntnis:* `F-8` · *Status:* bewiesen

*NERVA:* Macht 'der Mechanismus ist lokal' zu einer im Experiment prüfbaren Eigenschaft.

**KM-108 · LAW · Der zweite Erwerb profitiert von der Kopplung, der erste leidet darunter**

> In der BCM-artigen Regel des TAM hängt der Lerndruck eines Kanals vom Gewicht des *anderen* Kanals ab: der zweite Erwerb fällt leichter, der erste wird geschwächt.

*Lean:* `Research.Tam.run_ab_wB_ge` · *Geltung:* Nur das TAM. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle · *Ziele:* G2 Gedächtnis, G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-074, KM-079 · *Erkenntnis:* `F-9` · *Status:* bewiesen

*NERVA:* Erklärt die Asymmetrie des Meilensteins und verweist auf die Kopplung (KM-082).

**KM-109 · IMP · Erhaltung über einen Schritt ist keine dauerhafte Speicherung**

> Im TAM gibt es unter `theta > 0` keine dauerhafte Erhaltung: der Inhalt des ersten Kanals fällt nach endlich vielen Schritten exakt auf null.

*Lean:* `Research.Tam.tam_no_durable_retention_A` · *Geltung:* Nur das TAM; unter `Params.Valid` und `theta > 0`. · *Annahmen:* A1 zulässige Parameter, A9 positive Depressionsschwelle · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-076, KM-077, KM-078 · *Erkenntnis:* `F-10` · *Status:* bewiesen

*NERVA:* Trennt die Modellzusage von der Zeit — und benennt die offene Frage nach dauerhafter Speicherung (M-8).

**KM-110 · LAW · Lokalität impliziert keine Unabhängigkeit der Lernkanäle**

> Es gibt ein System, das `Locality` erfüllt und dennoch gekoppelte Lernkanäle hat: die Kopplung verläuft über die postsynaptische Aktivität und ist damit nicht *direkte* Kreuzrede.

*Lean:* `Research.Tam.locality_not_sufficient` · *Geltung:* Nur das TAM; allgemein: für `Locality` im Allgemeinen. · *Annahmen:* A6 Lokalität · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-065, KM-081, KM-082 · *Erkenntnis:* `F-11` · *Status:* bewiesen

*NERVA:* Erfordert die zusätzliche Forderung `ChannelIndependence` und den Mechanismus M-9.

### 5.6 Neue Mechanismen

*Was müssen wir entwickeln, damit das System seine Ziele erreicht?*

**Lean-Module:** — (diese Ebene ist dokumentarisch; die zugehörigen Aussagen stehen in den Ebenen 1–4)

**Quellen:** `research/mechanisms/`

**KM-120 · MEC · Kanalabhängige Lernregel**

> Eine Lernregel, die sich je Kanal unterscheidet, erlaubt selektive Assoziation; eine gleichförmige Regel nicht.

*Lean:* `Research.Tam.tamRule` · *Geltung:* Umgesetzt im TAM. · *Annahmen:* A6 Lokalität · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-052 · *Mechanismus:* `M-1` · *Status:* bewiesen

*NERVA:* Bereits im Modell umgesetzt; in NERVA durch Neuronentypen realisiert.

**KM-121 · MEC · Spurenerhaltung über Lernereignisse hinweg**

> Die präsynaptische Spur muss die Depressionsschwelle erreichen, damit der zuerst gelernte Kanal nicht deprimiert wird.

*Lean:* `Research.Tam.run_ab_wA_ge` · *Geltung:* Umgesetzt im TAM. · *Annahmen:* A1 zulässige Parameter, A2 Spur überlebt Depressionsschwelle · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-066, KM-067 · *Mechanismus:* `M-2` · *Status:* bewiesen

*NERVA:* In Rust zu *sichern* — die Bedingung ist keine Konsequenz des Prinzips.

**KM-122 · MEC · Weiche Landung statt Klemmung**

> Eine stetige, monotone Landung erhält die Schranken ohne Quantisierung und trägt denselben Meilenstein.

*Lean:* `NERVA.softUpdate` · *Geltung:* Umgesetzt in der Produktivbibliothek. · *Annahmen:* — · *Ziele:* G0 Stabilität, G2 Gedächtnis · *Hängt ab von:* KM-070, KM-084 · *Mechanismus:* `M-3` · *Status:* bewiesen

*NERVA:* Bereits in NERVA umgesetzt und im Modell nachgewiesen.

**KM-123 · MEC · Vorwärtsmodell-Kanal**

> Ein Kanal, der den letzten beobachteten Reiz auf den nächsten abbildet, könnte G4 tragen.

*Geltung:* Noch nicht konstruiert. · *Annahmen:* — · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-034 · *Mechanismus:* `M-4` · *Status:* offen

*NERVA:* Der Kandidat für Vorhersage (ROADMAP M2.1).

**KM-124 · MEC · Merkmalsraum-Repräsentation**

> Repräsentation über einen Merkmalsvektor statt über einen skalaren Kanal könnte G6 erfüllen.

*Geltung:* Noch nicht konstruiert; die skalare Darstellung des TAM ist strukturell dagegen. · *Annahmen:* — · *Ziele:* G6 Generalisierung · *Hängt ab von:* KM-040 · *Mechanismus:* `M-5` · *Status:* offen

*NERVA:* Der Kandidat für Generalisierung (ROADMAP M2.2).

**KM-125 · MEC · Linearer Abruf**

> Ein linearer Abruf könnte G7 erfüllen.

*Geltung:* Noch nicht konstruiert. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-041 · *Mechanismus:* `M-6` · *Status:* offen

*NERVA:* Der Kandidat für Rekombination (ROADMAP M2.3).

**KM-126 · MEC · Strukturelle Kanalentstehung und -entfernung**

> Kanäle könnten bei wiederholter Aktivierung entstehen und bei anhaltender Inaktivität verschwinden.

*Geltung:* Der Rahmen erlaubt es strukturell; kein untersuchtes Modell macht davon Gebrauch. · *Annahmen:* — · *Ziele:* G0 Stabilität · *Hängt ab von:* KM-072, KM-103 · *Mechanismus:* `M-7` · *Status:* offen

*NERVA:* Der Kandidat für R7 (strukturelle Anpassungsfähigkeit) (ROADMAP M3.2).

**KM-127 · MEC · Dauerhafte Erhaltung**

> Die Depressionsdruck-Akkumulation muss umgangen oder kompensiert werden: durch nichtlinearen Depressionsdruck, reziproke Stabilisierung, getrennte Erwerbs- und Erhaltungsschwellen oder strukturelle Sicherung.

*Geltung:* Noch nicht konstruiert. · *Annahmen:* A1 zulässige Parameter, A9 positive Depressionsschwelle · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-078, KM-109 · *Mechanismus:* `M-8` · *Status:* offen

*NERVA:* Die offene Frage hinter G2 in der Zeitdimension (ROADMAP M1.5).

**KM-128 · MEC · Kanalgetrennte postsynaptische Ziele**

> Kanalunabhängigkeit setzt voraus, dass die Kopplung über die postsynaptische Aktivität unterbrochen wird — etwa durch eigene postsynaptische Ziele je Kanal.

*Geltung:* Noch nicht konstruiert. · *Annahmen:* A6 Lokalität · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-082, KM-110 · *Mechanismus:* `M-9` · *Status:* offen

*NERVA:* Der Kandidat hinter der offenen Frage nach Kanalunabhängigkeit (ROADMAP M1.4).

**KM-130 · HYP · Hypothese: Konsolidierung ermöglicht dauerhafte Speicherung**

> Eine zeitlich verteilte, nichtlinear abklingende Konsolidierung könnte die Depressionsdruck-Akkumulation umgehen.

*Geltung:* Unbewiesen; ergibt sich aus der Struktur von KM-077. · *Annahmen:* — · *Ziele:* G2 Gedächtnis, G5 kontinuierliches Lernen · *Hängt ab von:* KM-078, KM-127 · *Status:* offen

*NERVA:* Der naheliegendste Weg zu G2 in der Zeitdimension.

**KM-131 · HYP · Hypothese: die Kanalzuordnung kann emergieren**

> Die Zuordnung von Reiz zu Gedächtniskanal könnte aus lokalen Regeln entstehen, statt vorgegeben zu sein — sofern Kanalunabhängigkeit gesichert ist.

*Geltung:* Unbewiesen; die zentrale offene Frage des Forschungsbereichs. · *Annahmen:* — · *Ziele:* G3 Assoziation, G5 kontinuierliches Lernen · *Hängt ab von:* KM-022, KM-128 · *Status:* offen

*NERVA:* Der Unterschied zwischen einem Lehrbuchmodell und NERVA (Leiterstufe 04).

**KM-132 · HYP · Hypothese: Vorhersage ohne überlernte Sequenz**

> G4 ist möglicherweise nur erreichbar, wenn die Umgebung als Sequenz vorhersehbar ist; die Bedingungen dafür sind noch nicht bestimmt.

*Geltung:* Unbewiesen; Ergebnis von KM-034 und KM-123. · *Annahmen:* A4 endliche Meßbarkeit · *Ziele:* G4 Vorhersage · *Hängt ab von:* KM-034, KM-123 · *Status:* offen

*NERVA:* Die wichtigere Frage als die Existenz einer Vorhersage (ROADMAP M2.1).

**KM-133 · HYP · Hypothese: Generalisierung braucht eine absolute Mindestdistanz**

> G6 ist von Nichtwissen nur unterscheidbar, wenn der geforderte Abstand nicht beliebig klein sein darf.

*Geltung:* Unbewiesen; folgt aus der Analyse von `LR-0007`. · *Annahmen:* — · *Ziele:* G6 Generalisierung · *Hängt ab von:* KM-040, KM-124 · *Status:* offen

*NERVA:* Die entscheidende offene Frage für G6 (ROADMAP M2.2).

**KM-251 · MEC · Lokal bestätigte Bildung verzögerter Afferenzen**

> Eine lokale Beobachtung erlaubt die Bildung zeitlich passender Afferenzen bei freier Kontaktquote.

*Lean:* `Research.RecruitedForecastGrowth.source_range_iff_confirmation` · *Geltung:* Ein Beobachtungspfad je Ziel, begrenzter Quellzeitindex und feste Leitungsverzögerungen. · *Annahmen:* — · *Ziele:* G4 Vorhersage, G6 Generalisierung · *Hängt ab von:* KM-246, KM-249 · *Mechanismus:* `M-10` · *Status:* bewiesen

*NERVA:* Bildet die Kandidaten im nativen Netz aus lokalen Ereignissen. Die Gewichte lernen aus späteren realen Ankünften.

**KM-265 · MEC · Eindeutige Abdeckung durch exklusive Quellen**

> Ein Pool aktiviert die durch exklusive Quellen erzwungenen Zellen, wenn sie alle beobachteten Quellen abdecken.

*Lean:* `Research.RecruitedUniqueCover.unique_irredundant_iff_forced_cover` · *Geltung:* Zellpool mit sichtbaren Quellen und vollständig eintreffenden positiven Stützen. · *Annahmen:* — · *Ziele:* G7 Rekombination · *Hängt ab von:* KM-258, KM-261 · *Mechanismus:* `M-11` · *Status:* bewiesen

*NERVA:* Zählt die Kandidatenstützen pro Quelle und ermöglicht eindeutig rekombinierbare überlappende Erfahrungen.

<!-- END: generierter Teil -->
---

## 6 Was folgt aus was

Die fünf Ketten below sind der eigentliche Erkenntnisgehalt der Karte: sie
zeigen, wie aus einer Definition eine Aussage, aus einer Aussage ein Grenzfall
und aus dem Grenzfall ein neuer Mechanismus wird. Sie sind *handgeschrieben*,
nicht generiert — die Abhängigkeitsrichtung ist inhaltlich, nicht formal.

### Kette 1 — Vom Rahmen zum Meilenstein (Existenz)

*„Es gibt ein System, das die Meilensteinbedingung erfüllt."*

```text
KM-001  Systembegriff (advance : State → Obs → State)
  └─ KM-002  advance ist die einzige Zustandsänderung
      └─ KM-018  Lokalität in Meilensteinform
          ├─ KM-060  Das Zwei-Assoziations-Modell (TAM)
          │   └─ KM-065  Das TAM erfüllt Lokalität
          └─ KM-023  Die Meilenstein-Prädikate

KM-019  Skalenrelative Nichtentartung ──┐
KM-020  Gemeinsamer Erwerb und Abruf ───┼─ KM-068  Der erste Meilenstein ist erfüllbar
KM-021  Trennschärfe des Abrufs ────────┘        │
KM-066  Unter rho·peak < theta scheitert ─┐      ├─ KM-069  mit konkretem Parameterset
KM-067  Unter rho·peak ≥ theta gelingt ──┘      ├─ KM-070  Die weiche Landung trägt denselben Meilenstein
                                                  ├─ KM-074  Beide Assoziationen aus einer Lernhistorie
                                                  └─ KM-075  Gemeinsamer Meilenstein mit skalenrelativer Schwelle
```

**Was das bedeutet:** Der erste Meilenstein ist nicht angenommen, sondern
*erfüllbar* — es existiert ein konkretes Zustandsmodell und ein konkretes
Parameterset. Damit ist die erste Antwort auf die Frage „geht das überhaupt?"
gegeben. Allerdings: nur für das TAM, dessen Kanäle vorgegeben sind
(siehe Kette 3 und §7).

### Kette 2 — Die Unmöglichkeitsseite (Grenze)

*„Dauerhafte Speicherung ist unter den TAM-Regeln unmöglich."*

```text
KM-060  Das TAM
  └─ KM-061  Die BCM-artige Lernregel
      └─ KM-062  Der postsynaptische Antrieb ist positiv
          └─ KM-076  Der Depressionsdruck kippt unterhalb der Schwelle
              └─ KM-077  Das Gewicht fällt linear gegen null
                  └─ KM-078  Das TAM speichert A nicht dauerhaft   [IMP]
                      └─ KM-109  F-10: Erhaltung über einen Schritt ist keine dauerhafte Speicherung
                          └─ KM-127  M-8: dauerhafte Erhaltung            [offen]
                              └─ KM-130  HYP: Konsolidierung ermöglicht dauerhafte Speicherung [offen]
```

**Was das bedeutet:** G2 ist unter den Regeln des TAM *nicht* dauerhaft
erreichbar. Das ist kein gescheiterter Beweisversuch, sondern ein
Unmöglichkeitsnachweis: die Regeln selbst erzeugen den Verlust. Die Kette
endet in einem offenen Mechanismus (M-8) und einer offenen Hypothese (KM-130)
— dort, nicht früher, ist die nächste Untersuchung.

> Querverweis: **KM-146 (A2)** — `rho · peak ≥ theta` — ist die Annahme, unter
> der die Erhaltung über *einen* Schritt gelingt. Sie ist in der Rust-Konfiguration
> **nicht** garantiert. Der Meilenstein hängt damit an einer Randbedingung,
> die praktisch noch nicht abgesichert ist.

### Kette 3 — Die Kopplung (Zweifel an der Modellierung)

*„Lokalität garantiert keine Unabhängigkeit der Lernkanäle."*

```text
KM-065  Das TAM erfüllt Lokalität
  └─ KM-079  Der Antrieb wächst streng mit dem fremden Kanal
      └─ KM-080  Die Aktualisierung von Kanal A folgt Kanal B
          └─ KM-081  Die Kanäle des TAM sind gekoppelt        [IMP]
              └─ KM-082  Das TAM erfüllt Kanalunabhängigkeit nicht   [IMP]
                  └─ KM-110  F-11: Lokalität impliziert keine Unabhängigkeit
                      └─ KM-128  M-9: kanalgetrennte postsynaptische Ziele  [offen]
                          └─ KM-131  HYP: die Kanalzuordnung kann emergieren [offen]
```

**Was das bedeutet:** Die wichtigste negative Erkenntnis des Forschungsbereichs.
Zwei Kanäle mit *derselben* lokalen Regel sind eben deshalb gekoppelt, weil der
postsynaptische Antrieb des einen Kanals den des anderen mitbestimmt. Lokalität
schließt damit eine globale Steuerung aus, aber sie schließt *Kreuzrede
zwischen Kanälen* nicht aus — und die ist für G3 (Assoziation) genau das
Problem. Die Kette endet deshalb in dem Mechanismus, der die fehlende Trennung
einführen soll (M-9), und in der Hypothese, dass die Zuordnung dann von selbst
entstehen kann (KM-131).

### Kette 4 — Die Rückführungsbrücke (Methodik)

*„Wie kommt eine lokale Behauptung zu einer globalen Aussage?"*

```text
KM-004  Reachable st
  └─ KM-006  Erreichbarkeit ist lokal abgeschlossen
      ├─ KM-010  G0 (Stabilität) → KM-024  G0 gilt lokal
      │                          → KM-042  Stabilität impliziert eine lokale Gewichtsschranke
      │                          → KM-043  Stabilität impliziert eine lokale Ausgabeschranke
      └─ KM-105  F-6: Die Rückführungsbrücke
```

**Was das bedeutet:** Der methodische Kern von SPEC §6. Weil die Erreichbarkeit
gegenüber einem lokalen Schritt abgeschlossen ist, genügt es, Eigenschaften an
*lokalen* Schritten zu zeigen, um sie über *alle* Reizfolgen auszuweisen. Damit
ist der Weg von der formalen Verifikation einzelner Regeln zu globalen Aussagen
über das System geebnet — und die Grenzen der Verifikation liegen an den
Annahmen, nicht an der Technik.

### Kette 5 — Die Lücken (Was fehlt)

```text
G4  Vorhersage
    KM-014 → KM-039  G4 setzt G1 voraus
             KM-034  G4 legt eine Randbedingung an die Umwelt fest
               └─ KM-123  M-4: Vorwärtsmodell-Kanal                     [offen]
                   └─ KM-132  HYP: Vorhersage ohne überlernte Sequenz    [offen]

G6  Generalisierung
    KM-016 → KM-040  G6 setzt G1 voraus
             └─ KM-124  M-5: Merkmalsraum-Repräsentation              [offen]
                 └─ KM-133  HYP: Generalisierung braucht eine absolute Mindestdistanz [offen]

G7  Rekombination
    KM-017 → KM-041  G7 setzt G1 voraus
             └─ KM-125  M-6: linearer Abruf                          [offen]

Strukturelle Plastizität
    KM-070  Die weiche Landung trägt denselben Meilenstein
      └─ KM-072  Die weiche Landung erreicht die obere Schranke nie      [IMP]
          └─ KM-103  F-4: Spielraum an der Grenze
              └─ KM-126  M-7: strukturelle Kanalentstehung/-entfernung  [offen]
```

**Was das bedeutet:** Für G4, G6 und G7 existiert jeweils die formale
Definition (Ebene 2) und jeweils die *notwendige* Bedingung (Ebene 3). Es
fehlt durchgehend die *hinreichende* Bedingung und damit der Mechanismus. Bei
G4 kommt eine zweite, unbequeme Randbedingung hinzu: G4 legt eine
Anforderung an die *Umwelt* fest, nicht an das System.

### Kette 6 — Die Gegenbeispiele (Nichtentartung)

```text
KM-011  G1 (Repräsentation)
  └─ KM-047  Eine konstante Antwort repräsentiert nichts        [IMP]
KM-012  G2 (Gedächtnis)
  ├─ KM-048  Ein eingefrorenes Gedächtnis ist kein Gedächtnis   [IMP]
  └─ KM-050  Das brüchige System erfüllt G2 nicht               [IMP]
KM-010  G0 (Stabilität)
  └─ KM-051  Das wachsende System erfüllt G0 nicht              [IMP]
KM-047 + KM-048
  └─ KM-049  Das unbewegliche System erfüllt weder G1 noch G2     [IMP]
KM-013  G3 (Assoziation)
  └─ KM-052  Gleichförmige Aktualisierung kann nicht assoziieren [IMP]
      └─ KM-104  F-5: „Zwei große Kanäle" ist keine Assoziation
          └─ KM-120  M-1: kanalabhängige Lernregel
```

**Was das bedeutet:** Die Sollzustände sind gegen die naheliegenden
Entartungen abgesichert. Ein System, das nichts tut, erfüllt weder G1 noch G2;
ein System, das unbegrenzt wächst, erfüllt G0 nicht. G3 verlangt *Selektivität*,
nicht bloß zwei große Kanäle.

### Kette 7 — Die weiche Landung (Robustheit)

```text
KM-068  Der erste Meilenstein ist erfüllbar
  └─ KM-070  Die weiche Landung trägt denselben Meilenstein
      ├─ KM-071  Die weiche Landung erhält die Schranken
      ├─ KM-072  Die weiche Landung erreicht die obere Schranke nie   [IMP]
      ├─ KM-073  Ohne Lerndruck bleibt ein Kanal unverändert
      ├─ KM-084  Die weiche Landung erhält die Schranken der Bibliothek
      │   └─ KM-085  Die Produktivregel erreicht die Schranke nie     [IMP]
      └─ KM-122  M-3: weiche Landung statt Klemmung
```

**Was das bedeutet:** Der Meilenstein ist kein Artefakt der Klemm-Modellierung
(KM-102 / F-3). Er wird von der Produktivregel getragen — mit der Einschränkung,
dass die Produktivregel die obere Schranke nie erreicht (KM-085). Das ist eine
Aussage über das *Verhalten*, nicht über die Modelltreue, und begründet die
Anforderung, beide Wege (Modell und Bibliothek) zu prüfen, bevor eine
numerische Aussage auf den produktiven Code übertragen wird.

### Querverbindungen

| Von | Nach | Art |
|---|---|---|
| KM-046 | KM-035 … KM-041 | Die Abhängigkeiten zwischen den Zielen sind azyklisch — die Ziele bilden ein *Diagramm*, keinen Zyklus. |
| KM-022 (Kanalunabhängigkeit) | KM-082, KM-144 | Die Definition des Zieles, dessen Verletzung KM-082 belegt; A5 ist *nicht* dasselbe wie Kanalunabhängigkeit. |
| KM-083 | KM-148 | Der Spurabfall der Bibliothek ist der des Modells — der Abgleich zwischen Modell und Produktivcode. |
| KM-024 | KM-010 | „G0 gilt lokal" macht die Stabilitätsaussage von der globalen zur lokalen Prüfung. |

---

## 7 Was dem System fehlt

Die Karte zeigt, was *nicht* bewiesen ist. Diese Liste ist die ehrliche
Bilanz des Forschungsbereichs.

### 7.1 Offene Ziele

| Ziel | Definition | Notwendige Bedingung | Hinreichende Bedingung | Mechanismus |
|---|---|---|---|---|
| **G0** Stabilität | KM-010 | KM-030, KM-031, KM-032, KM-034 | KM-068 | KM-070, KM-122 |
| **G1** Repräsentation | KM-011 | KM-030; Voraussetzung von KM-036 … KM-041 | — | — |
| **G2** Gedächtnis | KM-012 | KM-031, KM-033, KM-035, KM-038 | KM-067 (bedingt) | KM-121 |
| **G3** Assoziation | KM-013 | KM-037, KM-038 | KM-074 | KM-120, KM-128 |
| **G4** Vorhersage | KM-014 | KM-034, KM-039 | — | KM-123 |
| **G5** Kontinuierliches Lernen | KM-015 | KM-032, KM-035, KM-036 | KM-068 | KM-121, KM-128 |
| **G6** Generalisierung | KM-016 | KM-040 | — | KM-124 |
| **G7** Rekombination | KM-017 | KM-041 | — | KM-125 |

Vier der acht Ziele (G1, G4, G6, G7) haben noch **keine** hinreichende
Bedingung.

### 7.2 Die zentrale strukturelle Lücke

Das TAM hat die Gedächtniskanäle **vorgegeben**: die Antwortfunktion
unterscheidet die Reize bereits nach ihrem Inhalt (A5 / KM-144). Damit ist
G3 im Modell nicht eigentlich *erworben*, sondern *eingebaut*. Die Leiterstufe
dieser Lücke ist:

```text
 01  Zwei vorgegebene Gedächtniskanäle          ← erreicht (Kette 1)
 02  Vollständiger sequenzieller A/B-Nachweis   ← erreicht (KM-074, KM-075)
 03  Unabhängige Reize mit überlappenden Eingängen
 04  Emergente Gedächtniszuordnung               ← offen (KM-131)
 05  Strukturelle Plastizität und Interferenz   ← offen (KM-126)
 06  Übertragung auf das Rust-Netzwerk
```

Die Stufen 03–05 sind genau die Mechanismen M-9 (KM-128), M-7 (KM-126) und
die Hypothesen KM-131, KM-130.

### 7.3 Annahmen ohne Absicherung in der Praxis

| Annahme | Katalogeintrag | Zustand in Rust |
|---|---|---|
| A2 `rho · peak ≥ theta` | KM-146 | **offen** — nicht explizit garantiert |
| A5 getrennte Kanäle | KM-144 | **offen** |
| A9 `theta > 0` | KM-147 | **offen** — `Params.Valid` erlaubt nur `0 ≤ theta` |
| A6 Lokalität | KM-143 | geprüft für isolierte Regeln, **offen** für die Kombination (KM-110) |

### 7.4 Offene Hypothesen

| Hypothese | Katalogeintrag | Hängt ab von |
|---|---|---|
| Konsolidierung ermöglicht dauerhafte Speicherung | KM-130 | KM-078, KM-127 |
| Die Kanalzuordnung kann emergieren | KM-131 | KM-022, KM-128 |
| Vorhersage ohne überlernte Sequenz | KM-132 | KM-034, KM-123 |
| Generalisierung braucht eine absolute Mindestdistanz | KM-133 | KM-040, KM-124 |

### 7.5 Offene Experimente

Die mathematischen Aussagen sind bewiesen, die *experimentelle* Bestätigung
steht aus: E-1 bis E-5 (Kern des Meilensteins), E-6 bis E-8 (Gegenexperimente
zu den negativen Ergebnissen aus Kette 2 und Kette 3). Siehe
`research/experiments/README.md`.

### 7.6 Was *nicht* fehlt

Der Rahmen selbst ist vollständig: KM-001 bis KM-007 definieren System, Schritt,
Reizmessung, Erreichbarkeit und lokale Regel und beweisen die Abgeschlossenheit
der Erreichbarkeit. Die Rahmenbedingungen R1–R4, R6 und R8 sind damit
**strukturell** nicht darstellbar (KM-001, KM-141), nicht bloß nicht geprüft.
Das ist die eine Aussage dieses Abschnitts, die bereits jetzt gilt.

---

## 8 Wie man hier weiterliest

Die Karte ist ein Index, kein Ersatz für die Dokumente. Die günstigste
Reihenfolge:

| Schritt | Dokument | Was man dort lernt |
|---|---|---|
| 1 | `research/SPEC.md` | Die Forschungsgrundsätze: Rahmenbedingungen, Methodik, Trennung von Lean und Rust. |
| 2 | `research/GOALS.md` | Was soll erreicht werden — die acht Sollzustände mit ihren Erfolgskriterien. |
| 3 | `research/findings/README.md` | Was bereits bekannt ist: F-1 bis F-11 im Klartext. |
| 4 | **diese Karte** | Wie die Erkenntnisse zusammenhängen: Ebenen, Kategorien, Ketten, Lücken. |
| 5 | `research/STATUS.md` | Was bewiesen ist, was widerlegt, was offen ist, wo der Engpass liegt. |
| 6 | `research/ROADMAP.md` | Was als Nächstes untersucht wird. |

Und wenn eine einzelne Aussage im Detail interessiert:

| Frage | Ort |
|---|---|
| Wie ist ein Sollzustand genau definiert? | `research/lean/Research/Goals.lean` |
| Welche Bedingung ist notwendig, und warum? | `research/lean/Research/Necessary.lean`, `Dependencies.lean` |
| Wie sieht das Modell aus? | `research/lean/Research/Model/` |
| Wie hängt das Modell an der Bibliotheksverifikation? | `research/lean/Research/NERVALink.lean` |
| Wo steht die vollständige Aussage? | `research/knowledge/catalog.yaml` (maschinenlesbar) |

### Pflege der Karte

Die Karte wird nicht von Hand gepflegt: `research/knowledge/catalog.yaml` ist
die Quelle der Wahrheit, `check_catalog.py` prüft sie gegen die Lean-Quellen
(Satzzahlen, Auflösbarkeit aller zitierten Lean-Namen) und gegen diese Datei
(gleiche Menge an Kennungen). Neue Aussagen entstehen daher immer zuerst im
Katalog und erscheinen danach hier.

---

*Stand: siehe `research/STATUS.md`. Nächste Meilensteine: siehe
`research/ROADMAP.md`.*
