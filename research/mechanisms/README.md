# Mechanismen

Dieser Ordner sammelt **Kandidaten für lokale Mechanismen**, die aus den
formalen Anforderungen folgen — nicht aus dem Bestand der Bibliothek.

Der methodische Punkt: ein Mechanismus wird nicht eingeführt, weil er in der
Natur vorkommt oder weil er empirisch gut funktioniert, sondern weil eine
*hergeleitete notwendige Bedingung* ihn verlangt.

## Vom Sollzustand zum Mechanismus

Der Weg ist der aus SPEC §6.1:

```text
funktionaler Sollzustand
  → formales Prädikat (Research.Goals)
    → notwendige Bedingung (Research.Necessary, Research.Dependencies)
      → erforderlicher lokaler Mechanismus (hier)
        → Konstruktion (Research.Model.*)
          → Validierung (validation/)
```

Ein Kandidat wird erst dann zu einem Mechanismus-Vorschlag, wenn die
notwendige Bedingung benannt ist, die er erfüllen soll.

## Kandidaten

| ID | Kandidat | benötigt für | Notwendige Bedingung | Status |
|---|---|---|---|---|
| M-1 | **kanalabhängige Lernregel** | G3, G5 | `Selectivity` schließt gleichförmige Aktualisierung aus (`X-4`) | **umgesetzt** im TAM-Modell (`Research.Tam`) |
| M-2 | **Spurenerhaltung über Lernereignisse hinweg** | G2, G5 | `A2` (`rho · peak ≥ theta`); ohne sie `run_ab_wA_lt` | **umgesetzt** |
| M-3 | **weiche Landung statt Klemmung** | G0, G2 | Erhaltung der Schranken ohne Quantisierung | **umgesetzt** in `Research.Model.SoftLanding` |
| M-4 | **Vorwärtsmodell-Kanal** | G4 | G4 verlangt Vorhersage des *nächsten* Reizes | offen (`ROADMAP.md` M2.1) |
| M-5 | **Merkmalsraum-Repräsentation** | G6 | G6 verlangt *relative* Ähnlichkeit zu unbekannten Reizen | offen (`ROADMAP.md` M2.2) |
| M-6 | **linearer Abruf** | G7 | G7 verlangt Superposition der Antworten | offen (`ROADMAP.md` M2.3) |
| M-7 | **strukturelle Kanalentstehung/-entfernung** | R7, alle | der Rahmen erlaubt es, ist aber nicht untersucht | offen (`ROADMAP.md` M3.2) |
| M-8 | **dauerhafte Erhaltung** | G2, G5 | die Depressionsdruck-Akkumulation ist im TAM unvermeidbar (`Research.Tam.tam_no_durable_retention_A`) | **offen** — Kandidat aus `LR-0011` (`ROADMAP.md` M1.5) |
| M-9 | **kanalgetrennte postsynaptische Ziele** | G3, G5 | `Locality` impliziert keine Kanalunabhängigkeit (`Research.Tam.locality_not_sufficient`) | **offen** — Kandidat aus `LR-0012` (`ROADMAP.md` M1.4) |
| M-10 | **Lokal bestätigte Afferenzbildung** | G4, G6, R7 | Die verzögerte Kandidatenankunft muss im lokalen Bestätigungsfenster vor der Beobachtung liegen. Eine feste lokale Quote begrenzt die Struktur. | **umgesetzt und für vier Kontextfolgen geprüft**. [LR-0037](../investigations/LR-0037.md) |
| M-11 | **Eindeutige Abdeckung im Zellpool** | G7 | Bei eindeutiger irredundanter Abdeckung ist jede gewählte Zelle durch mindestens eine exklusive Quelle erzwungen. | **umgesetzt und mit überlappenden Reizen geprüft**. [LR-0039](../investigations/LR-0039.md) |

## Anforderungen an einen Mechanismus-Vorschlag

1. **Lokalität.** Die Regel darf nur lokale Größen verwenden: präsynaptische
   Aktivität, postsynaptische Aktivität, eigenes Gewicht. Das ist die
   mathematische Fassung von R5/R6/R8.
2. **Eine Regel für alle Kanäle.** `Locality` verlangt *eine* Funktion `f` für
   alle Kanäle. Kanalabhängige Sonderregeln sind ausgeschlossen — es sei denn,
   die Kanalabhängigkeit ist *selbst* lokal (etwa ein Vektor von Merkmalen).
3. **Nichtentartung.** Der Mechanismus darf die Nichtentartungsklauseln der
   Spezifikation nicht umgehen: `sep`, `chan_ne`, `persists` und die
   Kreuzrede-Ausschlüsse.
4. **Herleitung.** Der Vorschlag benennt die notwendige Bedingung, aus der er
   folgt, und den Sollzustand, den er adressiert.
5. **Kein Vorgriff auf die Rust-Bibliothek.** Ein Mechanismus-Vorschlag ist
   eine mathematische Aussage. Seine Umsetzung ist eine getrennte, durch
   Experimente abgesicherte Entscheidung (SPEC §12).

## Die beiden neuen Kandidaten im Einzelnen

### M-8 — Dauerhafte Erhaltung

`LR-0011` hat am Zwei-Assoziations-Modell gezeigt, was die Erhaltung über
*einen* B-Schritt verhüllt: unter `theta > 0` (A9) fällt die Spur von A mit
jedem B-Schritt weiter ab, der Depressionsdruck `eta · drive · (trace − theta)`
wird negativ, und `wA` sinkt. Für beliebig viele B-Schritte folgt
zwangsläufig `wA = 0`. Formal:

* `Research.Tam.exists_n_trace_below` — die Spur unterschreitet `theta` für
  genügend große `n`.
* `Research.Tam.retention_horizon` — es gibt ein endliches `n`, ab dem der
  Depressionsdruck nichtpositiv ist.
* `Research.Tam.abSeq_wA_zero` — danach ist `wA` gleich null.
* `Research.Tam.tam_no_durable_retention_A` — **das TAM erfüllt
  `NoDurableRetention`.**

Ein Mechanismus, der dauerhafte Erhaltung liefert, muss also den
Depressionsdruck *umgehen* oder *kompensieren*. Offene Kandidaten, die aus der
Analyse folgen und noch formal zu prüfen sind:

1. **Nichtlinearer Depressionsdruck** — etwa proportional zu `(trace − theta)²`
   oder mit einem Totband, in dem die Depression einsetzt.
2. **Reziproke Stabilisierung** — der Kanal `A` wird nicht durch `B` gedrückt,
   sondern durch einen eigenen, von `A` gespeisten Mechanismus gehalten.
3. **Verschiedene Schwellen für Erwerb und Erhalt** — `A2` sichert den Erwerb,
   eine zweite, niedrigere Schwelle die Erhaltung.
4. **Strukturelle Sicherung** (M-7) — ein Kanal, der über eine Schwelle
   gelernt hat, wird strukturell stabilisiert und gegen Depression geschützt.

Jeder dieser Kandidaten ist **noch kein Mechanismus** im Sinne dieses Ordners:
Es fehlt die Konstruktion und der Beweis, und es fehlt die Prüfung, ob er
selbst wiederum `ChannelIndependence` erfüllt.

### M-9 — Kanalgetrennte postsynaptische Ziele

`LR-0012` hat gezeigt, dass die Kanäle im TAM-Modell über die postsynaptische
Aktivität gekoppelt sind: der postsynaptische Antrieb wächst mit dem Gewicht
des *anderen* Kanals (`drive_strict_wB`), und dadurch verändert sich `wA` mit
`wB` (`updateA_strict`). Damit ist `Locality` erfüllt, `ChannelIndependence`
aber nicht.

Ein Mechanismus, der Kanalunabhängigkeit herstellt, muss die Kopplung an
einer Stelle kappen. Mathematisch mögliche Ansätze:

1. **Separate postsynaptische Ziele** — jeder Lernkanal synapsiert auf ein
   eigenes Zielneuron, dessen Aktivität nur von diesem Kanal gespeist wird.
2. **Kanalselektive Gewichtung** — die Kopplung bleibt, wird aber mit einer
   Gewichtung versehen, die den Beitrag des fremden Kanals unter die
   Wahrnehmungsschwelle drückt (das wäre eine *nichttriviale*
   Entartungsaussage: `ChannelIndependence` fordert Gleichheit, nicht bloß
   Kleinheit — das ist im Definitionstext von `Research.Goals` festgelegt).
3. **Unabhängige Normierung** — der Antrieb wird auf den eigenen Kanal
   normiert, sodass er nicht vom fremden abhängt.

Der erste Ansatz ist der ehrlichste: er verschiebt die Kopplung in die
*Struktur* und macht damit die strukturelle Dynamik (M-7) zu einer
Voraussetzung der G3-Erfüllung. Das ist ein Hinweis darauf, dass die Stufen
04 und 05 der Leiter in [`../STATUS.md`](../STATUS.md) §4.7 nicht unabhängig
voneinander bearbeitbar sind.
