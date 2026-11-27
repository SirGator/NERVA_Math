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
