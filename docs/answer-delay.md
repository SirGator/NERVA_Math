# Welche Information kann die erste Antwort erreichen?

Ein [direkter Dialoggraph](https://github.com/SirGator/Nerva-Token/blob/80a1116/examples/neural_dialog/train.rs)
führt jedes Eingabetoken über ein Eingabeneuron ein. Alle Wege von
einer Eingabe zu einer Ausgabe verlaufen über mindestens ein weiteres
Neuron. Verglichen werden Läufe, die bis zum Beginn des letzten
wechselnden Tokens vollständig übereinstimmen. Das umfasst auch die
kurzfristigen synaptischen Zustände.

Der [allgemeine Pfadsatz](../src/NERVA/Dynamics/SignalDelay.lean)
und seine [Portfassung](../Token/Memory/SignalDelay.lean) gelten bei
synchroner lokaler Aktualisierung. Im ersten Takt erreicht der neue
Reiz die Eingabe, im zweiten kann er den Kern erreichen, frühestens
im dritten die Ausgabe. Die Stärke einer Synapse verändert diese
Untergrenze nicht. Ein bereits früher begonnener Reiz kann die Ausgabe
weiterhin beeinflussen.

## Fehlergrenze für die erste Antwort

Sei p die Zahl der Takte je Token und b die Zahl anschließender
Ereignisse gleicher Dauer vor der ersten Vorhersage. Das
[neue Resultat](../Token/Memory/AnswerDelay.lean) `Wiring.early_score`
verknüpft die Übergangsregel mit einer Prüfmenge aus m verschiedenen
Zieltokens. Bei (1 + b) p ≤ 2 liefert die direkte Ausgabe in allen
Fällen dieselbe Verteilung. Jeder deterministische Decoder dieser
Verteilung kann höchstens eines der m Ziele treffen. Auf der
gleich gewichteten Prüfmenge betragen die mittlere Trefferquote
höchstens 1/m und der mittlere negative Logarithmus der richtigen
Wahrscheinlichkeit mindestens ln(m) Nats.

Der zweite Teil folgt durch Summation von ln(m qᵢ) ≤ m qᵢ − 1
über die verschiedenen Ziele. Ihre Gesamtwahrscheinlichkeit ist
höchstens eins. Der Beweis erlaubt abweichende Wahrscheinlichkeiten
sowie weitere Tokens im Vokabular.

* Bei einem Schlusswort aus genau einem Token und einem anschließenden
  Antwortmarker gilt die Schranke für p = 1. Vierzehn mögliche
  Schlusswörter mit vierzehn verschiedenen richtigen Ersttokens
  ergeben höchstens 1/14 und mindestens ln(14) Nats. Dafür muss
  auch der restliche Präfix einschließlich aller Leerzeichen auf
  Tokenebene übereinstimmen.
* Bei einem erzwungenen Wechsel des zuletzt erzeugten Tokens ohne
  Marker gilt sie für p = 1 und p = 2. Die unmittelbare Folgeverteilung
  kann noch vom älteren Kontext abhängen.
* Hat das Schlusswort mehrere Tokens, setzt die Zeitmessung am ersten
  Unterschied an. Bei direkter Weiterleitung zu Ausgaben,
  unterschiedlich vorbelasteten Zuständen, veränderten Parametern
  oder externer Dekodierung mit Zugriff auf das Eingabewort sind
  die Annahmen neu zu prüfen.

Für größere Zeiten gibt es keine Erfolgsgarantie. Erreichbarkeit,
tatsächlich übertragenes Signal und ein korrekter Gewinner bleiben
verschiedene Kriterien.
