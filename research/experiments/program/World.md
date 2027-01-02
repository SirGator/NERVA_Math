# E-40 · Wenn die Handlung den nächsten Reiz bestimmt

Im [Rundgang](world.py) steuert derselbe Prozess das Netz über 112
Episoden hinweg. Sechzehn Räume bilden einen Ring mit je zwei Ausgängen.
An jeder Tür erscheinen zwei aufeinanderfolgende Zeichen aus einem
Alphabet von vier Zeichen. Jedes geordnete Paar kennzeichnet genau einen
Raum. Für jeden Seed werden die Türzeichen und die vier gleich häufigen
Raumfarben unabhängig durcheinandergewürfelt.

Der richtige Ausgang führt einen Raum weiter, der andere einen Raum
zurück. Fehlt eine eindeutige motorische Antwort, bleibt der Agent
stehen. **Erst nach dieser Bewegung** erhält das Netz auf eine eigene
Anfrage hin die Farbe und den richtigen Ausgang des soeben geprüften
Raums. Alle anderen Rückmeldungen bleiben leer. Der nächste Reiz kommt
vom erreichten Ort. Die Umgebung liefert bei Nachfrage ein verlässliches
Lehrsignal. Damit bleibt offen, ob die bloßen Folgen einer Bewegung als
Lernsignal ausreichen würden.

## Protokoll und Messgrößen

Jede Episode dauert 24 Entscheidungen. Erfolg bedeutet, mindestens
einmal einen Nettovorsprung von 16 Räumen gegenüber dem Start zu erreichen.
Der Versuch geht nach dem ersten Erfolg bis zum Ende der Episode weiter.
Alle 16 Episoden kommt jeder Startort genau einmal vor. Der Episodenwechsel
versetzt nur die Position. Das Netz erfährt weder die Raumnummer noch den
Episodenbeginn, seinen Fortschritt oder den Zeitpunkt der Umstellung.

| Phase | Episoden | Vorwärtsausgang für Farben 0, 1, 2, 3 |
|---|---:|---|
| Erwerb | 48 | links, links, rechts, rechts |
| Wechsel | 64 | links, rechts, rechts, links |

Die beiden Verfahren `full` und `no_audit` durchlaufen pro Seed dieselbe
Karte und dieselben Startorte. Ihre besuchten Räume können voneinander
abweichen. Die Seeds 401, 409 und 419 bilden drei gepaarte Läufe.
Die 16.128 Entscheidungen sind voneinander abhängig.

Neben den erfolgreichen Episoden erfasst `world.json` die Zahl der Anfragen,
Vorwärtsbewegungen, Rückschritte und Halte sowie den ersten erfolgreichen
Schritt je Episode. `first_16_perfect_end` bezeichnet innerhalb der
jeweiligen Phase das Ende der ersten 16 aufeinanderfolgenden Episoden
mit 384 fehlerfreien Vorwärtsschritten. `null` bedeutet, dass dieses
Kriterium bis zum Phasenende ausblieb.

Eine zufällige unabhängige Wahl zwischen beiden Ausgängen erreicht das
Ziel mit Wahrscheinlichkeit 0,0911 % je Episode. Durch Spiegelung nach
dem ersten Erreichen von +16 ergeben sich unter den 2²⁴ Folgen alle mit
genau 20 Vorwärtsschritten sowie zweimal so viele wie mit mehr als 20.
Eine stets richtige Wahl erreicht das Ziel in Schritt 16. Eine perfekt
gelernte, danach unveränderte Anfangspolitik kann nach dem Wechsel
keine Runde vollenden, weil sie an einem umgestellten Ausgang umkehrt.
Die [Tests](test_world.py) prüfen diese beiden Grenzfälle sowie den
Zeitpunkt der Rückmeldung und den Rückweg über den Kartenrand.

## Beobachtung

| Prüfmechanismus | Phase | Runde geschafft | Anfragen je Entscheidung | Letzte 16 Episoden je Seed |
|---|---|---:|---:|---:|
| Mit Nachprüfung | Erwerb | 133/144 | 674/3.456 | 48/48 |
| Nur bei Unsicherheit | Erwerb | 133/144 | 202/3.456 | 48/48 |
| Mit Nachprüfung | Wechsel | 174/192 | 654/4.608 | 48/48 |
| Nur bei Unsicherheit | Wechsel | 0/192 | 0/4.608 | 0/48 |

Die Nachprüfung kostete beim Erwerb 472 zusätzliche Anfragen bei gleicher
Zahl erfolgreicher Runden. Nach dem Wechsel blieben die alten Antworten
zunächst eindeutig. Ohne Nachprüfung erhielt das Netz deshalb keine
Gelegenheit, sie zu korrigieren. In den letzten 16 Episoden jedes Seeds
führten zusammen 575 von 1.152 Entscheidungen vorwärts, doch wiederholtes
Umkehren verhinderte jede vollständige Runde.

Mit Nachprüfung gelangen auf jeder Karte 58 von 64 Runden nach der
Umstellung. Die erste Folge von 16 fehlerfreien Episoden endete nach 23,
22 und 22 Episoden. Alle 1.152 Entscheidungen im letzten Messabschnitt
führten vorwärts. Der Vergleich lässt offen, wie eine gleich teure,
zufällig verteilte Nachprüfung abgeschnitten hätte.
