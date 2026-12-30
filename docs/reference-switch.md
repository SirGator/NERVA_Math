# Wie viel Unterscheidung eine richtige Antwort verlangt

[Lean-Modul](../Token/Research/ReferenceSwitch.lean) · [Prüfplan][plan] ·
[Ausführbare Gegenproben][probe] · [Zählung][count]

Bei `FGM|FBN?FG` und `FGM|FBN?FB` ist bis auf den letzten
Buchstaben alles gleich. In der ersten Welt lauten die Zielantworten
`1.` und `2.`. Kann ein System in derselben Umgebung beide Antworten
richtig geben, muss irgendeine Unterscheidung der beiden Eingaben
die Entscheidung erreicht haben.

## Welche Annahmen der Schluss braucht

`distinguishes` betrachtet eine beliebige deterministische Ausgabe
als Funktion eines vorangehenden Zustands. Der Zustand kann alle
Informationen enthalten, die die Ausgabe verwendet. Gleiche
Zustände erzwingen gleiche Ausgaben. Für die tatsächliche Messung
beginnt jeder Aufruf in derselben frischen Sitzung mit demselben
eingefrorenen Graphen und denselben Optionen. Der Eingriff
betrifft nur den einen Buchstaben. Die beiden Lernwelten werden
dabei jeweils für sich betrachtet. Sie dürfen verschiedene
Modelle enthalten.

Der Schluss gilt für den Zustand, von dem die Ausgabe vollständig
abhängt. Für eine ausgewählte Teilmenge von Zellen oder für einen
einzelnen Messzeitpunkt ist diese Voraussetzung gesondert zu
begründen. Der Versuch lokalisiert weder eine Speicherung noch
ein Verständnis. Auch zwei verschiedene falsche Ausgaben würden
eine Empfindlichkeit gegenüber dem Zeichen zeigen.

## Eine notwendige Mindestzahl richtiger Wechsel

Eine vollständige Gruppe hat acht Fragen mit gleichen und acht
Fragen mit verschiedenen Kategorien. Die letzten acht bilden vier
Paare mit gegensätzlichen Zielantworten. Sind die beiden Antworten
eines Paars gleich, kann höchstens eine stimmen. Allgemeiner gibt
es in jedem solchen Paar höchstens einen Treffer zuzüglich eines
weiteren, wenn beide Antworten stimmen.

Für G Gruppen, K richtige Einzelantworten und W Paare mit zwei
richtigen Antworten folgt aus `panel`

~~~text
K ≤ 8G + 4G + W = 12G + W.
~~~

Bei 16 Gruppen mit gleichem Anfang erfordern 90 % Einzelgenauigkeit
mindestens 231 von 256 Antworten. Somit sind mindestens 39 von 64
Wechseln auf beiden Seiten richtig zu beantworten. `minimum_switches` prüft die Rechnung mit
ganzen Zahlen. Wenn die letzte Position der Anfrage ignoriert
wird, ergibt `omitted` höchstens 192 Treffer und nebenbei keine
einzige vollständige Gruppe. Die Rechnung ist symmetrisch für
gleiches Ende und ignorierten Anfang. Hat das System dagegen
keine feste Ausgabefunktion oder stammen die beiden Antworten
von verschiedenen Modellständen, ist die Voraussetzung verletzt.

## Warum der Gesamtwert irreführen kann

`byKey` vergleicht ausschließlich den Schlüssel des Bezugsnamens mit
dem Schlüssel des linken Namens. Bei Gleichheit liefert die Funktion
den linken Kategorienwert, sonst den rechten. `equal_targets` und
`exact_key` zeigen, wann dieser Vergleich alle Antworten richtig
gibt und wann nur eine von zwei entgegengesetzten Antworten gelingt.

Nimmt man die erste Stelle als Schlüssel, unterscheiden sich
bei den früheren 56 regulären Testpaaren alle Schlüssel. Beim
Kreuzen zweier regulärer Listen gilt das noch für 112 von 128
Paaren. Auf diesen 112 Gruppen sind alle 16 Antworten richtig.
Bei den 16 weiteren gelingen genau zwölf. `pooled_example` prüft,
dass 1.984 von 2.048 Treffern und 112 vollständige Gruppen beide
globalen Leistungsgrenzen übersteigen. Die tatsächliche Verteilung
der Fälle und die Buchstabenintervention prüft der
[Generator][count] zusätzlich in beiden Aufgabenformen. Die
arithmetischen Aussagen benötigen keine statistische Unabhängigkeit.

~~~sh
lake build Token.Research.ReferenceSwitch
~~~

[plan]: https://github.com/SirGator/NERVA/blob/98479cf97943e50864a94a3edf0e59b9d68fb30a/docs/research/retention-spelling-protocol.md
[probe]: https://github.com/SirGator/Nerva-Token/blob/3adf2dcb0a023c8d4ca7ce63a80e947e9e5e24c4/docs/benchmarks/recovery/spelling.md
[count]: https://github.com/SirGator/Nerva-Token/blob/e1472e29cdc04245a639716975fd6ab1c99e181d/docs/benchmarks/tools/recovery/spelling.py
