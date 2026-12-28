# Wie beeinflusst die mittlere Abweichung die Anpassung einer bestehenden Synapse?

[Lean-Datei](../src/NERVA/Development/UpdateLevel.lean). Die
[Quellwahl](recruitment-level.md) bewertet eine neu mögliche
Verbindung mit der Wurzel der Energie im Nenner. Die Anpassung des
Gewichts verwendet die Energie selbst. Bei einer festen Messung
ergibt sich deshalb eine andere Bedingung für die Wirkungsrichtung.

Sei m der Mittelwert der Quellaktivität x und d der Mittelwert der
Abweichung r zwischen gekoppelter und freier Reaktion. c ist die
Kovarianz von x und r. v ist die Varianz von x zuzüglich einer
positiven Regularisierung. Mit p = ±1 für Erregung oder Hemmung
und Lernrate η wird aus dem Betrag w zunächst

    q(a) = v + a m²
    w(a) = w + η p (c + a m d) / q(a).

Für zwei nichtnegative Anteile a und b zeigt `step_change` die exakte
Differenz

    w(b) − w(a) = η p (b−a) m v (d−m c/v) / (q(a) q(b)).

Bei nichtnegativer Quellaktivität und Lernrate entscheidet für b ≥ a
das Vorzeichen von **d−m c/v** über die Richtung. Der Term zieht den
mittleren Beitrag der zentrierten Steigung ab. Für einen nichtnegativen
Rest zeigt `signed_change`, dass die neue erregende Stärke mindestens
so groß und die hemmende höchstens so groß ist.

## Grenzen

* Bereits für x = (0, 1) und r = (−1, 2) ist d positiv, die Veränderung
  der erregenden Stärke beim Wechsel von a = 0 auf 1 jedoch negativ.
  Das Zahlenbeispiel verwendet v = 0,26 und η = 0,01.
* Die Begrenzung auf einen festen Einzelbereich kann einen Unterschied
  auf null bringen. Bei erneuter Aufteilung eines gemeinsamen Budgets
  kann er sein Vorzeichen wechseln. Im Beispiel `shared_cap` steigt ein
  Betrag von 0,10 auf 0,11 bei einer Gesamtsumme von 1,20. Nach der
  Anpassung auf das Budget eins bleibt davon weniger als 0,10.
* Die Rechnung vergleicht dieselben Beobachtungen vor Rückkopplung.
  Sie bestimmt keine Erfolgsquote des rekurrenten Netzes und trifft
  keine Aussage über spätere Fenster mit veränderten Aktivitäten.

Die Sätze gelten über reellen Zahlen. Die Implementierung im
[gemeinsamen Framework](https://github.com/SirGator/NERVA/blob/bffdffb/src/development/local_pairing.rs)
verwendet gleitende Momente und begrenzte Beträge. Die
[Sensory-Prüfung](https://github.com/SirGator/NERVA_Modell/blob/ac4ef05/research/token_ports/refinement-update-protocol.md)
trennt die Wirkungen von erregenden und hemmenden Quellen.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Development/UpdateLevel.lean
lake build NERVA Token
~~~
