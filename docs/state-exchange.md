# Welche Zustandsgruppen bestimmen eine Antwort?

[StateExchange.lean](../src/NERVA/Dynamics/StateExchange.lean) betrachtet zwei gleich weit fortgeschrittene Läufe A und B mit verschiedenen Antworten. Für jede Zustandsgruppe wählen wir unabhängig, aus welchem Lauf ihr Zustand stammt. Danach gehen beide mit derselben Fortsetzung weiter. Die Funktion `f` ordnet jeder Mischung die vollständige beobachtete Antwort zu. Sie kann mehrere erzeugte Tokens oder eine ganze Handlungsfolge enthalten.

## Hinreichende Gruppen

Eine Menge S von Gruppen ist `Sufficient`, wenn die Antwort immer dem Lauf A folgt, sobald alle Gruppen aus S von A stammen, und dasselbe für B gilt. Alle übrigen Gruppen dürfen beliebig gemischt sein. Über Mischungen innerhalb von S wird dabei keine Aussage getroffen.

`sufficient_iff` formuliert das als Prüfung von Gegenbeispielen. Für jede Antwort, die von A abweicht, muss mindestens eine Gruppe aus S auf B stehen. Analog muss bei jeder Abweichung von B mindestens eine Gruppe in S von A stammen.

Zwei Konsequenzen gelten für beliebige Antworttypen und Gruppierungen.

- `Sufficient.mono` zeigt, dass jede Obermenge einer hinreichenden Menge ebenfalls hinreichend ist.
- `Sufficient.intersects` schließt zwei disjunkte hinreichende Mengen aus. Man könnte sonst die erste ganz auf A und die zweite ganz auf B stellen. Die resultierende Antwort müsste zugleich beiden verschiedenen Antworten entsprechen.

## Minimalität für den gewählten Eingriff

`irreducible_iff` gibt ein Kriterium für eine hinreichende Menge, bei der kein Mitglied entfallen darf. Für jedes Mitglied i muss eine Mischung existieren, bei der nur i innerhalb der Menge von der betrachteten Quelle abweicht und die tatsächliche Antwort von deren Antwort verschieden ist. Die Gruppen außerhalb der Menge können bei jedem dieser Gegenbeispiele anders eingestellt sein. Wegen der Monotonie genügt es, die unmittelbaren Teilmengen zu testen.

Bei vier Zustandsgruppen gibt es 16 Mischungen. Für eine Einzelgruppe müssen alle 16 Antworten übereinstimmen, jeweils mit dem zugehörigen Ursprung. Für eine Zweiergruppe gibt es acht Mischungen mit einheitlichem Ursprung innerhalb der Gruppe. Erfüllen diese acht den Test und scheitern beide Einzelgruppen, ist dieses Paar minimal. Mehrere überlappende Paare können minimal sein, etwa bei einer Mehrheitsentscheidung zwischen drei Stimmen.

Die Minimalität betrifft den untersuchten Zeitpunkt, die konkrete Eingabefortsetzung, die beiden Ausgangszustände und die gewählte Aufteilung. Daraus folgt keine Minimalität einzelner Neuronen. Auch die praktische Erreichbarkeit gemischter Zustände durch normale Eingaben bleibt offen.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Dynamics/StateExchange.lean
lake build NERVA Token
~~~
