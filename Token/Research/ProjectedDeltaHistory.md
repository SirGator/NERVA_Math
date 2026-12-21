# Historische Unterschiede im projizierten Delta-Gedächtnis

Im [Prosa-Versuch mit projiziertem Delta-Gedächtnis](https://github.com/SirGator/Nerva-Token/blob/9bed3f4/docs/benchmarks/text-pilot.md#projiziertes-assoziatives-gedächtnis-auf-subword-prosa)
werden 327 Wertmerkmale auf 21 Schlüsseldimensionen
abgebildet. Die Matrix enthält 6.867 Elemente, auch
wenn weitere Tokens verarbeitet werden. Die drei
gelernten Retentionen liegen bei 0,9146163, 0,9119306
und 0,91090477. Der Mischanteil beträgt 0,15.

## Bedingte Schranke für das gelesene Signal

Seien (S) und (T) zwei anfängliche Speichermatrizen.
Beide erhalten danach dieselbe Folge aus (n)
Schlüsseln und Werten bei konstanter Retention (r).
Die Matrizen werden anschließend mit derselben
Abfrage (q) gelesen. Ist (lVert qVert_2le 1),
dann gilt für die Differenz der gemischten Readout-
Merkmale bei identischen direkten Merkmalen und
Mischanteil (m):

[
lVert y_S-y_TVert_2^2
  le m^2 r^{2n} lVert S-TVert_F^2.
]

Der Beweis verbindet die vorhandene Kontraktion
des Delta-Schreibschritts mit Cauchy–Schwarz
beim Lesen. Bei Schreibschlüsseln orthogonal
zur gemeinsamen Abfrage ist für deren Rohwert
die reine Retention (r^n) exakt. Zusätzliche
Schreibkorrekturen müssen den abgefragten
Unterschied daher nicht schneller abbauen.

[Schranke, Orthogonalitätsfall und Matrixversion](../Memory/DeltaRead.lean)

## Einsetzen der Versuchswerte

Bei (rle 0{,}915) und (mle 0{,}150001)
liegt der Multiplikator (m r^n) nach 16 gemeinsamen
Schreibschritten unter 0,0363 und nach 48 unter
0,00212. Das sind Obergrenzen relativ zur
anfänglichen Frobenius-Distanz, keine gemessenen
Prosa-Effekte. Die klein gewählte Toleranz beim
Mischanteil deckt dessen FP32-Repräsentation ab.
Die Herleitung arbeitet über den reellen Zahlen
und enthält keine FP32-Rundungsanalyse.

Gleiche Token-IDs allein garantieren die gemeinsamen
Schlüssel, Werte und Abfragen nicht. Der Backbone
kann auf den zwei Verläufen unterschiedliche Merkmale
liefern. Die Schranke beweist deshalb keine
bestimmte Änderung des Testverlusts und keine
inhaltliche Qualität. Sie gibt eine messbare
Bedingung für eine weitergehende Diagnose vor.
[Konkrete Lean-Prüfungen](../../research/validation/CheckDeltaRead.lean)
