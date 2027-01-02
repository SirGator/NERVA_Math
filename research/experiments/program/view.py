"""Generate a self-contained HTML comparison of a completed E-39 BC run."""
import argparse
from hashlib import sha256
from html import escape
import json
from pathlib import Path
from statistics import mean

NAMES = ["Paar-STDP", "Ratenkorrektur", "Lokale Evidenz", "Konsolidierung",
         "Strukturplastizität", "Integriertes Modell"]
STYLE = """
*{box-sizing:border-box}body{margin:0;color:#142d3b;background:#f3f5f3;
font:16px/1.5 system-ui,sans-serif}main{max-width:1080px;padding:3vw;margin:auto}
section{margin:18px 0;padding:24px;background:white;border:1px solid #d5deda;border-radius:12px}
h1,h2,p{margin:0 0 .65em}h1{font-size:clamp(26px,4vw,40px);line-height:1.16;letter-spacing:-.03em}
h2{font-size:21px}header{padding:1em .2em}header b{font:700 14px monospace;color:#09675b}
p{max-width:83ch}small{color:#526976}.scroll{overflow:auto}
table{width:100%;border-collapse:collapse;font-variant-numeric:tabular-nums;font-size:14px}
th,td{text-align:right;border-bottom:1px solid #e8eded;padding:9px 7px;white-space:nowrap}
th{font-size:13px;color:#425b66}th:first-child,td:first-child{text-align:left}
summary{cursor:pointer;font-weight:650;color:#09675b;padding:12px 0}
details{border-top:1px solid #d8e0de}.chart td{text-align:center;border:2px solid white;padding:6px 3px}
.chart th{text-align:center}.chart th:first-child{text-align:left}
.chart td:first-child{text-align:left;padding-right:10px}
@media(max-width:600px){section{padding:14px}main{padding:12px}body{font-size:15px}}
@media print{body{background:white}section{break-inside:avoid}*{print-color-adjust:exact}}
"""


def pct(x):
    return f"{100*x:.1f}".replace(".", ",") + " %"


def table(headers, rows, chart=False):
    heading = "".join(f"<th>{escape(title)}</th>" for title in headers)
    lines = []
    for row in rows:
        cells = []
        for i, value in enumerate(row):
            if chart and i:
                color = "#0e6963;color:white" if value >= .8 else "#b8e4d8" if value >= .4 else "#fde7cd"
                cells.append(f'<td style="background:{color}">{100*value:.0f}</td>')
            else:
                cells.append(f"<td>{escape(str(value))}</td>")
        lines.append("<tr>"+"".join(cells)+"</tr>")
    return (f'<div class="scroll"><table class="{"chart" if chart else "comparison"}">'
            f'<thead><tr>{heading}</tr></thead><tbody>{"".join(lines)}</tbody></table></div>')


def render(out):
    manifest = json.loads((out/"manifest.json").read_text())

    def read(name):
        data = (out/name).read_bytes()
        if sha256(data).hexdigest() != manifest[name]:
            raise ValueError(f"changed run file: {name}")
        return json.loads(data)

    bc = read("BC.json")["summary"]
    rows = read("protection.json")
    html = [f'''<!doctype html><html lang="de"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>NERVA · E-39 · Lernen im Verbund</title><style>{STYLE}</style><main>
<header><b>NERVA &nbsp; / &nbsp; E-39 &nbsp; / &nbsp; B + C</b>
<h1>Was passiert beim Umlernen?</h1>
<p>Sechs Lernregeln im selben Ereigniskern. Die ersten Versuche prüfen einzelne
Zuordnungen. Danach muss ein zweites Gewebe mit den Antworten des ersten lernen.</p></header>
<section><h2>Bestätigung auf sieben neuen Seeds</h2>
<p>Gemittelt über fünf Aufbauten mit 10 bis 240 Zellen. Die Zeiten geben an,
ab welcher Epoche mindestens 90 % richtig bleiben. Ein Strich bedeutet, dass
dies bis zum Ende der Phase in keinem Lauf gelang.</p>''']
    result = []
    for m, name in zip("ABCDEF", NAMES):
        r = bc["models"][m]
        def epochs(key):
            return "–" if r[key] is None else f'{r[key]:.2f}'.replace(".", ",")
        result.append([f"{m} · {name}", epochs("epochs_to_learn"),pct(r["retention"]),
                       epochs("epochs_to_adapt"),pct(r["switch_accuracy"]),pct(r["active_final_per_contact"])])
    html.append(table(["Modell","Erwerb","Nach Ausfall","Umkehr","Umkehr am Ende","Kontakte aktiv"],result))
    html.append('''<small>Die Aktivitätsquote bezieht sich auf die vier schaltbaren
Prognosekontakte je Einheit. F kombiniert Evidenz, Konsolidierung und schaltbare
Verbindungen.</small></section>
<section><h2>Schützt ein lokaler Vergleich die zweite Ebene?</h2>
<p>Nur die Aufgabe der ersten Ebene ändert sich. Die zweite Ebene darf im
geschützten Lauf lernen, wenn derselbe Motor zuerst die Vorhersage und später
die Sensorantwort meldet. Jeder Wert ist die Trefferquote in Prozent für eine
Epoche nach der Umkehr. Je Modell sind neun gepaarte Vergleiche enthalten.</p>''')
    for m, name in zip("FCDE",[NAMES[i] for i in [5,2,3,4]]):
        group = [r["metrics"] for r in rows if r["request"][0]==m]
        curves = []
        for stage, label in [("receiver","Empfänger"), ("chain","Gesamtkette")]:
            for arm, kind in [("sender","ohne"),("sender_gate","mit")]:
                curves.append([f"{label} · {kind} Schutz",
                               *[mean(x[arm][stage][i] for x in group) for i in range(12,24)]])
        html.append('<details'+(' open' if m=="F" else '')+f'><summary>{m} · {name}</summary>')
        html.append(table(["Epoche",*map(str,range(1,13))],curves,chart=True)+"</details>")
    html.append('''<small>Ein unveränderter Empfänger kann bei falschen Eingangssignalen
eine falsche Gesamtausgabe liefern. Die lokale Prüfung und die Kette werden
deshalb separat gemessen.</small></section>''')
    if "D.json" in manifest:
        d=read("D.json")
        source=escape(d["source"]["mode"])
        html.append(f'<section><h2>D · Fehlende Sensorwerte</h2><p>Quelle {source}. '
                    'Treffer von zehn gemeinsamen Prüfaufgaben in zwei Geweben.</p>')
        html.append(table(["Arm","Ausfall","Wiederherstellung","Umkehr","Rückkehr"],
            [[arm,*[r[k] for k in ("gap","restored","reversal","return")]]
             for arm,r in d["summary"]["joint_by_phase"].items()])+"</section>")
    if "E.json" in manifest:
        e=read("E.json")["summary"]
        html.append('<section><h2>E · Kontext im Zeichenmodell</h2><p>Strenge Einzelentscheidung '
                    f'und gemeinsame Zuordnung für {e["pairs_per_panel"]} Fälle mit ungesehenen Füllern.</p>')
        html.append(table(["Regel","Streng","Gemeinsam","Streng nach Umkehr","Gemeinsam nach Umkehr"],
            [[title,*[e[arm][phase][metric] for phase in ("acquired","reversal") for metric in ("raw","joint")]]
             for arm,title in [("ordinary","Gewöhnlich"),("contrast","Kontrast")]])+"</section>")
    return "".join(html)+"</main></html>"


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results",type=Path)
    args=parser.parse_args()
    (args.results/"comparison.html").write_text(render(args.results),encoding="utf-8")
