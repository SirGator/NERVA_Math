/-
# NERVA Research — Framework

Grundbegriffe des Forschungsbereichs `NERVA_lean/research`.

Dieses Modul definiert den **mechanismus-unabhängigen** Rahmen, in dem die
funktionalen Sollzustände G0–G7 (siehe `Research.Goals`) formuliert werden:

* `Channel` — Index einer internen Einheit (Repräsentations-, Gedächtnis- oder
  Abrufkanal).
* `System` — ein neuronales System, beschrieben über genau die Zugriffe, die
  für G0–G7 nötig sind: Anfangszustand, elementarer Schritt, interne
  Repräsentation, Gedächtnisinhalt, abgegebene Größe.
* `run` — der Zustand nach einer Reizfolge.
* `Reachable` — die Menge der vom System erreichbaren Zustände.

**Absicht.** Die Sollzustände dürfen nicht von konkreten STDP-Regeln,
Neuronentypen, Gewichten oder Netzwerkstrukturen abhängen. Deshalb beschreibt
`System` *nur* die funktionale Oberfläche; jede konkrete Realisierung — die
NERVA-Library oder ein Modell des Forschungsbereichs — ist eine Instanz.

**Rahmenbedingungen (SPEC §4).** Die Signatur von `advance` ist
`State → Obs → State`: der Schritt sieht *nur* den Zustand und den Reiz. Es
existiert kein Eingangskanal für eine externe Bewertung — kein globaler
Fehler, kein Belohnungssignal, kein Label. Das ist eine **strukturelle**
Eigenschaft des Rahmens und damit formal überprüfbar: eine Implementierung,
die eine externe Bewertung benötigt, kann in diesem Rahmen nicht ausgedrückt
werden.

Siehe `research/SPEC.md` und `research/GOALS.md`.
-/
import Mathlib

namespace Research

/-- Index einer internen Einheit: Repräsentations-, Gedächtnis- oder Abrufkanal. -/
abbrev Channel := ℕ

/-- Ein neuronales System, beschrieben über die Zugriffe, die für die
funktionalen Sollzustände G0–G7 nötig sind.

Die Beschreibung ist bewusst **funktional**: sie legt fest, welche Größen ein
System besitzt und wie sie sich verhalten, nicht *wie* sie entstehen. Konkrete
Mechanismen (STDP-Kerne, Neuronentypen, Gewichtsbereiche, Netzwerkstruktur)
sind Implementierungsdetails des jeweiligen `State`-Typs. -/
structure System (Obs : Type) where
  /-- Die Zustandsmenge des Systems. -/
  State : Type
  /-- Der Anfangszustand. -/
  initial : State
  /-- Ein elementarer Schritt: Zustand und Reiz → Zustand.

      **Rahmenbedingung:** die Signatur enthält bewusst keinen Platz für eine
      externe Bewertung. Es gibt keine Verlustfunktion, kein Belohnungssignal
      und kein Label, das in den Lernpfad gelangen könnte. -/
  advance : State → Obs → State
  /-- Der numerische Messwert eines Reizes. Er ist Teil der *Umwelt* und nicht
      des Systems: der Reiz wird gemessen, nicht vom System erzeugt. -/
  reading : Obs → ℝ
  /-- Die interne Repräsentation, die der Zustand zum Reiz `o` trägt. -/
  respond : State → Obs → ℝ
  /-- Der Gedächtnisinhalt von Kanal `k`. -/
  memory : State → Channel → ℝ
  /-- Die abgegebene Größe (Aktivität der Abrufzelle). -/
  readout : State → ℝ

/-- **Dreiecksungleichung für Differenzen.** `|a - b| ≤ |a| + |b|`.

Dies ist die Form, die in den folgenden Modulen durchgehend gebraucht wird: sie
verbindet eine *Differenz zweier beobachtbarer Größen* mit den beiden
Einzelgrenzen — und erlaubt damit, aus globalen Schranken lokale Aussagen zu
gewinnen. -/
theorem abs_sub_le_sum (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa using abs_sub_le a 0 b

namespace System

/-- Zustand nach einer Reizfolge, ausgehend von einem beliebigen Startzustand. -/
def runFrom {Obs : Type} (s : System Obs) (st : s.State) (e : List Obs) : s.State :=
  e.foldl (fun st o => s.advance st o) st

/-- Der Zustand des Systems nach der Verarbeitung der Reizfolge `e`.

Die Reizfolge wird von links nach rechts verarbeitet; `run s (a ++ b)` ist
also der Zustand nach `a`, danach gefolgt von `b`. -/
def run {Obs : Type} (s : System Obs) (e : List Obs) : s.State :=
  s.runFrom s.initial e

@[simp] theorem run_nil {Obs : Type} (s : System Obs) : s.run [] = s.initial := rfl

@[simp] theorem runFrom_nil {Obs : Type} (s : System Obs) (st : s.State) :
    s.runFrom st [] = st := rfl

@[simp] theorem runFrom_singleton {Obs : Type} (s : System Obs) (st : s.State) (o : Obs) :
    s.runFrom st [o] = s.advance st o := by simp [runFrom]

@[simp] theorem run_cons {Obs : Type} (s : System Obs) (o : Obs) (e : List Obs) :
    s.run (o :: e) = s.runFrom (s.advance s.initial o) e := by
  simp [run, runFrom]

@[simp] theorem run_singleton {Obs : Type} (s : System Obs) (o : Obs) :
    s.run [o] = s.advance s.initial o := by
  simp [run, runFrom]

@[simp] theorem runFrom_cons {Obs : Type} (s : System Obs) (st : s.State) (o : Obs)
    (e : List Obs) : s.runFrom st (o :: e) = s.runFrom (s.advance st o) e := by
  simp [runFrom, List.foldl_cons]

@[simp] theorem run_append {Obs : Type} (s : System Obs) (e₁ e₂ : List Obs) :
    s.run (e₁ ++ e₂) = s.runFrom (s.run e₁) e₂ := by
  simp [run, runFrom]

/-- `target` ist vom System ausgehend von `st` unter irgendeiner Reizfolge
erreichbar. -/
def ReachableFrom {Obs : Type} (s : System Obs) (st : s.State) (target : s.State) : Prop :=
  ∃ e : List Obs, s.runFrom st e = target

/-- `st` ist vom System unter *irgendeiner* Reizfolge erreichbar. -/
def Reachable {Obs : Type} (s : System Obs) (st : s.State) : Prop :=
  s.ReachableFrom s.initial st

theorem reachable_run {Obs : Type} (s : System Obs) (e : List Obs) :
    s.Reachable (s.run e) := ⟨e, rfl⟩

theorem reachable_initial {Obs : Type} (s : System Obs) : s.Reachable s.initial :=
  ⟨[], rfl⟩

/-- Jeder von einem erreichbaren Zustand aus lokal erreichbare Zustand ist auch
global erreichbar. Das ist die Grundlage dafür, globale Analysen (z. B.
Stabilitätsaussagen) auf *lokale* Schritte zurückzuführen. -/
theorem reachable_advance {Obs : Type} (s : System Obs) {st : s.State}
    (hr : s.Reachable st) (o : Obs) :
    s.Reachable (s.advance st o) := by
  obtain ⟨e, rfl⟩ := hr
  exact ⟨e ++ [o], by simp [runFrom]⟩

/-- Die Lernregel eines Kanals als Funktion **lokaler** Größen.

`pre` ist die präsynaptische Aktivität, `post` die postsynaptische Aktivität
des Zielneurons, `w` das eigene Gewicht. Weitere Eingaben sind nicht
vorgesehen — insbesondere keine globalen Größen und keine Labels. -/
structure LocalRule where
  /-- Der Lerndruck eines Kanals. -/
  delta : ℝ → ℝ → ℝ → ℝ

end System

end Research
