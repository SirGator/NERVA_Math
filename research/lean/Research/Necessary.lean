/-
# NERVA Research — Notwendige Bedingungen

Welche Eigenschaften eines Systems folgen *zwangsläufig* aus den Sollzuständen
G0–G7? Dieses Modul beantwortet die Frage rückwärts (SPEC §6.1, Schritt 2):
aus einer gewünschten Fähigkeit werden die mathematischen Bedingungen
hergeleitet, die sie erfüllen muss.

Die Sätze dieses Moduls sind **keine Konstruktionen** — sie sagen, was gelten
*muß*, wenn ein Ziel erreicht ist. Sie bilden daher die Rückseite der
vorwärtsgerichteten Analyse in `Research.Model.TwoAssociation`.

| Satz | Inhalt |
|---|---|
| `G0_G1_gap_le` | eine repräsentierte Mindestdistanz passt in die Stabilitätsschranke |
| `G0_G2_gap_le` | ein gemerkter Mindestbetrag passt in die Stabilitätsschranke |
| `G0_G5_gap_le` | ein erworbenes Mindestmaß passt in die Stabilitätsschranke |
| `G0_local_update_bound` | ein **lokaler** Schritt ändert einen Kanal höchstens um `2·B` |
| `G0_local_readout_bound` | ein **lokaler** Schritt ändert die Ausgabe höchstens um `2·B` |
| `G4_reading_bound` | Vorhersage setzt beschränkte Reizmessungen voraus |
| `G2_requires_reachable_change` | Gedächtnis setzt einen *erreichten*, vom Anfang abweichenden Zustand voraus |
| `Locality_no_cross_talk` | Lokalität schließt Kanalkreuzrede aus |
| `Locality_update_determined` | Lokalität bestimmt die Kanalaktualisierung vollständig |
| `constant_response_no_G1` | eine konstante Antwort kann keine Repräsentation tragen |
| `frozen_memory_no_G2` | ein eingefrorenes Gedächtnis ist kein Gedächtnis |

**Interpretation.** Die Sätze `G0_local_update_bound` und
`G0_local_readout_bound` sind die Brücke zwischen globaler und lokaler Analyse:
Stabilität ist eine globale Aussage über alle erreichbaren Zustände, aber sie
*impliziert* eine lokale Aussage über jeden einzelnen Schritt. Damit ist die
globale Analyse auf lokale Regeln zurückführbar — die zentrale methodische
Forderung aus SPEC §6.

Siehe `research/GOALS.md` (Abschnitt „Notwendige Bedingungen") und die
Untersuchungen `LR-0002` und `LR-0004`.
-/
import Research.Goals

namespace Research

variable {Obs : Type}

/-! ## Kopplung von Stabilität und den übrigen Zielen -/

/-- **G0 ∧ G1 ⇒ die repräsentierte Mindestdistanz passt in die Schranke.**

Eine Systemausgabe, die auf allen erreichbaren Zuständen betragsmäßig höchstens
`B` ist, kann zwei Reize höchstens um `2·B` unterscheiden. Repräsentation mit
einer Mindestdistanz `gap > 0` setzt daher `gap ≤ 2·B` voraus.

*Konsequenz für die Konstruktion:* Wer eine große Repräsentationsauflösung
fordert, muss die Stabilitätsschranke entsprechend anheben. Beides gleichzeitig
zu fordern ist eine *echte* Kopplung, keine Formalie. -/
theorem G0_G1_gap_le {s : System Obs} {B gap : ℝ} (h0 : G0 s B) (h1 : G1 s gap) :
    gap ≤ 2 * B := by
  obtain ⟨hgap, ⟨a, b, hab, ⟨st, hr, hsep⟩⟩⟩ := h1
  have hst := h0.2.2.2 st hr
  calc gap
      ≤ |s.respond st a - s.respond st b| := by linarith [hsep]
    _ ≤ |s.respond st a| + |s.respond st b| := abs_sub_le_sum _ _
    _ ≤ B + B := by linarith [hst a, hst b]
    _ ≤ 2 * B := by linarith

/-- **G0 ∧ G2 ⇒ der gemerkte Mindestbetrag passt in die Schranke.**

Wie G0 ∧ G1, nur für den Gedächtnisinhalt. -/
theorem G0_G2_gap_le {s : System Obs} {B d : ℝ} (h0 : G0 s B) (h2 : G2 s d) :
    d ≤ 2 * B := by
  obtain ⟨hgap, ⟨w⟩⟩ := h2
  have hinit := h0.2.2.1 s.initial (s.reachable_initial)
  have hrun := h0.2.2.1 (s.run w.env) (s.reachable_run w.env)
  calc d
      ≤ |s.memory (s.run w.env) w.k - s.memory s.initial w.k| := by linarith [w.changed]
    _ ≤ |s.memory (s.run w.env) w.k| + |s.memory s.initial w.k| := abs_sub_le_sum _ _
    _ ≤ B + B := by linarith [hrun w.k, hinit w.k]
    _ ≤ 2 * B := by linarith

/-- **G0 ∧ G5 ⇒ das erworbene Mindestmaß passt in die Schranke.** -/
theorem G0_G5_gap_le {s : System Obs} {B gap : ℝ} (h0 : G0 s B) (h5 : G5 s gap) :
    gap ≤ 2 * B := by
  obtain ⟨hgap, ⟨w⟩⟩ := h5
  have hinit := h0.2.2.1 s.initial (s.reachable_initial)
  have hrun := h0.2.2.1 (s.run (w.env₁ ++ w.env₂)) (s.reachable_run (w.env₁ ++ w.env₂))
  calc gap
      ≤ |s.memory (s.run (w.env₁ ++ w.env₂)) w.k₁ - s.memory s.initial w.k₁| :=
        by linarith [w.mem₁₂]
    _ ≤ |s.memory (s.run (w.env₁ ++ w.env₂)) w.k₁| + |s.memory s.initial w.k₁| :=
        abs_sub_le_sum _ _
    _ ≤ B + B := by linarith [hrun w.k₁, hinit w.k₁]
    _ ≤ 2 * B := by linarith

/-! ## Von globaler zu lokaler Analyse -/

/-- **G0 ⇒ ein einzelner lokaler Schritt ändert einen Kanal höchstens um `2·B`.**

Dies ist die Rückführungsbrücke: die globale Stabilitätsaussage (über *alle*
erreichbaren Zustände) impliziert eine lokale Aussage (über *einen* Schritt von
*einem* erreichbaren Zustand aus). Damit lässt sich Stabilität an lokalen
Regeln prüfen, ohne den globalen Zustandsraum zu enumerieren. -/
theorem G0_local_update_bound {s : System Obs} {B : ℝ} (h0 : G0 s B) {st : s.State}
    (hr : s.Reachable st) (o : Obs) (k : Channel) :
    |s.memory (s.advance st o) k - s.memory st k| ≤ 2 * B := by
  have h₁ := h0.2.2.1 (s.advance st o) (s.reachable_advance hr o)
  have h₂ := h0.2.2.1 st hr
  calc |s.memory (s.advance st o) k - s.memory st k|
      ≤ |s.memory (s.advance st o) k| + |s.memory st k| := abs_sub_le_sum _ _
    _ ≤ B + B := by linarith [h₁ k, h₂ k]
    _ ≤ 2 * B := by linarith

/-- **G0 ⇒ ein einzelner lokaler Schritt ändert die Ausgabe höchstens um `2·B`.** -/
theorem G0_local_readout_bound {s : System Obs} {B : ℝ} (h0 : G0 s B) {st : s.State}
    (hr : s.Reachable st) (o : Obs) :
    |s.readout (s.advance st o) - s.readout st| ≤ 2 * B := by
  have h₁ := h0.2.1 (s.advance st o) (s.reachable_advance hr o)
  have h₂ := h0.2.1 st hr
  calc |s.readout (s.advance st o) - s.readout st|
      ≤ |s.readout (s.advance st o)| + |s.readout st| := abs_sub_le_sum _ _
    _ ≤ B + B := by linarith [h₁, h₂]
    _ ≤ 2 * B := by linarith

/-! ## Vorhersage setzt beschränkte Reizmessungen voraus -/

/-- **G0 ∧ G4 ⇒ die Messwerte der Reize sind beschränkt.**

Vorhersage vergleicht die Systemausgabe mit dem *gemessenen* Reiz. Ist die
Ausgabe beschränkt (G0) und der Vorhersagefehler beschränkt (G4), so muss auch
der Reiz selbst beschränkt sein: `|reading next| ≤ B + err`.

*Bedeutung:* Das legt eine Randbedingung an die **Umgebung** fest, nicht an das
System. Ein System kann nicht beliebig große Reize sinnvoll vorhersagen. -/
theorem G4_reading_bound {s : System Obs} {B err gap : ℝ} (h0 : G0 s B)
    (w : G4Witness s err gap) {pre : List Obs} {next : Obs} {rest : List Obs}
    (henv : w.env = pre ++ next :: rest) :
    |s.reading next| ≤ B + err := by
  have hp := w.predicts pre next rest henv
  have hr := h0.2.1 (s.run pre) (s.reachable_run pre)
  calc |s.reading next|
      = |(s.reading next - s.readout (s.run pre)) + s.readout (s.run pre)| := by ring
    _ ≤ |s.reading next - s.readout (s.run pre)| + |s.readout (s.run pre)| := abs_add_le _ _
    _ ≤ B + err := by
      have hp' : |s.reading next - s.readout (s.run pre)| ≤ err := by
        rw [abs_sub_comm]; exact hp
      linarith [hp', hr]

/-! ## Erreichbarkeit als notwendige Bedingung -/

/-- **G2 ⇒ das System erreicht einen Zustand, der vom Anfangszustand abweicht.**

Gedächtnis setzt nicht nur einen veränderten Kanalwert voraus, sondern einen
*tatsächlich erreichten* veränderten Zustand. Formal: es gibt einen erreichten
Zustand `st ≠ initial` mit einem vom Anfang abweichenden Kanalwert. -/
theorem G2_requires_reachable_change {s : System Obs} {d : ℝ} (h : G2 s d) :
    ∃ st, s.Reachable st ∧ st ≠ s.initial ∧ ∃ k, s.memory st k ≠ s.memory s.initial k := by
  obtain ⟨hgap, ⟨w⟩⟩ := h
  refine ⟨s.run w.env, s.reachable_run w.env, ?_, w.k, ?_⟩
  · intro heq
    have hcontra := w.changed
    rw [heq] at hcontra
    simp at hcontra
    linarith
  · intro hk
    have hcontra := w.changed
    rw [hk] at hcontra
    simp at hcontra
    linarith

/-! ## Lokalität -/

/-- **Lokalität schließt Kanalkreuzrede aus.**

Zwei Zustände, die für den Kanal `k` in den *lokalen* Größen übereinstimmen
(präsynaptische Aktivität, postsynaptische Aktivität, eigenes Gewicht),
erhalten nach einem Schritt denselben Wert auf diesem Kanal.

Damit ist formal ausgeschlossen, dass die Aktualisierung eines Kanals von den
Gedächtnisinhalten *anderer* Kanäle abhängt — und erst recht von einer globalen
Größe. Das ist die mathematische Fassung der Rahmenbedingung
„ausschließlich lokal verfügbare Informationen" (SPEC §4). -/
theorem Locality_no_cross_talk {s : System Obs} {pre post f}
    (h : Locality s pre post f) (st₁ st₂ : s.State) (o : Obs) (k : Channel)
    (hpre : pre st₁ o k = pre st₂ o k)
    (hpost : post st₁ o = post st₂ o)
    (hw : s.memory st₁ k = s.memory st₂ k) :
    s.memory (s.advance st₁ o) k = s.memory (s.advance st₂ o) k := by
  calc s.memory (s.advance st₁ o) k
      = s.memory st₁ k + f (pre st₁ o k) (post st₁ o) (s.memory st₁ k) := by
        linarith [h st₁ o k]
    _ = s.memory st₂ k + f (pre st₂ o k) (post st₂ o) (s.memory st₂ k) := by
        rw [hpre, hpost, hw]
    _ = s.memory (s.advance st₂ o) k := by
        linarith [h st₂ o k]

/-- **Lokalität bestimmt die Aktualisierung eines Kanals vollständig.**

Die Änderung des Kanalwerts ist eine Funktion der drei lokalen Größen. Damit ist
der Lernpfad eines Kanals eine *geschlossene* Abbildung auf lokale Daten — ein
globaler Fehler oder ein Label kann ihn nicht beeinflussen, weil es in keinem
der drei Argumente vorkommt. -/
theorem Locality_update_determined {s : System Obs} {pre post f}
    (h : Locality s pre post f) (st : s.State) (o : Obs) (k : Channel) :
    s.memory (s.advance st o) k - s.memory st k
      = f (pre st o k) (post st o) (s.memory st k) :=
  h st o k

/-! ## Unmöglichkeitsaussagen -/

/-- **Eine konstante Antwort kann keine Repräsentation tragen.**

Ist `respond` über alle Zustände und Reize konstant, so gibt es keine zwei
Reize, deren Repräsentationen sich unterscheiden. G1 ist damit unmöglich.

*Relevanz:* Das schließt die entartete Lösung „eine feste Antwort" aus, ohne
irgendetwas über die konkrete Architektur zu voraussetzen. -/
theorem constant_response_no_G1 {s : System Obs} {c : ℝ}
    (h : ∀ st o, s.respond st o = c) {gap : ℝ} (hgap : 0 < gap) : ¬ G1 s gap := by
  rintro ⟨_, ⟨a, b, hab, ⟨st, _, hsep⟩⟩⟩
  have h₁ : s.respond st a = c := h st a
  have h₂ : s.respond st b = c := h st b
  rw [h₁, h₂] at hsep
  simp at hsep
  linarith

/-- **Ein eingefrorenes Gedächtnis ist kein Gedächtnis.**

Bleibt der Gedächtnisinhalt über alle Zustände unverändert, so kann G2 nicht
gelten: es gibt keine erfahrungsabhängige Zustandsänderung.

*Relevanz:* Diese Aussage macht den *Mindestinhalt* von G2 explizit — nicht
„irgendein Zustand ist erreichbar", sondern „ein Kanal hat sich verändert". -/
theorem frozen_memory_no_G2 {s : System Obs}
    (hf : ∀ st k, s.memory st k = s.memory s.initial k)
    {d : ℝ} (hd : 0 < d) : ¬ G2 s d := by
  rintro ⟨_, ⟨w⟩⟩
  have hcontra := w.changed
  rw [hf (s.run w.env) w.k, hf s.initial w.k] at hcontra
  simp at hcontra
  linarith

end Research
