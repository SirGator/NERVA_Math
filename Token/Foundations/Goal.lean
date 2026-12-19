/-
# NERVA Token — Zieldefinition des fertigen Modells

Die Zieldefinition legt fest, was das fertige Modell **ist**, und lässt offen, wie
es gebaut wird. Diese Datei formalisiert die festen Eigenschaften als
Modellvertrag:

  Kontextfenster → Kontextverarbeitung → festes NERVA-Netzwerk →
  Token-Wahrscheinlichkeiten → nächstes Token

Das Gedächtnis ist damit **keine eigene neuronale Region**: das Kurzzeitgedächtnis
ist der Token-Kontext, das Langzeitwissen liegt in den trainierten Parametern.

Zentrale Sätze:

* `steps_le` — die interne Berechnung eines Tokens ist garantiert begrenzt, in
  jedem Abbruchmodus.
* `steps_le_size` — diese Schranke ist `K` aus `M(N, L, d, K, C, V)`.
* `generate_append`, `generate_length` — Generierung ist autoregressiv: sie hängt
  nur Tokens an den Kontext an und schreibt ihn nie um.
* `generate_zero` — ohne Aufruf entsteht kein Token: es gibt keine autonome
  Aktivität.
* `stateAfter_withLearning`, `stateAfter_withDevelopment`, `next_withLearning`,
  `next_withDevelopment`, `generate_withLearning`, `generate_withDevelopment` —
  Lernen und strukturelle Entwicklung wirken nicht während der Generierung:
  Gewichte und Struktur sind während der Inferenz fest, es gibt kein
  kontinuierliches Lernen.
* `stateAfter` startet immer bei `initial` — es gibt kein Gedächtnis über
  Sequenzen hinweg.

Was hier **nicht** festgelegt wird: die Kontextverarbeitung (`encode` ist eine
beliebige Funktion des Fensters), die Verbindungsdichte, die Abbruchregel und die
Ableitung der übrigen Einstellungen aus den Grundvariablen.
-/
import Mathlib
import Token.Foundations.MetaModel
import Token.Scaling.ModelSize

namespace NERVA.Token

noncomputable section

/-- Ein fertiges NERVA-Token-Modell: Kontextfenster → Verteilung über das Vokabular. -/
structure TokenModel (Neuron Input Token : Type) where
  /-- Die Grundvariablen `M(N, L, d, K, C, V)`. -/
  size : ModelSize
  /-- Kontextverarbeitung: das Tokenfenster wird zur Eingabe des Backbones. -/
  encode : List Token → Input
  /-- Das feste NERVA-Netzwerk: Parameter, Topologie und hartes Schrittlimit. -/
  backbone : MetaModel Neuron Input
  /-- Startzustand jedes Laufs — unabhängig von früheren Sequenzen. -/
  initial : Neuron → ℝ
  /-- Abbruchregel der internen Schleife; das harte Limit bleibt in jedem Modus aktiv. -/
  keepGoing : RunState Neuron → Bool
  /-- Ausgabe: der Zustand wird zu Logits über das Vokabular. -/
  head : (Neuron → ℝ) → Token → ℝ
  /-- Auswahl des nächsten Tokens aus den Logits. -/
  select : (Token → ℝ) → Token

/-- Zustand des Backbones nach der Verarbeitung eines Kontextfensters. -/
def TokenModel.stateAfter {Neuron Input Token : Type} (m : TokenModel Neuron Input Token)
    (ctx : List Token) : Neuron → ℝ :=
  (m.backbone.run (m.encode ctx) m.keepGoing m.initial).state.2

/-- Logits über das Vokabular für das nächste Token. -/
def TokenModel.logits {Neuron Input Token : Type} (m : TokenModel Neuron Input Token)
    (ctx : List Token) : Token → ℝ :=
  m.head (m.stateAfter ctx)

/-- Das nächste Token: der autoregressive Schritt. -/
def TokenModel.next {Neuron Input Token : Type} (m : TokenModel Neuron Input Token)
    (ctx : List Token) : Token :=
  m.select (m.logits ctx)

/-- Autoregressive Generierung: `n` weitere Tokens, jeweils aus dem verlängerten
Kontext. -/
def TokenModel.generate {Neuron Input Token : Type} (m : TokenModel Neuron Input Token) :
    ℕ → List Token → List Token
  | 0, ctx => ctx
  | n + 1, ctx => m.generate n (ctx ++ [m.next ctx])

/-- Ersetzt den Lernmechanismus des Backbones. -/
def TokenModel.withLearning {Neuron Input Token : Type} (m : TokenModel Neuron Input Token)
    (l : (Neuron → Neuron → Weight) → (Neuron → Neuron → Weight)) :
    TokenModel Neuron Input Token :=
  { m with backbone := m.backbone.withLearning l }

/-- Ersetzt die strukturelle Entwicklung des Backbones. -/
def TokenModel.withDevelopment {Neuron Input Token : Type} (m : TokenModel Neuron Input Token)
    (d : (Neuron → Finset Neuron) → (Neuron → Finset Neuron)) :
    TokenModel Neuron Input Token :=
  { m with backbone := m.backbone.withDevelopment d }

/-- **Garantiert begrenzte interne Berechnung.** Kein Token kostet mehr Schritte als
das harte Limit — unabhängig von der Abbruchregel. -/
theorem TokenModel.steps_le {Neuron Input Token : Type} (m : TokenModel Neuron Input Token)
    (ctx : List Token) :
    (m.backbone.run (m.encode ctx) m.keepGoing m.initial).steps ≤ m.backbone.halting :=
  MetaModel.run_steps_le m.backbone (m.encode ctx) m.keepGoing m.initial

/-- Die Schranke ist `K` aus den Grundvariablen. -/
theorem TokenModel.steps_le_size {Neuron Input Token : Type} (m : TokenModel Neuron Input Token)
    (ctx : List Token) (hK : m.backbone.halting = m.size.steps) :
    (m.backbone.run (m.encode ctx) m.keepGoing m.initial).steps ≤ m.size.steps := by
  rw [← hK]
  exact m.steps_le ctx

/-- **Autoregressivität.** Generierung hängt nur Tokens an den Kontext an und
schreibt ihn nie um. -/
theorem TokenModel.generate_append {Neuron Input Token : Type}
    (m : TokenModel Neuron Input Token) (n : ℕ) (ctx : List Token) :
    ∃ tail : List Token, m.generate n ctx = ctx ++ tail ∧ tail.length = n := by
  induction n generalizing ctx with
  | zero => exact ⟨[], by simp [TokenModel.generate], rfl⟩
  | succ n ih =>
    obtain ⟨tail, htail, hlen⟩ := ih (ctx ++ [m.next ctx])
    refine ⟨m.next ctx :: tail, ?_, ?_⟩
    · simp [TokenModel.generate, htail]
    · simp [hlen]

/-- `n` generierte Tokens ergeben genau `n` Tokens über dem Kontext. -/
theorem TokenModel.generate_length {Neuron Input Token : Type}
    (m : TokenModel Neuron Input Token) (n : ℕ) (ctx : List Token) :
    (m.generate n ctx).length = ctx.length + n := by
  obtain ⟨tail, htail, hlen⟩ := m.generate_append n ctx
  rw [htail, List.length_append, hlen]

/-- **Keine autonome Aktivität.** Ohne Aufruf entsteht kein Token. -/
theorem TokenModel.generate_zero {Neuron Input Token : Type}
    (m : TokenModel Neuron Input Token) (ctx : List Token) :
    m.generate 0 ctx = ctx := rfl

/-- **Gewichte während der Inferenz fest.** Der Lernmechanismus wirkt nicht
innerhalb eines Laufs. -/
theorem TokenModel.stateAfter_withLearning {Neuron Input Token : Type}
    (m : TokenModel Neuron Input Token)
    (l : (Neuron → Neuron → Weight) → (Neuron → Neuron → Weight)) (ctx : List Token) :
    (m.withLearning l).stateAfter ctx = m.stateAfter ctx := by
  have hstep : (m.backbone.withLearning l).runStep (m.encode ctx)
      = m.backbone.runStep (m.encode ctx) := by
    funext p
    cases p with
    | mk k s => simp [MetaModel.runStep, MetaModel.step_withLearning]
  have hrun : (m.backbone.withLearning l).run (m.encode ctx) m.keepGoing m.initial
      = m.backbone.run (m.encode ctx) m.keepGoing m.initial := by
    unfold MetaModel.run
    rw [execute_congr _ hstep]
    rfl
  unfold TokenModel.stateAfter TokenModel.withLearning
  rw [hrun]

/-- **Struktur während der Inferenz fest.** Die strukturelle Entwicklung wirkt
nicht innerhalb eines Laufs. -/
theorem TokenModel.stateAfter_withDevelopment {Neuron Input Token : Type}
    (m : TokenModel Neuron Input Token)
    (d : (Neuron → Finset Neuron) → (Neuron → Finset Neuron)) (ctx : List Token) :
    (m.withDevelopment d).stateAfter ctx = m.stateAfter ctx := by
  have hstep : (m.backbone.withDevelopment d).runStep (m.encode ctx)
      = m.backbone.runStep (m.encode ctx) := by
    funext p
    cases p with
    | mk k s => simp [MetaModel.runStep, MetaModel.step_withDevelopment]
  have hrun : (m.backbone.withDevelopment d).run (m.encode ctx) m.keepGoing m.initial
      = m.backbone.run (m.encode ctx) m.keepGoing m.initial := by
    unfold MetaModel.run
    rw [execute_congr _ hstep]
    rfl
  unfold TokenModel.stateAfter TokenModel.withDevelopment
  rw [hrun]

/-- Das nächste Token hängt nicht vom Lernmechanismus ab. -/
theorem TokenModel.next_withLearning {Neuron Input Token : Type}
    (m : TokenModel Neuron Input Token)
    (l : (Neuron → Neuron → Weight) → (Neuron → Neuron → Weight)) (ctx : List Token) :
    (m.withLearning l).next ctx = m.next ctx := by
  calc (m.withLearning l).next ctx
      = (m.withLearning l).select
          ((m.withLearning l).head ((m.withLearning l).stateAfter ctx)) := rfl
    _ = (m.withLearning l).select ((m.withLearning l).head (m.stateAfter ctx)) := by
        rw [TokenModel.stateAfter_withLearning]
    _ = m.select (m.head (m.stateAfter ctx)) := rfl
    _ = m.next ctx := rfl

/-- Das nächste Token hängt nicht von der strukturellen Entwicklung ab. -/
theorem TokenModel.next_withDevelopment {Neuron Input Token : Type}
    (m : TokenModel Neuron Input Token)
    (d : (Neuron → Finset Neuron) → (Neuron → Finset Neuron)) (ctx : List Token) :
    (m.withDevelopment d).next ctx = m.next ctx := by
  calc (m.withDevelopment d).next ctx
      = (m.withDevelopment d).select
          ((m.withDevelopment d).head ((m.withDevelopment d).stateAfter ctx)) := rfl
    _ = (m.withDevelopment d).select ((m.withDevelopment d).head (m.stateAfter ctx)) := by
        rw [TokenModel.stateAfter_withDevelopment]
    _ = m.select (m.head (m.stateAfter ctx)) := rfl
    _ = m.next ctx := rfl

/-- **Kein kontinuierliches Lernen.** Die Generierung ist invariant gegen den
Lernmechanismus. -/
theorem TokenModel.generate_withLearning {Neuron Input Token : Type}
    (m : TokenModel Neuron Input Token)
    (l : (Neuron → Neuron → Weight) → (Neuron → Neuron → Weight)) (n : ℕ)
    (ctx : List Token) :
    (m.withLearning l).generate n ctx = m.generate n ctx := by
  induction n generalizing ctx with
  | zero => rfl
  | succ n ih => simp only [TokenModel.generate, TokenModel.next_withLearning, ih]

/-- **Kein kontinuierliches Lernen.** Die Generierung ist invariant gegen die
strukturelle Entwicklung. -/
theorem TokenModel.generate_withDevelopment {Neuron Input Token : Type}
    (m : TokenModel Neuron Input Token)
    (d : (Neuron → Finset Neuron) → (Neuron → Finset Neuron)) (n : ℕ)
    (ctx : List Token) :
    (m.withDevelopment d).generate n ctx = m.generate n ctx := by
  induction n generalizing ctx with
  | zero => rfl
  | succ n ih => simp only [TokenModel.generate, TokenModel.next_withDevelopment, ih]

end
end NERVA.Token
