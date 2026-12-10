import Research.Framework

/-! # Lokale Aktionszuordnung aus sichtbaren Bewegungsfolgen -/

namespace Research.PaddleMotor

inductive Port where
  | a | d
  deriving DecidableEq

inductive Direction where
  | left | right
  deriving DecidableEq

/-- Der Aktuator, einschließlich einer möglichen Vertauschung. -/
def motion (reversed : Bool) : Port → Direction
  | .a => if reversed then .right else .left
  | .d => if reversed then .left else .right

/-- Eine bereits beobachtete Wirkung von A bestimmt in diesem
bijektiven Zweikanalfall die geeignete Wahl. -/
def fromEffect (seenA desired : Direction) : Port :=
  if seenA = desired then .a else .d

theorem observed_effect_is_sufficient (reversed : Bool) (desired : Direction) :
    motion reversed (fromEffect (motion reversed .a) desired) = desired := by
  cases reversed <;> cases desired <;> rfl

/-- Dieselbe gelernte Aktion hat nach mechanischer Vertauschung
die Gegenrichtung, bis ein neuer Zusammenhang erworben wird. -/
theorem crossed_layout_moves_opposite (reversed : Bool) (desired : Direction) :
    motion (!reversed) (fromEffect (motion reversed .a) desired) ≠ desired := by
  cases reversed <;> cases desired <;> decide

/-- Das Bestätigungsfenster liegt strikt vor der lokalen Beobachtung. -/
def confirms (arrival observation window : ℤ) : Prop :=
  0 < observation - arrival ∧ observation - arrival < window

/-- Das echte sensorische Wirkungssignal liegt im Zeitfenster.
Eine um 1.200 Mikrosekunden verspätete Rückmeldung liegt danach. -/
theorem timed_effect_confirms :
    confirms 51120 51560 800 ∧ ¬confirms (51120 + 1200) 51560 800 := by
  unfold confirms
  omega

/-- Diskrete Darstellung der gekappten Depression nach ausschließlich
unbestätigten Ankünften eines alten Kandidaten. -/
def residual (weight step misses : ℕ) : ℕ :=
  (fun w : ℕ => w - step)^[misses] weight

theorem residual_after_misses (weight step misses : ℕ) :
    residual weight step misses = weight - misses * step := by
  induction misses with
  | zero => simp [residual]
  | succ misses ih =>
    rw [residual, Function.iterate_succ_apply']
    change residual weight step misses - step = weight - (misses + 1) * step
    rw [ih, Nat.add_mul, one_mul, Nat.sub_sub]

/-- Unter der verwendeten ganzzahligen Skalierung reicht die
16-malige unbestätigte Ankunft zum vollständigen Abbau. -/
theorem old_binding_expires_after_sixteen :
    residual 200 18 16 = 0 := by
  rw [residual_after_misses]

/-- Ein Motorpuls der Folge wird mit Versatz von höchstens 55 µs
der passenden späteren Bewegung zugeordnet. -/
theorem burst_pulse_in_its_frame {jitter step : ℤ}
    (early : -55 ≤ jitter) (late : jitter ≤ 55) :
    51000 + step * 50000 ≤ 100750 + step * 50000 + jitter ∧
      100750 + step * 50000 + jitter < 101000 + step * 50000 := by
  omega

end Research.PaddleMotor
