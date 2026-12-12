import Std

/-!
H165. C und M enthalten jeweils den vollständigen Zustand einschließlich
Uhren und möglicher Zufallszustände. Die feste Folge X kann eine erste
eigene Tastenkopie enthalten. Gesperrte Vorschläge erzeugen keine neue
Kopie und ändern keine Bilder. Das Signal A enthält alle vom Motor- und
Kontextteil benötigten Daten, bei Bedarf auch das Bild selbst.
Dies sind Voraussetzungen an ein Modell. Die Vollständigkeit eines
bestimmten Archivs muss davon unabhängig geprüft werden.
-/
namespace Research.PassiveMotor

variable {C X A M K M₀ K₀ : Type}

abbrev Kern (C X A : Type) := C → X → C × A
abbrev Regel (M A K : Type) := M → A → M × Option K
abbrev Verlauf (M K : Type) := M × List (M × Option K)

/-- Der Kern erhält keinen veränderlichen Teil des Motorzustands. -/
def aufnahme (kern : Kern C X A) (c : C) : List X → C × List A
  | [] => (c, [])
  | x :: xs =>
    let (c', a) := kern c x
    let (ende, spur) := aufnahme kern c' xs
    (ende, a :: spur)

/-- Getrennter Nachlauf mit sämtlichen Zwischenzuständen und Vorschlägen. -/
def nachlauf (motor : Regel M A K) (m : M) : List A → Verlauf M K
  | [] => (m, [])
  | a :: as =>
    let schritt := motor m a
    let (ende, spur) := nachlauf motor schritt.1 as
    (ende, schritt :: spur)

/-- Im gemeinsamen Lauf wirkt jedes neue Kernsignal sofort auf M. -/
def gemeinsam (kern : Kern C X A) (motor : Regel M A K) (c : C) (m : M) :
    List X → C × List A × Verlauf M K
  | [] => (c, [], m, [])
  | x :: xs =>
    let (c', a) := kern c x
    let schritt := motor m a
    let (ende, signale, ziel, spur) := gemeinsam kern motor c' schritt.1 xs
    (ende, a :: signale, ziel, schritt :: spur)

theorem zerlegung (kern : Kern C X A) (motor : Regel M A K) (c : C) (m : M) (xs : List X) :
    gemeinsam kern motor c m xs =
      ((aufnahme kern c xs).1, (aufnahme kern c xs).2,
        nachlauf motor m (aufnahme kern c xs).2) := by
  induction xs generalizing c m with
  | nil => rfl
  | cons x xs ih =>
    simp only [gemeinsam, aufnahme, ih, nachlauf]

/-- Die aufzeichnende Regel darf einen anderen Zustandstyp und andere
Vorschläge haben. Verglichen wird die neue Regel mit sich selbst aus
demselben Anfang m, einmal gemeinsam und einmal auf den alten Signalen. -/
theorem austausch (kern : Kern C X A) (alt : Regel M₀ A K₀) (neu : Regel M A K)
    (c : C) (m₀ : M₀) (m : M) (xs : List X) :
    nachlauf neu m (gemeinsam kern alt c m₀ xs).2.1 =
      (gemeinsam kern neu c m xs).2.2 := by
  rw [zerlegung, zerlegung]

def wahl (v : Verlauf M K) := v.2.getLast?.bind Prod.snd

/-- xs sind die gesperrten Fenster. x ist das erste freie Fenster.
Sein Vorschlag einschließlich möglicher Stille ist noch vor jeder
Wirkung auf den nächsten Eingang festgelegt. -/
theorem erste_wahl (kern : Kern C X A) (alt : Regel M₀ A K₀) (neu : Regel M A K)
    (c : C) (m₀ : M₀) (m : M) (xs : List X) (x : X) :
    wahl (nachlauf neu m (gemeinsam kern alt c m₀ (xs ++ [x])).2.1) =
      wahl (gemeinsam kern neu c m (xs ++ [x])).2.2 :=
  congrArg wahl (austausch kern alt neu c m₀ m (xs ++ [x]))

/-- Gegenprobe nach Freigabe. Der Kern reicht ein Bit durch. Die alte
Regel sendet immer falsch, die neue das Gegenstück zum Eingang.
Als zweiter Eingang dient die erste gesendete Taste. Der Nachlauf
auf der alten Spur verfehlt damit bereits die zweite freie Wahl. -/
theorem rueckwirkung :
    let kern : Kern Unit Bool Bool := fun _ x => ((), x)
    let alt : Regel Unit Bool Bool := fun _ _ => ((), some false)
    let neu : Regel Unit Bool Bool := fun _ a => ((), some (!a))
    let folge := fun r : Regel Unit Bool Bool =>
      [false, (wahl (gemeinsam kern r () () [false]).2.2).getD false]
    let archiv := (gemeinsam kern alt () () (folge alt)).2.1
    folge alt = [false,false] ∧ folge neu = [false,true] ∧
    wahl (nachlauf neu () archiv) = some true ∧
    wahl (gemeinsam kern neu () () (folge neu)).2.2 = some false := by
  decide +kernel

end Research.PassiveMotor
