import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! H103. Structural upper bounds by expanding the set of sources of a
fixed target. An edge from 11*i+2 into i traverses the affine permutation
in reverse on the seven sizes (see Research.AffineRing.inverse). We need only
this input and i±1, so the bound even works without the other affine input.
No assumption about transmission, synaptic strength or learning. -/
namespace Research.AffineDepth

variable {N : ℕ}

/-- A directed route into a fixed target, indexed by source and exact hop count. -/
inductive Route (target : ZMod N) : ZMod N → ℕ → Prop
  | stop : Route target target 0
  | left {i : ZMod N} {n : ℕ} (p : Route target i n) : Route target (i - 1) (n+1)
  | right {i : ZMod N} {n : ℕ} (p : Route target i n) : Route target (i + 1) (n+1)
  | affine {i : ZMod N} {n : ℕ} (p : Route target i n) : Route target (11*i + 2) (n+1)

def Within (src dst : ZMod N) (b : ℕ) := ∃ n ≤ b, Route dst src n

private theorem shifts {x t : ZMod N} {b : ℕ} (h : Within x t b) (d : ℕ) :
    Within (x + (d : ZMod N)) t (b+d) ∧ Within (x - (d : ZMod N)) t (b+d) := by
  induction d with
  | zero => simpa using And.intro h h
  | succ d ih =>
    obtain ⟨⟨u,hu,pu⟩,⟨v,hv,pv⟩⟩ := ih
    rw [Nat.cast_succ, ← add_assoc, ← sub_sub]
    exact ⟨⟨u+1, by omega, .right pu⟩, ⟨v+1, by omega, .left pv⟩⟩

private theorem interval {x t : ZMod N} {b : ℕ} (h : Within x t b)
    (m r : ℕ) (hr : r < 2*m+1) : Within (x - (m : ZMod N) + (r : ZMod N)) t (b+m) := by
  by_cases q : m ≤ r
  · obtain ⟨n,hn,p⟩ := (shifts h (r-m)).1
    rw [Nat.cast_sub q, show x + ((r : ZMod N)-m) = x-m+r by ring] at p
    exact ⟨n, by omega, p⟩
  · obtain ⟨n,hn,p⟩ := (shifts h (m-r)).2
    rw [Nat.cast_sub (by omega : r ≤ m), show x - ((m : ZMod N)-r) = x-m+r by ring] at p
    exact ⟨n, by omega, p⟩

/-- Left endpoint of the covered interval, with wraparound modulo N. -/
def base (t : ZMod N) (m : ℕ) : ℕ → ZMod N
  | 0 => t - m
  | k+1 => 11 * base t m k + 2 - 5

/-- One affine step followed by shifts of at most five in either direction
fills the gaps between consecutive images. Each round thus multiplies
the length of the interval by eleven at a cost of at most six hops. -/
theorem cover (t : ZMod N) (m k r : ℕ) (hr : r < (2*m+1)*11^k) :
    Within (base t m k + (r : ZMod N)) t (m+6*k) := by
  induction k generalizing r with
  | zero =>
    have s : Within t t 0 := ⟨0, le_rfl, .stop⟩
    simpa [base] using interval s m r (by simpa using hr)
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hr
    obtain ⟨n,hn,p⟩ := ih (r/11) (by omega)
    have lifted : Within (11*(base t m k + ((r/11 : ℕ) : ZMod N))+2) t (m+6*k+1) :=
      ⟨n+1, by omega, .affine p⟩
    have finish := interval lifted 5 (r%11) (by omega)
    have eq := congrArg (fun z : ℕ => (z : ZMod N)) (Nat.mod_add_div r 11)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at eq
    have same : 11*(base t m k + ((r/11 : ℕ) : ZMod N)) + 2 - ↑(5 : ℕ) + ((r%11 : ℕ) : ZMod N) =
        base t m (k+1) + r := by
      rw [base, ← eq]
      ring
    rw [same, show m+6*k+1+5 = m+6*(k+1) by omega] at finish
    exact finish

theorem directed [NeZero N] (m k : ℕ) (enough : N ≤ (2*m+1)*11^k) (src dst : ZMod N) :
    Within src dst (m+6*k) := by
  simpa [ZMod.natCast_zmod_val] using
    cover dst m k (src-base dst m k).val (lt_of_lt_of_le (ZMod.val_lt _) enough)

/-- Seven bounds, each including the last contact from core to motor. -/
def schedule (n b : ℕ) : Prop :=
  (n = 100000 ∧ b = 28) ∨ (n = 1000000 ∧ b = 34) ∨ (n = 5000000 ∧ b = 38) ∨
  (n = 10000000 ∧ b = 40) ∨ (n = 25000000 ∧ b = 44) ∨ (n = 50000000 ∧ b = 44) ∨
  (n = 100000000 ∧ b = 46)

theorem sizes {b : ℕ} (s : schedule N b) :
    ∃ m k : ℕ, N ≤ (2*m+1)*11^k ∧ m + 6*k + 1 = b := by
  rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨3, 4, by decide +kernel⟩
  · exact ⟨3, 5, by decide +kernel⟩
  · exact ⟨1, 6, by decide +kernel⟩
  · exact ⟨3, 6, by decide +kernel⟩
  · exact ⟨1, 7, by decide +kernel⟩
  · exact ⟨1, 7, by decide +kernel⟩
  · exact ⟨3, 7, by decide +kernel⟩

/-- For any motor with a core input, every core cell has a directed
route to that motor within the stated bound. This counts edges only. -/
theorem to_motor [NeZero N] {b : ℕ} (s : schedule N b)
    (afferent : ZMod N → Prop) (connected : ∃ t, afferent t) (src : ZMod N) :
    ∃ t, afferent t ∧ ∃ n, Route t src n ∧ n+1 ≤ b := by
  obtain ⟨m,k,enough,eq⟩ := sizes s
  obtain ⟨t,ht⟩ := connected
  obtain ⟨n,hn,p⟩ := directed m k enough src t
  exact ⟨t, ht, n, p, by omega⟩

/-- Source formula from motor_sources for the two keys and 64 contacts. -/
def index (n : ℕ) (key : Fin 2) (j : Fin 64) : ℕ :=
  let center := (2*j.val+1) * (n / (2*64))
  center - center % 5 + 1 + key.val

theorem in_range {b : ℕ} (s : schedule N b) (key : Fin 2) (j : Fin 64) :
    index N key j < N := by
  have large : 100000 ≤ N := by unfold schedule at s; omega
  have h := Nat.mul_le_mul_right (N / (2*64)) (show 2*j.val+1 ≤ 127 by omega)
  simp only [index]
  omega

/-- Each of the 64 actual inputs on either motor can be used as the last hop. -/
theorem both_motors [NeZero N] {b : ℕ} (s : schedule N b) (src : ZMod N)
    (key : Fin 2) (j : Fin 64) :
    ∃ t : ZMod N, t.val = index N key j ∧ ∃ n, Route t src n ∧ n+1 ≤ b := by
  apply to_motor s (fun t => t.val = index N key j) _ src
  exact ⟨↑(index N key j), by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (in_range s key j)]⟩

end Research.AffineDepth
