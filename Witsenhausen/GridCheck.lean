module
public import Witsenhausen.FastBenchmark
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Grid

abbrev Samples := List FixedMass

def check (f : ℕ → FixedMass) (start : ℕ) : Samples → Bool
  | [] => true
  | p :: ps => (p.1 == (f start).1 && p.2 == (f start).2) && check f (start+1) ps

theorem lookup {f : ℕ → FixedMass} {s : ℕ} {ps : Samples}
    (h : check f s ps = true) (n : ℕ) :
    ps[n]?.getD (f (s+n)) = f (s+n) := by
  induction ps generalizing s n with
  | nil => simp
  | cons p ps ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    cases n with
    | zero => simpa using Prod.ext h.1.1 h.1.2
    | succ n =>
      rw [show s+n.succ = s+1+n by omega]
      simpa using ih h.2 n

def source (v : ℕ) := run (v^2 * 203^2) (6400^2 * 50) 56

def block (f : ℕ → FixedMass) (s : ℕ) (ps : Samples) (g : ℕ → FixedMass) (v : ℕ) :=
  if s ≤ v ∧ v < s + ps.length then ps[v-s]?.getD (f v) else g v

theorem block_eq {f : ℕ → FixedMass} {s : ℕ} {ps : Samples}
    (h : check f s ps = true) : block f s ps f = f := by
  funext v
  unfold block
  split
  · rename_i he
    simpa [Nat.add_sub_of_le he.1] using lookup h (v-s)
  · rfl

end Witsenhausen.ChainCertificate.Rational.Fixed.Grid
