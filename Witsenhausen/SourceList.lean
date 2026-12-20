module
public import Witsenhausen.SourceLadder
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Ladder
open Effort (endpoint)

/-! Generate the 245 monomial values with a two-element state, then use
successive sliding windows of five values for the quartic recurrence.
The head of each layer is retained as the corresponding source moment. -/

def walk (u : ℕ) (h : ℤ) : ℕ → ℕ → ℤ → ℤ → List ℤ
  | 0,_,_,_ => []
  | n+1,k,a,b =>
    let c := (dS:ℤ)*((k+1)*a - (u^(k+1):ℕ)*h) +
      ((L/(k+403) * u^(k+403):ℕ):ℤ)
    a :: walk u h n (k+1) b c

theorem walk_spec (u : ℕ) (h : ℤ) (n k j : ℕ) (hj : j < n) :
    (walk u h n k (extend dS u h k) (extend dS u h (k+1)))[j]? =
      some (extend dS u h (k+j)) := by
  induction n generalizing k j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rw [walk]; rfl
    | succ j =>
      rw [walk,List.getElem?_cons_succ,show k+(j+1) = k+1+j by omega]
      exact ih (k+1) j (by omega)

def seeds (u : ℕ) :=
  let h := init dS u 0 200
  walk u h 245 0 (init dS u 1 200) (init dS u 2 200)

theorem seeds_spec (u j : ℕ) (hj : j < 245) :
    (seeds u)[j]? = some (ladder dS u j) := by
  have h := walk_spec u (init dS u 0 200) 245 0 j hj
  rw [Nat.zero_add j] at h
  exact h

def initial (i : ℕ) :=
  List.zipWith (· - ·) (seeds (endpoint (i+1))) (seeds (endpoint i))

def advance (i : ℕ) : List ℤ → List ℤ
  | a::b::c::d::e::rest =>
    (residualCoeff i 0*a + residualCoeff i 1*b + residualCoeff i 2*c +
      residualCoeff i 3*d + residualCoeff i 4*e) ::
        advance i (b::c::d::e::rest)
  | _ => []

theorem advance_spec (i : ℕ) (xs : List ℤ) (f : ℕ → ℤ) (k : ℕ)
    (h : ∀ j < 5, xs[k+j]? = some (f j)) :
    (advance i xs)[k]? = some (∑ j ∈ Finset.range 5, residualCoeff i j * f j) := by
  induction k generalizing xs with
  | zero =>
    have hs : 5 ≤ xs.length := by
      obtain ⟨hh,_⟩ := List.getElem?_eq_some_iff.mp (h 4 (by decide))
      omega
    rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,rest⟩⟩⟩⟩⟩ <;> simp at hs
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    simp at h0 h1 h2 h3 h4
    simp [advance,Finset.sum_range_succ,h0,h1,h2,h3,h4]
  | succ k ih =>
    have hs : 5 ≤ xs.length := by
      obtain ⟨hh,_⟩ := List.getElem?_eq_some_iff.mp (h 4 (by decide))
      omega
    rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,rest⟩⟩⟩⟩⟩ <;> simp at hs
    rw [advance,List.getElem?_cons_succ]
    apply ih
    intro j hj
    have he := h j hj
    rw [show k+1+j=k+j+1 by omega,List.getElem?_cons_succ] at he
    exact he

def outputs (i : ℕ) : ℕ → List ℤ → List ℤ
  | 0,_ => []
  | n+1,xs => xs.headD 0 :: outputs i n (advance i xs)

theorem outputs_spec (i n : ℕ) (l j : ℕ) (xs : List ℤ) (hj : j < n)
    (hl : l+j ≤ 61) (h : ∀ k, k+4*l ≤ 244 → xs[k]? = some (entry i l k)) :
    (outputs i n xs)[j]? = some (entry i (l+j) 0) := by
  induction n generalizing xs j l with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      have he := h 0 (by omega)
      rw [outputs,List.getElem?_cons_zero,Nat.add_zero]
      cases xs <;> simp at he ⊢
      exact he
    | succ j =>
      rw [outputs,List.getElem?_cons_succ,show l+(j+1)=l+1+j by omega]
      apply ih (l+1) j (advance i xs) (by omega) (by omega)
      intro k hk
      have he : entry i (l+1) k = ∑ p ∈ Finset.range 5,
          residualCoeff i p * entry i l (k+p) := by
        have ht : k < 245-4*(l+1) := by omega
        unfold entry
        rw [layer]
        simp [ht]
      rw [he]
      exact advance_spec i xs (fun p => entry i l (k+p)) k (fun p hp => h _ (by omega))

def fast (i : ℕ) : ℕ → ℤ :=
  let a := outputs i 62 (initial i)
  fun l => a[l]?.getD 0

theorem fast_eq (i l : ℕ) (hl : l < 62) : entry i l 0 = fast i l := by
  have h (k : ℕ) (hk : k+4*0 ≤ 244) : (initial i)[k]? = some (entry i 0 k) := by
    have hk' : k < 245 := by omega
    rw [initial,List.getElem?_zipWith,seeds_spec _ _ hk',seeds_spec _ _ hk']
    have ht : entry i 0 k = raw i k := by simp [entry,layer,hk']
    rw [ht]
    rfl
  have he := outputs_spec i 62 0 l (initial i) hl (by omega) h
  rw [Nat.zero_add l] at he
  unfold fast
  rw [he]
  rfl

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Ladder
