module
public import Witsenhausen.SourceBits
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.SourcePack
open Ladder IntegerMix

def stream : ℕ → List ℤ → ℤ → ℤ
  | 0,_,x => x
  | _+1,[],x => x
  | n+1,a::l,x => stream n l ((x <<< (36000:ℕ)) + a)

def flatten (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => Packed.code R f n

theorem flatten_step (f : ℕ → ℤ) (n : ℕ) :
    flatten f (n+1) = flatten f n * R + f n := by
  cases n <;> simp [flatten,Packed.code,add_comm]

theorem stream_eq (f : ℕ → ℤ) (k n : ℕ) (l : List ℤ)
    (h : ∀ j < n, l[j]? = some (f (k+j))) :
    stream n l (flatten f k) = flatten f (k+n) := by
  induction n generalizing k l with
  | zero => simp [stream]
  | succ n ih =>
    cases l with
    | nil => simpa using h 0 (by omega)
    | cons a l =>
      have he : a = f k := by simpa using h 0 (by omega)
      rw [stream,Int.shiftLeft_eq,he,← show R = (2:ℤ)^36000 from rfl,← flatten_step,
        ih,show k+1+n = k+(n+1) by omega]
      intro j hj
      have t := h (j+1) (by omega)
      rw [List.getElem?_cons_succ,show k+(j+1) = k+1+j by omega] at t
      exact t

def start (i : ℕ) := stream 245 (initial i) 0

theorem start_eq (i : ℕ) : start i = Packed.code R (raw i) 244 := by
  refine stream_eq (raw i) 0 245 (initial i) ?_
  intro j hj
  rw [initial,List.getElem?_zipWith,seeds_spec _ _ hj,seeds_spec _ _ hj,Nat.zero_add]
  rfl

def rolling (i : ℕ) : ℕ → ℤ
  | 0 => start i
  | n+1 => coeff i R * rolling i n % R^245

theorem rolling_eq (i n : ℕ) : rolling i n = packed R i n := by
  induction n with
  | zero => exact start_eq i
  | succ n ih => rw [rolling,ih,packed]

def fromStream (i : ℕ) := indexAt fun n => headDigit (rolling i n)

theorem fromStream_eq (i : ℕ) : fromStream i = extract i := by
  simp only [fromStream,extract,rolling_eq]

def streamCheck (i : ℕ) :=
  decide (combine (scaled i (fromStream i)) (singleAt (7+i)) * 10^22 ≤ goal i * IntegerMix.divisor i)

theorem streamCheck_eq (i : ℕ) (hi : i < 7) : checkPart i (goal i) = streamCheck i := by
  rw [streamCheck,fromStream_eq,compare_eq i hi]
  rfl

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.SourcePack
