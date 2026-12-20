module
public import Witsenhausen.ConvolutionDigit
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution

def srcAt (i : ℕ) := IntegerMix.scaled i (SourcePack.extract i)
def decAt (i : ℕ) := IntegerMix.decoderAt (7+i)

def poly (i r : ℕ) :=
  fastCode (fun l => if l < 60 then ((Nat.factorial 400/l.factorial:ℕ):ℤ) *
    srcAt i (l+(2-r)) else 0) 400 *
  fastCode (fun m => ((Nat.factorial 400/m.factorial:ℕ):ℤ)*decAt i r m) 400

def combined (i : ℕ) := poly i 0 - 2 * poly i 1 + poly i 2

def coefficient (x : ℤ) (n : ℕ) :=
  ((2*n).factorial:ℤ)*lookup x (2*n) / (Nat.factorial 400:ℤ)^2

def accumulate (x : ℤ) : ℕ → ℤ
  | 0 => coefficient x 0
  | n+1 => 2*((n:ℤ)+1)*accumulate x n + (-1)^(n+1)*coefficient x (n+1)

def rowCheck (i : ℕ) :=
  decide (398942280401433 * accumulate (correct (combined i)) 200 * 10^22 ≤
    IntegerMix.goal i * IntegerMix.divisor i)

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution
