import FrozenReturnBridge
import ElevenSiteRecurrence

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ElevenSite

def modelSpectrum : Fin 11 → ℤ := ![-15,-14,-13,-12,-1,0,1,12,13,14,15]

theorem modelSpectrum_neg (i : Fin 11) :
    modelSpectrum i.rev = -modelSpectrum i := by
  fin_cases i <;> decide

theorem modelSpectrum_positive_ge_one (i : Fin 11) (hi : 0 < modelSpectrum i) :
    1 ≤ modelSpectrum i := by omega

def Transfers (J : Matrix (Fin 11) (Fin 11) ℂ) (t : ℝ) : Prop :=
  ∃ phase : ℝ, ∀ i : Fin 11,
    NormedSpace.exp (t • ((-Complex.I) • J)) i 0 =
      if i = Fin.last 10 then Complex.exp (Complex.I * (phase : ℂ)) else 0

end ElevenSite
