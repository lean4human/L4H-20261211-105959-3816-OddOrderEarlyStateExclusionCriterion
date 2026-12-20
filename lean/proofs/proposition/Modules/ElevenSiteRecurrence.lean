import ElevenSiteSign

namespace ElevenSite

/-- The squares of the five couplings on the left half of the chain. -/
def couplingSq (i : Fin 5) : ℚ :=
  ![189/2,3509/42,1690/231,1701/11,55/2] i

def continuant (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => x
  | n+2 => x * continuant x (n+1) -
      (if h : n < 5 then couplingSq ⟨n,h⟩ else 0) * continuant x n

/-- Reflection-odd sector and reflection-even sector polynomials. In the
latter, the final coupling squared doubles at the fixed middle site. -/
theorem reflection_sector_continuants (x : ℚ) :
    continuant x 5=x*(x^2-12^2)*(x^2-14^2) ∧
    x*continuant x 5-2*couplingSq 4*continuant x 4 =
      (x^2-1)*(x^2-13^2)*(x^2-15^2) := by
  constructor <;> norm_num [continuant,couplingSq] <;> ring

theorem couplingSq_positive (i : Fin 5) : 0 < couplingSq i := by
  fin_cases i <;> norm_num [couplingSq]


end ElevenSite
