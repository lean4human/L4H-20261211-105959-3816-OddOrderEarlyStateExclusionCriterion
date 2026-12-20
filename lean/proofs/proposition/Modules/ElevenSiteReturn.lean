import ElevenSiteTransfer

open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace ElevenSite

theorem physical_return_spectral (t : ℝ) :
    NormedSpace.exp (t • ((-Complex.I) • physicalJacobi)) 0 0 =
      ∑ k : Fin 11, (siteWeight k : ℂ) * modelPhase t k := by
  rw [physical_evolution,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,mul_right_comm,Complex.star_def,
    Complex.mul_conj,modes_initial_weight]

private theorem opposite_phases (t frequency : ℝ) :
    Complex.exp ((t:ℂ)*(-Complex.I)*(- (frequency:ℂ))) +
      Complex.exp ((t:ℂ)*(-Complex.I)*(frequency:ℂ)) = 2*(Real.cos (frequency*t):ℂ) := by
  rw [Complex.ofReal_cos]
  unfold Complex.cos
  push_cast
  have h₁ : (t:ℂ)*(-Complex.I)*(-(frequency:ℂ)) = (frequency:ℂ)*(t:ℂ)*Complex.I := by ring
  have h₂ : (t:ℂ)*(-Complex.I)*(frequency:ℂ) = -((frequency:ℂ)*(t:ℂ)*Complex.I) := by ring
  rw [h₁,h₂]
  ring

theorem physical_return_exact (t : ℝ) :
    NormedSpace.exp (t • ((-Complex.I) • physicalJacobi)) 0 0 =
      ((982527975/4:ℝ):ℂ) * (returnNumerator t : ℂ) := by
  rw [physical_return_spectral]
  have hpair₁ := opposite_phases t 1
  have hpair₁₂ := opposite_phases t 12
  have hpair₁₃ := opposite_phases t 13
  have hpair₁₄ := opposite_phases t 14
  have hpair₁₅ := opposite_phases t 15
  push_cast at hpair₁ hpair₁₂ hpair₁₃ hpair₁₄ hpair₁₅
  norm_num [Fin.sum_univ_succ,siteWeight,weightNumerator,modelPhase,modelSpectrum,
    returnNumerator,Complex.ofReal_add,Complex.ofReal_div]
  simp only [mul_neg,neg_mul,neg_neg,one_mul,mul_one] at hpair₁ hpair₁₂ hpair₁₃ hpair₁₄ hpair₁₅ ⊢
  linear_combination (norm := ring_nf)
    ((11745:ℂ)/100352)*hpair₁ + ((5684:ℂ)/100352)*hpair₁₂ +
    ((11484:ℂ)/100352)*hpair₁₃ + ((7920:ℂ)/100352)*hpair₁₄ +
    ((1859:ℂ)/100352)*hpair₁₅


end ElevenSite
