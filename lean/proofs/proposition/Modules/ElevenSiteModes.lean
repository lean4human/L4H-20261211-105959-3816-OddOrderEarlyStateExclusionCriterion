import ElevenSiteEigenData

open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace ElevenSite

noncomputable def rowScale (i : Fin 11) : ℝ :=
  Real.sqrt (scaleNumerator i / (1681214535:ℝ))

noncomputable def siteWeight (k : Fin 11) : ℝ :=
  weightNumerator k / (100352:ℝ)

theorem rowScale_pos (i : Fin 11) : 0 < rowScale i := by
  apply Real.sqrt_pos.mpr
  exact div_pos (by exact_mod_cast scaleNumerator_pos i) (by norm_num)

theorem siteWeight_pos (k : Fin 11) : 0 < siteWeight k :=
  div_pos (by exact_mod_cast weightNumerator_pos k) (by norm_num)

theorem rowScale_initial : rowScale 0=1 := by norm_num [rowScale,scaleNumerator]
theorem rowScale_final : rowScale (Fin.last 10)=1 := by norm_num [rowScale,scaleNumerator,Fin.last]

private theorem scaled_adjacent_upper (i : Fin 10) :
    Real.sqrt (fullCouplingSq i : ℝ) * rowScale i.succ =
      (upperCoeff i : ℝ) * rowScale i.castSucc := by
  have h₁ : (0:ℝ) ≤ (fullCouplingSq i : ℝ) := by exact_mod_cast (fullCouplingSq_pos i).le
  have h₂ : (0:ℝ) ≤ (upperCoeff i : ℝ) := by exact_mod_cast (upperCoeff_pos i).le
  have hq : (fullCouplingSq i : ℝ) * (scaleNumerator i.succ : ℝ) =
      (upperCoeff i : ℝ)^2 * (scaleNumerator i.castSucc : ℝ) := by exact_mod_cast gauge_upper i
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (rowScale_pos _).le)
    (mul_nonneg h₂ (rowScale_pos _).le)).mp
  rw [mul_pow,mul_pow,rowScale,rowScale,Real.sq_sqrt h₁,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), ← mul_div_assoc, ← mul_div_assoc,hq]

private theorem scaled_adjacent_lower (i : Fin 10) :
    Real.sqrt (fullCouplingSq i : ℝ) * rowScale i.castSucc =
      (lowerCoeff i : ℝ) * rowScale i.succ := by
  have h₁ : (0:ℝ) ≤ (fullCouplingSq i : ℝ) := by exact_mod_cast (fullCouplingSq_pos i).le
  have h₂ : (0:ℝ) ≤ (lowerCoeff i : ℝ) := by exact_mod_cast (lowerCoeff_pos i).le
  have hq : (fullCouplingSq i : ℝ) * (scaleNumerator i.castSucc : ℝ) =
      (lowerCoeff i : ℝ)^2 * (scaleNumerator i.succ : ℝ) := by exact_mod_cast gauge_lower i
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (rowScale_pos _).le)
    (mul_nonneg h₂ (rowScale_pos _).le)).mp
  rw [mul_pow,mul_pow,rowScale,rowScale,Real.sq_sqrt h₁,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), ← mul_div_assoc, ← mul_div_assoc,hq]

theorem physical_action_rowScale (i j : Fin 11) :
    physicalJacobi i j * (rowScale j : ℂ) =
      (rowScale i : ℂ) * ((rationalAction i j : ℚ):ℂ) := by
  by_cases h : i.val+1=j.val
  · let k : Fin 10 := ⟨i.val,by omega⟩
    have hi : k.castSucc=i := Fin.ext rfl
    have hj : k.succ=j := Fin.ext h
    have he := scaled_adjacent_upper k
    rw [hi,hj] at he
    unfold physicalJacobi rationalAction
    rw [dite_eq_left h,dite_eq_left h,mul_comm (rowScale i : ℂ)]
    exact_mod_cast he
  · by_cases h' : j.val+1=i.val
    · let k : Fin 10 := ⟨j.val,by omega⟩
      have hj : k.castSucc=j := Fin.ext rfl
      have hi : k.succ=i := Fin.ext h'
      have he := scaled_adjacent_lower k
      rw [hi,hj] at he
      unfold physicalJacobi rationalAction
      rw [dite_eq_right h,dite_eq_left h',dite_eq_right h,dite_eq_left h',mul_comm (rowScale i : ℂ)]
      exact_mod_cast he
    · simp [physicalJacobi,rationalAction,h,h']

/-- The normalized physical eigenvectors as columns of a real matrix. -/
noncomputable def modes : Matrix (Fin 11) (Fin 11) ℂ :=
  fun i k => ((rowScale i * (integerModes i k : ℝ) * Real.sqrt (siteWeight k) : ℝ) : ℂ)

theorem modes_eigen (k : Fin 11) :
    physicalJacobi *ᵥ (fun i => modes i k) =
      (modelSpectrum k : ℂ) • (fun i => modes i k) := by
  funext i
  have he := congrArg (fun z : ℚ => (z:ℂ)) (rationalAction_eigen i k)
  push_cast at he
  change (∑ j : Fin 11, physicalJacobi i j * modes j k) = (modelSpectrum k : ℂ)*modes i k
  calc
    _ = (rowScale i : ℂ) *
        (∑ j : Fin 11, (rationalAction i j : ℂ)*(integerModes j k : ℂ)) *
        (Real.sqrt (siteWeight k) : ℂ) := by
      rw [Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      unfold modes
      push_cast
      rw [← mul_assoc, ← mul_assoc,physical_action_rowScale]
      ring
    _ = _ := by rw [he]; unfold modes; push_cast; ring

theorem modes_initial (k : Fin 11) : modes 0 k = (Real.sqrt (siteWeight k):ℂ) := by
  simp [modes,rowScale_initial,integerModes_initial]

theorem modes_final (k : Fin 11) :
    modes (Fin.last 10) k = (if Even (modelSpectrum k) then (-1:ℂ) else 1) * modes 0 k := by
  rw [modes_initial]
  unfold modes
  rw [rowScale_final,integerModes_final]
  split <;> push_cast <;> ring

theorem modes_unit_normSq (k : Fin 11) : ∑ i, Complex.normSq (modes i k) = 1 := by
  have h := congrArg (fun z : ℤ => (z:ℝ)) (integerModes_col_norm k)
  push_cast at h
  have hx (i : Fin 11) :
      Complex.normSq (modes i k) =
        (((scaleNumerator i : ℝ) * (integerModes i k : ℝ)^2) * (weightNumerator k : ℝ)) /
          (1681214535 * 100352) := by
    unfold modes rowScale siteWeight
    rw [Complex.normSq_ofReal,← pow_two,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    ring
  simp_rw [hx]
  rw [← Finset.sum_div,← Finset.sum_mul,h]
  norm_num

theorem modes_initial_weight (k : Fin 11) : Complex.normSq (modes 0 k) = siteWeight k := by
  rw [modes_initial,Complex.normSq_ofReal,Real.mul_self_sqrt (siteWeight_pos k).le]


end ElevenSite
