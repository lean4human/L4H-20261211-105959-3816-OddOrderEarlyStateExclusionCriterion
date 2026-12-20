import ElevenSiteUnitary

open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace ElevenSite

noncomputable def modelPhase (t : ℝ) (k : Fin 11) : ℂ :=
  Complex.exp ((t:ℂ)*(-Complex.I)*(modelSpectrum k:ℂ))

theorem physical_evolution (t : ℝ) :
    NormedSpace.exp (t • ((-Complex.I) • physicalJacobi)) =
      modes * diagonal (modelPhase t) * modesᴴ := by
  have hInv : modes⁻¹ = modesᴴ := Matrix.inv_eq_left_inv modes_orthonormal
  have hUnit : IsUnit modes := ⟨⟨modes,modesᴴ,modes_mul_adjoint,modes_orthonormal⟩,rfl⟩
  conv_lhs => rw [physical_model_diagonalization]
  change NormedSpace.exp ((t:ℂ) • ((-Complex.I) •
    (modes * diagonal (fun k => (modelSpectrum k:ℂ)) * modesᴴ))) = _
  rw [smul_smul, ← smul_mul_assoc, ← mul_smul_comm,← diagonal_smul,← hInv,
    Matrix.exp_conj _ _ hUnit,hInv,Matrix.exp_diagonal]
  simp only [← Complex.exp_eq_exp_ℂ,Pi.exp_def,Pi.smul_apply,smul_eq_mul]
  rfl

private theorem phase_pi (k : Fin 11) :
    modelPhase Real.pi k = if Even (modelSpectrum k) then 1 else -1 := by
  unfold modelPhase
  rw [show (Real.pi:ℂ)*(-Complex.I)*(modelSpectrum k:ℂ) =
    (modelSpectrum k:ℂ)*(-((Real.pi:ℂ)*Complex.I)) by ring,
    Complex.exp_int_mul,Complex.exp_neg_pi_mul_I,neg_one_zpow_eq_ite]

private theorem mode_row_star (i k : Fin 11) : star (modes i k) = modes i k := by
  unfold modes
  simp

theorem physical_transfer_pi : Transfers physicalJacobi Real.pi := by
  refine ⟨Real.pi,fun i => ?_⟩
  rw [mul_comm Complex.I,Complex.exp_pi_mul_I,physical_evolution,Matrix.mul_apply]
  have he (k : Fin 11) : modelPhase Real.pi k * star (modes 0 k) =
      -star (modes (Fin.last 10) k) := by
    rw [mode_row_star,mode_row_star,phase_pi,modes_final]
    split <;> ring
  calc
    (∑ k : Fin 11, (modes * diagonal (modelPhase Real.pi)) i k * modesᴴ k 0) =
        -(modes*modesᴴ) i (Fin.last 10) := by
      rw [Matrix.mul_apply,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Matrix.conjTranspose_apply,mul_assoc,he,mul_neg]
    _ = _ := by
      rw [modes_mul_adjoint,Matrix.one_apply]
      split <;> simp_all

private theorem transfer_phase_at_mode (t φ : ℝ)
    (h : ∀ i : Fin 11, NormedSpace.exp (t • ((-Complex.I) • physicalJacobi)) i 0 =
      if i=Fin.last 10 then Complex.exp (Complex.I*(φ:ℂ)) else 0)
    (k : Fin 11) :
    modelPhase t k =
      Complex.exp (Complex.I*(φ:ℂ)) * (if Even (modelSpectrum k) then (-1:ℂ) else 1) := by
  have hc : (NormedSpace.exp (t • ((-Complex.I) • physicalJacobi))) *ᵥ Pi.single 0 1 =
      Complex.exp (Complex.I*(φ:ℂ)) • Pi.single (Fin.last 10) 1 := by
    rw [Matrix.mulVec_single_one]
    funext i
    rw [Matrix.col_apply,h]
    by_cases hi : i=Fin.last 10 <;> simp only [hi,ite_true,ite_false,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_one,mul_zero]
  have he := congrArg (fun z => modesᴴ *ᵥ z) hc
  rw [physical_evolution] at he
  simp only [← Matrix.mulVec_mulVec] at he
  rw [Matrix.mulVec_mulVec _ modesᴴ modes,modes_orthonormal,Matrix.one_mulVec,
    Matrix.mulVec_smul,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at he
  have hx := congrFun he k
  rw [Matrix.mulVec_diagonal] at hx
  change modelPhase t k * modesᴴ k 0 = Complex.exp (Complex.I*(φ:ℂ)) * modesᴴ k (Fin.last 10) at hx
  rw [Matrix.conjTranspose_apply,Matrix.conjTranspose_apply,mode_row_star,mode_row_star,
    modes_final] at hx
  apply (mul_right_cancel₀ (show modes 0 k ≠ 0 by
    rw [modes_initial]
    exact_mod_cast (Real.sqrt_pos.mpr (siteWeight_pos k)).ne'))
  rw [hx]
  ring

theorem physical_no_prior_transfer (t : ℝ) (ht : 0<t) (hπ : t<Real.pi) :
    ¬Transfers physicalJacobi t := by
  rintro ⟨φ,hφ⟩
  have hz := transfer_phase_at_mode t φ hφ 5
  have ho := transfer_phase_at_mode t φ hφ 6
  have h5 : modelSpectrum 5=0 := rfl
  have h6 : modelSpectrum 6=1 := rfl
  rw [h5,modelPhase,h5] at hz
  norm_num at hz
  have hph : Complex.exp (Complex.I*(φ:ℂ))=-1 := by linear_combination hz
  rw [h6,hph,modelPhase,h6] at ho
  norm_num at ho
  have hh : Complex.exp (((-t:ℝ):ℂ)*Complex.I) = -1 := by
    convert ho using 2
    push_cast
    ring
  have hre := congrArg Complex.re hh
  rw [Complex.exp_ofReal_mul_I_re,Real.cos_neg] at hre
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi ht.le le_rfl hπ
  rw [Real.cos_pi] at hcos
  change Real.cos t = -1 at hre
  linarith only [hcos,hre]


end ElevenSite
