import ElevenSiteModes

open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace ElevenSite

theorem physical_multiply_modes :
    physicalJacobi * modes = modes * diagonal (fun k => (modelSpectrum k : ℂ)) := by
  ext i k
  rw [Matrix.mul_diagonal]
  exact (congrFun (modes_eigen k) i).trans (mul_comm _ _)

private theorem modes_orthogonal_ne (j k : Fin 11) (h : j≠k) :
    star (fun i => modes i j) ⬝ᵥ (fun i => modes i k) = 0 := by
  let u : Fin 11 → ℂ := fun i => modes i j
  let v : Fin 11 → ℂ := fun i => modes i k
  have hAdj : star u ⬝ᵥ (physicalJacobi *ᵥ v) =
      star (physicalJacobi *ᵥ u) ⬝ᵥ v := by
    rw [star_mulVec,← dotProduct_mulVec,physicalJacobi_hermitian.eq]
  change star u ⬝ᵥ (physicalJacobi *ᵥ v) = _ at hAdj
  have hu : physicalJacobi*ᵥu = (modelSpectrum j : ℂ) • u := modes_eigen j
  have hv : physicalJacobi*ᵥv = (modelSpectrum k : ℂ) • v := modes_eigen k
  rw [hu,hv,star_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul] at hAdj
  have hcast : star (modelSpectrum j : ℂ) = (modelSpectrum j : ℂ) := by simp
  rw [hcast] at hAdj
  have hdiff : (modelSpectrum k : ℂ)-(modelSpectrum j : ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (fun e => h ((modelSpectrum_injective e).symm) : modelSpectrum k ≠ modelSpectrum j)
  change star u ⬝ᵥ v = 0
  apply (mul_eq_zero.mp _).resolve_left hdiff
  rw [sub_mul,hAdj,sub_self]

theorem modes_orthonormal : modesᴴ * modes = 1 := by
  ext j k
  by_cases h : j=k
  · subst k
    rw [Matrix.one_apply_eq,Matrix.mul_apply]
    have hsum : (∑ i : Fin 11, (modesᴴ j i)*(modes i j)) =
        ((∑ i, Complex.normSq (modes i j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.conjTranspose_apply,mul_comm,Complex.star_def,Complex.mul_conj]
    rw [hsum,modes_unit_normSq,Complex.ofReal_one]
  · rw [Matrix.one_apply_ne h]
    exact modes_orthogonal_ne j k h

theorem modes_mul_adjoint : modes * modesᴴ = 1 :=
  mul_eq_one_comm.mp modes_orthonormal

theorem physical_model_diagonalization :
    physicalJacobi = modes * diagonal (fun k => (modelSpectrum k : ℂ)) * modesᴴ := by
  rw [← physical_multiply_modes,Matrix.mul_assoc,modes_mul_adjoint,mul_one]

theorem physical_spectrum_reindex :
    ∃ e : Fin 11 ≃ Fin 11, ∀ k,
      physicalJacobi_hermitian.eigenvalues (e k) = (modelSpectrum k : ℝ) := by
  classical
  have hChar : physicalJacobi.charpoly =
      ∏ k : Fin 11, (Polynomial.X - Polynomial.C (modelSpectrum k : ℂ)) := by
    rw [physical_model_diagonalization, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      modes_orthonormal, one_mul, Matrix.charpoly_diagonal]
  have hs (k : Fin 11) : ∃ j,
      physicalJacobi_hermitian.eigenvalues j = (modelSpectrum k : ℝ) := by
    have hh : physicalJacobi.charpoly.eval (modelSpectrum k : ℂ)=0 := by
      rw [hChar,Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      simp
    rw [physicalJacobi_hermitian.charpoly_eq,Polynomial.eval_prod,Finset.prod_eq_zero_iff] at hh
    obtain ⟨j,_,hj⟩ := hh
    have he : (modelSpectrum k : ℂ) = (physicalJacobi_hermitian.eigenvalues j : ℂ) := by
      exact sub_eq_zero.mp (by simpa using hj)
    exact ⟨j,by exact_mod_cast he.symm⟩
  choose f hf using hs
  have hinj : Function.Injective f := by
    intro a b hab
    apply modelSpectrum_injective
    exact_mod_cast ((hf a).symm.trans ((congrArg physicalJacobi_hermitian.eigenvalues hab).trans (hf b)))
  exact ⟨Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩,hf⟩


end ElevenSite
