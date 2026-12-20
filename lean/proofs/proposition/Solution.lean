import Target
import ElevenSiteReturn

open Matrix ElevenSite
open scoped Matrix.Norms.L2Operator

private theorem frozenDisproofOfModel (J : Matrix (Fin 11) (Fin 11) ℂ)
    (hJ : J.IsHermitian)
    (hreal : ∀ i j, (J i j).im=0)
    (hpos : ∀ i j : Fin 11, (i:ℕ)+1=(j:ℕ) → 0<(J i j).re)
    (hzero : ∀ i j : Fin 11, i≠j → (i:ℕ)+1≠(j:ℕ) → (j:ℕ)+1≠(i:ℕ) → J i j=0)
    (e : Fin 11 ≃ Fin 11)
    (hSpectrum : ∀ i, hJ.eigenvalues (e i) = (modelSpectrum i : ℝ))
    (hTransfer : Transfers J Real.pi)
    (hFirst : ∀ t : ℝ, 0<t → t<Real.pi → ¬Transfers J t)
    (C : ℂ)
    (hReturn : ∀ t : ℝ, NormedSpace.exp (t • ((-Complex.I) • J)) 0 0 =
      C * (returnNumerator t : ℂ)) :
    ¬ wishpool_target_prop := by
  intro h
  obtain ⟨t,ht,hπ,htz⟩ := returnNumerator_has_early_zero
  have hπ' : t < Real.pi := hπ.trans (by linarith only [Real.pi_pos])
  have hSym (k : Fin 11) : ∃ l, hJ.eigenvalues l = -hJ.eigenvalues k := by
    refine ⟨e ((e.symm k).rev),?_⟩
    rw [hSpectrum,modelSpectrum_neg,Int.cast_neg,← hSpectrum,e.apply_symm_apply]
  have hproof := h 4 J hJ Real.pi hreal hpos hzero hSym Real.pi_pos hTransfer hFirst
  have he : hJ.eigenvalues (e 6)=1 := by rw [hSpectrum]; norm_num [modelSpectrum]
  have hInteger : ∃ k₀, 0 < hJ.eigenvalues k₀ ∧
      (∀ k, 0 < hJ.eigenvalues k → hJ.eigenvalues k₀ ≤ hJ.eigenvalues k) ∧
      ∀ k, 0 < hJ.eigenvalues k → ∃ z : ℤ, hJ.eigenvalues k = (z : ℝ)*hJ.eigenvalues k₀ := by
    refine ⟨e 6,by rw [he]; norm_num,?_,?_⟩
    · intro k hk
      have hk' : hJ.eigenvalues k = (modelSpectrum (e.symm k) : ℝ) :=
        (congrArg hJ.eigenvalues (e.apply_symm_apply k)).symm.trans (hSpectrum (e.symm k))
      rw [hk'] at hk
      rw [he,hk']
      exact_mod_cast modelSpectrum_positive_ge_one (e.symm k) (by exact_mod_cast hk)
    · intro k _
      exact ⟨modelSpectrum (e.symm k),by rw [he,mul_one,← hSpectrum,e.apply_symm_apply]⟩
  apply hproof.mpr hInteger
  refine ⟨t,ht,hπ',?_⟩
  change NormedSpace.exp (t • ((-Complex.I) • J)) 0 0 = 0
  rw [hReturn,htz,Complex.ofReal_zero,mul_zero]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  obtain ⟨reindex, hspectrum⟩ := physical_spectrum_reindex
  exact frozenDisproofOfModel physicalJacobi physicalJacobi_hermitian physicalJacobi_real
    physicalJacobi_subdiagonal_pos (fun i j _ => physicalJacobi_away_zero i j)
    reindex hspectrum physical_transfer_pi physical_no_prior_transfer _ physical_return_exact
