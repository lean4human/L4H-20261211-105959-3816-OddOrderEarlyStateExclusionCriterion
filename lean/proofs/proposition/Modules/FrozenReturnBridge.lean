import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import ElevenSiteSign
import Mathlib.Analysis.SpecialFunctions.Exponential

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace ElevenSite

theorem frozen_evolution_diagonalization {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
    (hJ : J.IsHermitian) (t : ℝ) :
    NormedSpace.exp (t • ((-Complex.I) • J)) =
      (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i => Complex.exp ((t:ℂ)*(-Complex.I)*(hJ.eigenvalues i:ℂ))) *
        (star hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
  let U := (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let V := (star hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hInv : U⁻¹=V := Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self _)
  have hUnit : IsUnit U := Unitary.isUnit_coe
  have he : J=U*diagonal (fun i => (hJ.eigenvalues i:ℂ))*V := hJ.spectral_theorem
  conv_lhs => rw [he]
  change NormedSpace.exp ((t:ℂ) • ((-Complex.I) • (U*diagonal (fun i => (hJ.eigenvalues i:ℂ))*V))) = _
  rw [smul_smul, ← smul_mul_assoc, ← mul_smul_comm]
  rw [← diagonal_smul,← hInv,Matrix.exp_conj _ _ hUnit,hInv,Matrix.exp_diagonal]
  simp only [← Complex.exp_eq_exp_ℂ,Pi.exp_def,Pi.smul_apply,smul_eq_mul]
  rfl

theorem frozen_return_entry {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
    (hJ : J.IsHermitian) (t : ℝ) (a : Fin n) :
    NormedSpace.exp (t • ((-Complex.I) • J)) a a =
      ∑ j, (Complex.normSq ((hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) a j) : ℂ) *
        Complex.exp ((t:ℂ)*(-Complex.I)*(hJ.eigenvalues j:ℂ)) := by
  rw [frozen_evolution_diagonalization J hJ t, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal]
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  rw [mul_right_comm,Complex.star_def,Complex.mul_conj]


end ElevenSite
