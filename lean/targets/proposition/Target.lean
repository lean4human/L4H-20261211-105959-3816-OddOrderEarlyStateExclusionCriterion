import Mathlib

open scoped Matrix.Norms.L2Operator

def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) (J : Matrix (Fin (2 * m + 2 + 1)) (Fin (2 * m + 2 + 1)) ℂ)
    (hJ : J.IsHermitian) (T : ℝ),
    (∀ i j, (J i j).im = 0) →
    (∀ (i j : Fin (2 * m + 2 + 1)), (i : ℕ) + 1 = (j : ℕ) → 0 < (J i j).re) →
    (∀ (i j : Fin (2 * m + 2 + 1)),
      i ≠ j → (i : ℕ) + 1 ≠ (j : ℕ) → (j : ℕ) + 1 ≠ (i : ℕ) → J i j = 0) →
    let eigenvalues : Fin (2 * m + 2 + 1) → ℝ := hJ.eigenvalues
    let evolution : ℝ → Matrix (Fin (2 * m + 2 + 1)) (Fin (2 * m + 2 + 1)) ℂ :=
      fun t => NormedSpace.exp (t • ((-Complex.I) • J))
    let perfectTransfer : ℝ → Prop := fun t =>
      ∃ phase : ℝ, ∀ i : Fin (2 * m + 2 + 1),
        evolution t i 0 =
          (if i = Fin.last (2 * m + 2) then Complex.exp (Complex.I * (phase : ℂ)) else 0)
    (∀ k, ∃ l, eigenvalues l = -eigenvalues k) →
    0 < T → perfectTransfer T →
    (∀ t : ℝ, 0 < t → t < T → ¬ perfectTransfer t) →
    ((¬ ∃ τ : ℝ, 0 < τ ∧ τ < T ∧ evolution τ 0 0 = 0) ↔
      ∃ k₀, 0 < eigenvalues k₀ ∧
        (∀ k, 0 < eigenvalues k → eigenvalues k₀ ≤ eigenvalues k) ∧
        ∀ k, 0 < eigenvalues k → ∃ z : ℤ, eigenvalues k = (z : ℝ) * eigenvalues k₀)
