import FrozenConditionalDisproof

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ElevenSite

/-- Squared couplings, ordered from the left endpoint. -/
def fullCouplingSq (i : Fin 10) : ℚ :=
  if h : i.val < 5 then couplingSq ⟨i.val,h⟩
  else couplingSq ⟨9-i.val, by omega⟩

theorem fullCouplingSq_pos (i : Fin 10) : 0 < fullCouplingSq i := by
  unfold fullCouplingSq
  split <;> exact couplingSq_positive _

theorem fullCouplingSq_reflect (i : Fin 10) : fullCouplingSq i.rev = fullCouplingSq i := by
  fin_cases i <;> rfl

noncomputable def physicalJacobi : Matrix (Fin 11) (Fin 11) ℂ :=
  fun i j =>
    if h : i.val+1=j.val then Real.sqrt (fullCouplingSq ⟨i.val,by omega⟩ : ℝ)
    else if h' : j.val+1=i.val then Real.sqrt (fullCouplingSq ⟨j.val,by omega⟩ : ℝ)
    else 0

theorem physicalJacobi_real (i j : Fin 11) : (physicalJacobi i j).im=0 := by
  by_cases h : i.val+1=j.val <;> by_cases h' : j.val+1=i.val <;> simp [physicalJacobi,h,h']

theorem physicalJacobi_hermitian : physicalJacobi.IsHermitian := by
  ext i j
  change star (physicalJacobi j i)=physicalJacobi i j
  unfold physicalJacobi
  by_cases h : i.val+1=j.val
  · have hh : j.val+1≠i.val := by omega
    simp [h,hh]
  · by_cases hh : j.val+1=i.val <;> simp [h,hh]

theorem physicalJacobi_subdiagonal_pos (i j : Fin 11) (h : i.val+1=j.val) :
    0 < (physicalJacobi i j).re := by
  unfold physicalJacobi
  rw [dite_eq_left h,Complex.ofReal_re]
  exact Real.sqrt_pos.mpr (by exact_mod_cast fullCouplingSq_pos _)

theorem physicalJacobi_away_zero (i j : Fin 11)
    (h : i.val+1≠j.val) (h' : j.val+1≠i.val) : physicalJacobi i j=0 := by
  simp [physicalJacobi,h,h']

end ElevenSite
