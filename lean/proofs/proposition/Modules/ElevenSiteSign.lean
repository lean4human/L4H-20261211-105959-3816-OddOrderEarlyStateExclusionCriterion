import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ElevenSite

noncomputable def returnNumerator (t : ℝ) : ℝ :=
  1/1073217600 + Real.cos t/1049368320 + Real.cos (12*t)/2168337600 +
    Real.cos (13*t)/1073217600 + Real.cos (14*t)/1556165520 +
    Real.cos (15*t)/6629817600

private theorem cos_pi_div_twelve :
    Real.cos (Real.pi/12)=(Real.sqrt 2+Real.sqrt 6)/4 := by
  have hs : Real.sqrt 2*Real.sqrt 3=Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [show Real.pi/12=Real.pi/4-Real.pi/6 by ring,Real.cos_sub,Real.cos_pi_div_four,
    Real.sin_pi_div_four,Real.cos_pi_div_six,Real.sin_pi_div_six]
  linarith only [hs]

theorem returnNumerator_negative :
    returnNumerator (Real.pi/12) < 0 := by
  have h₂ : (1414213/1000000 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₂' : Real.sqrt 2 < (1414214/1000000 : ℝ) :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h₃ : (1732050/1000000 : ℝ) < Real.sqrt 3 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₆ : (2449489/1000000 : ℝ) < Real.sqrt 6 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₆' : Real.sqrt 6 < (2449490/1000000 : ℝ) :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold returnNumerator
  rw [show 12*(Real.pi/12)=Real.pi by ring,Real.cos_pi,
    show 13*(Real.pi/12)=(Real.pi/12)+Real.pi by ring,Real.cos_add_pi,
    show 14*(Real.pi/12)=(Real.pi/6)+Real.pi by ring,Real.cos_add_pi,
    show 15*(Real.pi/12)=(Real.pi/4)+Real.pi by ring,Real.cos_add_pi,
    cos_pi_div_twelve,Real.cos_pi_div_six,Real.cos_pi_div_four]
  linarith only [h₂,h₂',h₃,h₆,h₆']

theorem returnNumerator_has_early_zero :
    ∃ t : ℝ, 0<t ∧ t<Real.pi/12 ∧ returnNumerator t=0 := by
  have h₀ : 0 < returnNumerator 0 := by norm_num [returnNumerator]
  have hc : Continuous returnNumerator := by unfold returnNumerator; fun_prop
  have hp : 0 < Real.pi/12 := by positivity
  have h := intermediate_value_Icc' hp.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (returnNumerator (Real.pi/12)) (returnNumerator 0) from
      ⟨returnNumerator_negative.le,h₀.le⟩)
  obtain ⟨t,ht,htz⟩ := h
  exact ⟨t,lt_of_le_of_ne ht.1 (by rintro rfl; exact h₀.ne' htz),
    lt_of_le_of_ne ht.2 (by rintro rfl; exact returnNumerator_negative.ne htz),htz⟩

theorem returnNumerator_denominators :
    let L : Fin 6 → ℕ := ![0,1,12,13,14,15]
    let D : Fin 6 → ℕ := ![1073217600,1049368320,2168337600,1073217600,1556165520,6629817600]
    ∀ j, (∏ i ∈ Finset.univ.erase j, Int.natAbs ((L j : ℤ)^2-(L i : ℤ)^2))=D j := by
  decide


end ElevenSite
