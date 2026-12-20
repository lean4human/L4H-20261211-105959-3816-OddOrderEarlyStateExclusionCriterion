import ElevenSiteMatrix
import Mathlib.Tactic.FinCases

open Matrix
open scoped BigOperators

namespace ElevenSite

/-- Integer columns from the three-term recurrence with each row cleared of
its common rational factor. The first row equals one. -/
def integerModes : Fin 11 → Fin 11 → ℤ :=
  ![
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![-15, -14, -13, -12, -1, 0, 1, 12, 13, 14, 15],
    ![261, 203, 149, 99, -187, -189, -187, 99, 149, 203, 261],
    ![-7395, -2639, 1235, 4290, 1859, 0, -1859, -4290, -1235, 2639, 7395],
    ![35235, 10179, -7605, -19305, 1859, 2535, 1859, -19305, -7605, 10179, 35235],
    ![-2349, 0, 585, 0, -1859, 0, 1859, 0, -585, 0, 2349],
    ![35235, -10179, -7605, 19305, 1859, -2535, 1859, 19305, -7605, -10179, 35235],
    ![-7395, 2639, 1235, -4290, 1859, 0, -1859, 4290, -1235, -2639, 7395],
    ![261, -203, 149, -99, -187, 189, -187, -99, 149, -203, 261],
    ![-15, 14, -13, 12, -1, 0, 1, -12, 13, -14, 15],
    ![1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
  ]

def upperCoeff (i : Fin 10) : ℚ := ![1, 1/2, 4/21, 63/22, 55, 1/2, 54, 845/22, 3509/21, 189/2] i

def lowerCoeff (i : Fin 10) : ℚ := ![189/2, 3509/21, 845/22, 54, 1/2, 55, 63/22, 4/21, 1/2, 1] i

def scaleNumerator : Fin 11 → ℕ := ![1681214535, 17790630, 53235, 264, 14, 1540, 14, 264, 53235, 17790630, 1681214535]

def weightNumerator : Fin 11 → ℕ := ![1859, 7920, 11484, 5684, 11745, 22968, 11745, 5684, 11484, 7920, 1859]

/-- The tridiagonal matrix after dividing out the positive row factors. -/
def rationalAction (i j : Fin 11) : ℚ :=
  if h : i.val+1=j.val then upperCoeff ⟨i.val,by omega⟩
  else if h' : j.val+1=i.val then lowerCoeff ⟨j.val,by omega⟩
  else 0
def upperScaled (i : Fin 10) : ℤ := ![462, 231, 88, 1323, 25410, 231, 24948, 17745, 77198, 43659] i

def lowerScaled (i : Fin 10) : ℤ := ![43659, 77198, 17745, 24948, 231, 25410, 1323, 88, 231, 462] i

def integerAction (i j : Fin 11) : ℤ :=
  if h : i.val+1=j.val then upperScaled ⟨i.val,by omega⟩
  else if h' : j.val+1=i.val then lowerScaled ⟨j.val,by omega⟩
  else 0

private theorem upperCoeff_scaled (i : Fin 10) : (upperScaled i : ℚ) / 462 = upperCoeff i := by
  fin_cases i <;> norm_num [upperScaled,upperCoeff]

private theorem lowerCoeff_scaled (i : Fin 10) : (lowerScaled i : ℚ) / 462 = lowerCoeff i := by
  fin_cases i <;> norm_num [lowerScaled,lowerCoeff]

private theorem integerAction_cast (i j : Fin 11) :
    (integerAction i j : ℚ)/462 = rationalAction i j := by
  by_cases h : i.val+1=j.val
  · simpa [integerAction,rationalAction,h] using upperCoeff_scaled ⟨i.val,by omega⟩
  · by_cases h' : j.val+1=i.val
    · simpa [integerAction,rationalAction,h,h'] using lowerCoeff_scaled ⟨j.val,by omega⟩
    · simp [integerAction,rationalAction,h,h']

private theorem integerAction_eigen (i k : Fin 11) :
    (∑ j : Fin 11, integerAction i j * integerModes j k) =
      462 * modelSpectrum k * integerModes i k := by decide +revert

theorem rationalAction_eigen (i k : Fin 11) :
    (∑ j : Fin 11, rationalAction i j * (integerModes j k : ℚ)) =
      (modelSpectrum k : ℚ) * (integerModes i k : ℚ) := by
  have h := congrArg (fun z : ℤ => (z:ℚ)) (integerAction_eigen i k)
  push_cast at h
  calc
    _ = (∑ j : Fin 11, (integerAction i j : ℚ) * (integerModes j k : ℚ))/462 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ => by rw [← integerAction_cast]; ring)
    _ = _ := by rw [h]; ring
theorem scaleNumerator_pos (i : Fin 11) : 0 < scaleNumerator i := by decide +revert

theorem upperCoeff_pos (i : Fin 10) : 0 < upperCoeff i := by
  fin_cases i <;> norm_num [upperCoeff]

theorem lowerCoeff_pos (i : Fin 10) : 0 < lowerCoeff i := by
  fin_cases i <;> norm_num [lowerCoeff]

theorem weightNumerator_pos (i : Fin 11) : 0 < weightNumerator i := by decide +revert

theorem gauge_upper (i : Fin 10) :
    fullCouplingSq i * (scaleNumerator i.succ : ℚ) =
      upperCoeff i ^ 2 * (scaleNumerator i.castSucc : ℚ) := by
  fin_cases i <;> norm_num [fullCouplingSq, couplingSq, upperCoeff, scaleNumerator]

theorem gauge_lower (i : Fin 10) :
    fullCouplingSq i * (scaleNumerator i.castSucc : ℚ) =
      lowerCoeff i ^ 2 * (scaleNumerator i.succ : ℚ) := by
  fin_cases i <;> norm_num [fullCouplingSq, couplingSq, lowerCoeff, scaleNumerator]

theorem integerModes_col_norm (k : Fin 11) :
    (∑ i : Fin 11, (scaleNumerator i : ℤ) * (integerModes i k)^2) *
        (weightNumerator k : ℤ) = 1681214535 * 100352 := by decide +revert

theorem integerModes_initial (k : Fin 11) : integerModes 0 k = 1 := by decide +revert

theorem integerModes_final (k : Fin 11) :
    integerModes (Fin.last 10) k = if Even (modelSpectrum k) then -1 else 1 := by
  decide +revert

theorem modelSpectrum_injective : Function.Injective modelSpectrum := by decide


end ElevenSite
