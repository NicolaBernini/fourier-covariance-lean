module

public import FourierCovariance.Integrated
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An exact mixed-cutoff counterexample

Take one unit increment in each asset. The first two increments have left
timestamp 0 and the third has left timestamp T/4. Extra zero increments can
pad each observation grid to the same horizon. At quarter-turn lags the
real part of the Fourier phase is exactly 1, 0, -1, 0 on residues modulo 4.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace FourierCovariance

/-- Exact real Fourier phase at an integer number of quarter turns. -/
def quarterCos (k : ℤ) : ℚ := if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0

theorem quarterCos_eq_cos (k : ℤ) :
    (quarterCos k : ℝ) = Real.cos ((k : ℝ) * (Real.pi / 2)) := by
  have hk : k = k % 4 + 4 * (k / 4) := by omega
  have hkR : (k : ℝ) = ((k % 4 : ℤ) : ℝ) + 4 * ((k / 4 : ℤ) : ℝ) := by
    exact_mod_cast hk
  have hs : (k : ℝ) * (Real.pi / 2) =
      ((k % 4 : ℤ) : ℝ) * (Real.pi / 2) + ((k / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
    nth_rw 1 [hkR]
    ring
  rw [hs, Real.cos_add_int_mul_two_pi]
  have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hr with h | h | h | h
  · simp [quarterCos, h]
  · simp [quarterCos, h, Real.cos_pi_div_two]
  · norm_num [quarterCos, h]
    convert Real.cos_pi.symm using 2; ring
  · norm_num [quarterCos, h]
    rw [show (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring]
    simp [Real.cos_add_pi, Real.cos_pi_div_two]

def quarterKernel (N : ℕ) (lag : ℤ) : ℚ :=
  ∑ j : Fin (2 * N + 1), fejerWeight N j * quarterCos (frequency N j * lag)

/-- The rational kernel is the exact real kernel at quarter-turn lags. -/
theorem quarterKernel_eq_cos (N : ℕ) (lag : ℤ) :
    (quarterKernel N lag : ℝ) =
      ∑ j : Fin (2 * N + 1), (fejerWeight N j : ℝ) *
        Real.cos (((frequency N j * lag : ℤ) : ℝ) * (Real.pi / 2)) := by
  simp [quarterKernel, Rat.cast_sum, Rat.cast_mul, quarterCos_eq_cos]

theorem quarterKernel_values :
    quarterKernel 1 0 = 1 ∧ quarterKernel 1 1 = 1 / 2 ∧
    quarterKernel 1 (-1) = 1 / 2 ∧ quarterKernel 3 1 = 0 ∧
    quarterKernel 3 (-1) = 0 := by
  norm_num [quarterKernel, fejerWeight, frequency, quarterCos, Fin.sum_univ_succ]

/-- Two increments at timestamp zero and one at T/4. -/
def phases : Fin 3 → ℤ := ![0, 0, 1]

/-- Use cutoff 3 only for the pair of assets indexed by 1 and 2. -/
def mixedCutoff (a b : Fin 3) : ℕ :=
  if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 3 else 1

def mixedCovariance : Matrix (Fin 3) (Fin 3) ℚ :=
  fun a b => quarterKernel (mixedCutoff a b) (phases b - phases a)

theorem mixedCovariance_entries :
    mixedCovariance = !![1, 1, 1 / 2; 1, 1, 0; 1 / 2, 0, 1] := by
  ext a b
  obtain ⟨h0, hp, hn, h3p, h3n⟩ := quarterKernel_values
  fin_cases a <;> fin_cases b <;>
    norm_num [mixedCovariance, mixedCutoff, phases, h0, hp, hn, h3p, h3n]

def portfolio : Fin 3 → ℚ := ![-2, 2, 1]

theorem mixedCovariance_negative_variance :
    dotProduct (star portfolio) (mixedCovariance.mulVec portfolio) = -1 := by
  rw [mixedCovariance_entries]
  norm_num [portfolio, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]

theorem mixedCovariance_not_posSemidef : ¬ mixedCovariance.PosSemidef := by
  intro h
  have hn := h.dotProduct_mulVec_nonneg portfolio
  rw [mixedCovariance_negative_variance] at hn
  norm_num at hn


/-- Both assets have four increments of size 1/4, one at each quarter turn.
Use each asset's own cutoff on the diagonal and their minimum off diagonal. -/
def normalizedMinCovariance : Matrix (Fin 2) (Fin 2) ℚ :=
  fun a b =>
    let cutoff : Fin 2 → ℕ := ![1, 3]
    (1 / 16) * ∑ i : Fin 4, ∑ j : Fin 4,
      quarterKernel (min (cutoff a) (cutoff b)) ((j.val : ℤ) - (i.val : ℤ))

theorem normalizedMinCovariance_entries :
    normalizedMinCovariance = !![1 / 2, 1 / 2; 1 / 2, 1 / 4] := by
  ext a b
  obtain ⟨h10, h11, h1n1, h31, h3n1⟩ := quarterKernel_values
  have h12 : quarterKernel 1 2 = 0 := by
    norm_num [quarterKernel, fejerWeight, frequency, quarterCos, Fin.sum_univ_succ]
  have h1n2 : quarterKernel 1 (-2) = 0 := by
    norm_num [quarterKernel, fejerWeight, frequency, quarterCos, Fin.sum_univ_succ]
  have h13 : quarterKernel 1 3 = 1 / 2 := by
    norm_num [quarterKernel, fejerWeight, frequency, quarterCos, Fin.sum_univ_succ]
  have h1n3 : quarterKernel 1 (-3) = 1 / 2 := by
    norm_num [quarterKernel, fejerWeight, frequency, quarterCos, Fin.sum_univ_succ]
  have h30 : quarterKernel 3 0 = 1 := by
    norm_num [quarterKernel, fejerWeight, frequency, quarterCos, Fin.sum_univ_succ]
  have h32 : quarterKernel 3 2 = 0 := by
    norm_num [quarterKernel, fejerWeight, frequency, quarterCos, Fin.sum_univ_succ]
  have h3n2 : quarterKernel 3 (-2) = 0 := by
    norm_num [quarterKernel, fejerWeight, frequency, quarterCos, Fin.sum_univ_succ]
  have h33 : quarterKernel 3 3 = 0 := by
    norm_num [quarterKernel, fejerWeight, frequency, quarterCos, Fin.sum_univ_succ]
  have h3n3 : quarterKernel 3 (-3) = 0 := by
    norm_num [quarterKernel, fejerWeight, frequency, quarterCos, Fin.sum_univ_succ]
  fin_cases a <;> fin_cases b <;>
    norm_num [normalizedMinCovariance, Fin.sum_univ_succ, Nat.min_def,
      h10, h11, h1n1, h12, h1n2, h13, h1n3, h30, h31, h3n1, h32, h3n2, h33, h3n3]

/-- Two identical series can acquire a strictly negative spread variance. -/
theorem normalizedMinCovariance_negative_variance :
    dotProduct (star (![1, -1] : Fin 2 → ℚ))
      (normalizedMinCovariance.mulVec ![1, -1]) = -1 / 4 := by
  rw [normalizedMinCovariance_entries]
  norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_succ]

theorem normalizedMinCovariance_not_posSemidef : ¬ normalizedMinCovariance.PosSemidef := by
  intro h
  have hn := h.dotProduct_mulVec_nonneg (![1, -1] : Fin 2 → ℚ)
  rw [normalizedMinCovariance_negative_variance] at hn
  norm_num at hn

end FourierCovariance
