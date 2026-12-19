module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Integrated Fourier covariance with a common cutoff

Finite-sample algebra for Sanfelici and Toscano (2024), equations (10) and (13).
Times and increments may be supplied on different finite grids for different assets.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix

namespace FourierCovariance

/-- Frequency at index `j` in the symmetric window `[-N,N]`. -/
def frequency (N : ℕ) (j : Fin (2 * N + 1)) : ℤ := (j.val : ℤ) - (N : ℤ)

/-- Rational coefficient, including the `1/(N+1)` normalization, of Eq. (13). -/
def fejerWeight (N : ℕ) (j : Fin (2 * N + 1)) : ℚ :=
  (1 - ((frequency N j).natAbs : ℚ) / ((N + 1 : ℕ) : ℚ)) / ((N + 1 : ℕ) : ℚ)

theorem fejerWeight_nonneg (N : ℕ) (j : Fin (2 * N + 1)) :
    0 ≤ fejerWeight N j := by
  have hj : (j.val : ℤ) < 2 * (N : ℤ) + 1 := by exact_mod_cast j.isLt
  have hj0 : 0 ≤ (j.val : ℤ) := by positivity
  have hk : (frequency N j).natAbs ≤ N := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
    unfold frequency
    omega
  have hkQ : ((frequency N j).natAbs : ℚ) ≤ (N : ℚ) := by exact_mod_cast hk
  have hN : 0 < ((N + 1 : ℕ) : ℚ) := by positivity
  unfold fejerWeight
  exact div_nonneg (sub_nonneg.mpr ((div_le_iff₀ hN).mpr (by push_cast; linarith)))
    hN.le

/-- The factor `1/T` in Eq. (10) is canceled here by the `T²` in Eq. (13). -/
noncomputable def coefficient {n : ℕ} (T : ℝ) (time delta : Fin n → ℝ)
    (k : ℤ) : ℂ :=
  ∑ l, (delta l : ℂ) * Complex.exp
    ((-(2 * Real.pi * (k : ℝ) * time l / T) : ℝ) * Complex.I)

/-- The negative-frequency coefficient of real data is the complex conjugate. -/
theorem coefficient_neg {n : ℕ} (T : ℝ) (time delta : Fin n → ℝ) (k : ℤ) :
    coefficient T time delta (-k) = conj (coefficient T time delta k) := by
  unfold coefficient
  simp only [map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  apply Finset.sum_congr rfl
  intro l _
  congr 2
  push_cast
  ring

/-- The real part of the integrated Fourier estimate, with common weights. -/
noncomputable def integratedCovariance {ι : Type*} (N : ℕ)
    (c : ι → ℤ → ℂ) : Matrix ι ι ℝ :=
  ∑ j : Fin (2 * N + 1), ((fejerWeight N j : ℚ) : ℝ) •
    Matrix.of (fun a b : ι => (c a (frequency N j) * conj (c b (frequency N j))).re)

/-- The real part of a complex outer product is a real Gram matrix. -/
theorem gram_re_posSemidef {ι : Type*} (c : ι → ℂ) :
    (Matrix.of (fun a b : ι => (c a * conj (c b)).re)).PosSemidef := by
  let R : Matrix ι Unit ℝ := fun a _ => (c a).re
  let I : Matrix ι Unit ℝ := fun a _ => (c a).im
  have he : (Matrix.of (fun a b : ι => (c a * conj (c b)).re)) =
      R * Rᴴ + I * Iᴴ := by
    ext a b
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp [R, I, Complex.mul_re]
  rw [he]
  exact (Matrix.posSemidef_self_mul_conjTranspose R).add
    (Matrix.posSemidef_self_mul_conjTranspose I)

/-- Any common Fourier feature window gives nonnegative portfolio variance
when its weights are the nonnegative normalized Fejér weights. -/
theorem integratedCovariance_posSemidef {ι : Type*} (N : ℕ) (c : ι → ℤ → ℂ) :
    (integratedCovariance N c).PosSemidef := by
  unfold integratedCovariance
  apply Matrix.posSemidef_sum
  intro j _
  apply Matrix.PosSemidef.smul _ (by exact_mod_cast fejerWeight_nonneg N j)
  exact gram_re_posSemidef (fun a => c a (frequency N j))

/-- Entrywise form of Eq. (13), with the negative-frequency coefficient
and the normalization from Eq. (10) absorbed into the increments' DFT. -/
theorem integratedCovariance_apply {ι : Type*} (N : ℕ) (T : ℝ)
    (n : ι → ℕ) (time delta : (a : ι) → Fin (n a) → ℝ) (a b : ι) :
    integratedCovariance N (fun i => coefficient T (time i) (delta i)) a b =
      ∑ j : Fin (2 * N + 1), (fejerWeight N j : ℝ) *
        (coefficient T (time a) (delta a) (frequency N j) *
          coefficient T (time b) (delta b) (-frequency N j)).re := by
  rw [integratedCovariance, Matrix.sum_apply]
  simp [coefficient_neg, Matrix.smul_apply, smul_eq_mul]

/-- The finite-sample certificate applied to an asynchronous panel. -/
theorem asynchronous_panel_posSemidef {ι : Type*} (N : ℕ) (T : ℝ)
    (n : ι → ℕ) (time delta : (a : ι) → Fin (n a) → ℝ) :
    (integratedCovariance N (fun a => coefficient T (time a) (delta a))).PosSemidef :=
  integratedCovariance_posSemidef _ _

end FourierCovariance
