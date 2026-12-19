module

public import FourierCovariance.NestedCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core–tail Fejér covariance

Mix a common-cutoff core with the diagonally normalized nested estimator.
Positive semidefiniteness and weight-mass bounds are finite-sample statements;
they do not imply stochastic consistency or a bound on covariance error.
-/

@[expose] public section

namespace FourierCovariance

/-- Convex mixture when `lam ∈ [0,1]`, with common cutoff `N₀` and nested cutoffs `N`. -/
noncomputable def coreTailCovariance {ι : Type*} (M N₀ : ℕ) (N : ι → ℕ)
    (lam : ℝ) (c : ι → ℤ → ℂ) : Matrix ι ι ℝ :=
  (1 - lam) • integratedCovariance N₀ c + lam • nestedCovariance M N c

/-- The mixture is PSD for arbitrary complex coefficients and admissible mixing weight. -/
theorem coreTailCovariance_posSemidef {ι : Type*} (M N₀ : ℕ) (N : ι → ℕ)
    (lam : ℝ) (c : ι → ℤ → ℂ) (h₀ : 0 ≤ lam) (h₁ : lam ≤ 1) :
    (coreTailCovariance M N₀ N lam c).PosSemidef := by
  exact ((integratedCovariance_posSemidef N₀ c).smul (sub_nonneg.mpr h₁)).add
    ((nestedCovariance_posSemidef M N c).smul h₀)

/-- Weight mass for a pair: the unit core mass plus the attenuated nested mass,
each scaled by its mixing coefficient. -/
noncomputable def coreTailWeightMass {ι : Type*} (N : ι → ℕ) (lam : ℝ) (a b : ι) : ℝ :=
  (1 - lam) + lam * Real.sqrt ((((min (N a) (N b) : ℕ) : ℝ) + 1) / (((max (N a) (N b) : ℕ) : ℝ) + 1))

@[simp] theorem coreTailWeightMass_diag {ι : Type*} (N : ι → ℕ) (lam : ℝ) (a : ι) :
    coreTailWeightMass N lam a a = 1 := by
  have ha : (N a : ℝ) + 1 ≠ 0 := by positivity
  simp [coreTailWeightMass, ha]

/-- The deficit from unit pair weight mass is at most `lam`, independently of the
cutoff ratio. This does not bound the error of a covariance entry. -/
theorem coreTailWeightMass_bounds {ι : Type*} (N : ι → ℕ) (lam : ℝ) (a b : ι)
    (h₀ : 0 ≤ lam) (_h₁ : lam ≤ 1) :
    1 - lam ≤ coreTailWeightMass N lam a b ∧ coreTailWeightMass N lam a b ≤ 1 := by
  let r : ℝ := (((min (N a) (N b) : ℕ) : ℝ) + 1) / (((max (N a) (N b) : ℕ) : ℝ) + 1)
  have hmin : ((min (N a) (N b) : ℕ) : ℝ) ≤ ((max (N a) (N b) : ℕ) : ℝ) := by
    exact_mod_cast ((min_le_left (N a) (N b)).trans (le_max_left (N a) (N b)))
  have hr : r ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hs : Real.sqrt r ≤ 1 := by simpa using Real.sqrt_le_sqrt hr
  have hl := mul_nonneg h₀ (Real.sqrt_nonneg r)
  have hu := mul_le_mul_of_nonneg_left hs h₀
  change 1 - lam ≤ (1 - lam) + lam * Real.sqrt r ∧
    (1 - lam) + lam * Real.sqrt r ≤ 1
  constructor <;> linarith

/-- Exact entry formula when the truncation bound includes each asset cutoff. -/
theorem coreTailCovariance_apply {ι : Type*} (M N₀ : ℕ) (N : ι → ℕ)
    (lam : ℝ) (c : ι → ℤ → ℂ) (hM : ∀ i, N i ≤ M) (a b : ι) :
    coreTailCovariance M N₀ N lam c a b =
      (1 - lam) * integratedCovariance N₀ c a b +
        lam * (Real.sqrt ((((min (N a) (N b) : ℕ) : ℝ) + 1) /
          (((max (N a) (N b) : ℕ) : ℝ) + 1)) * integratedCovariance (min (N a) (N b)) c a b) := by
  simp only [coreTailCovariance, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    nestedCovariance_apply M N c hM]

/-- Unit diagonal weight mass does not preserve the nested estimator's diagonal value:
the diagonal itself is a mixture of two univariate estimates. -/
theorem coreTailCovariance_diag {ι : Type*} (M N₀ : ℕ) (N : ι → ℕ)
    (lam : ℝ) (c : ι → ℤ → ℂ) (hM : ∀ i, N i ≤ M) (a : ι) :
    coreTailCovariance M N₀ N lam c a a = (1 - lam) * integratedCovariance N₀ c a a +
      lam * integratedCovariance (N a) c a a := by
  simp only [coreTailCovariance, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    nestedCovariance_diag M N c hM]

@[simp] theorem coreTailCovariance_zero {ι : Type*} (M N₀ : ℕ) (N : ι → ℕ)
    (c : ι → ℤ → ℂ) : coreTailCovariance M N₀ N 0 c = integratedCovariance N₀ c := by
  simp [coreTailCovariance]

@[simp] theorem coreTailCovariance_one {ι : Type*} (M N₀ : ℕ) (N : ι → ℕ)
    (c : ι → ℤ → ℂ) : coreTailCovariance M N₀ N 1 c = nestedCovariance M N c := by
  simp [coreTailCovariance]

end FourierCovariance
