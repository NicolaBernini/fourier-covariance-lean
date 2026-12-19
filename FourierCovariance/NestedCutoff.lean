module

public import FourierCovariance.Integrated
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Nested Fejér cutoffs with diagonal normalization

For a fixed frequency, the unnormalized Fejér weight increases with the cutoff.
Its finite differences give a sum of Gram matrices, each restricted to the
assets whose cutoff includes that level. Diagonal normalization is applied to
the features, so it preserves positive semidefiniteness.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix

namespace FourierCovariance

/-- Fejér weight without the outer normalization, extended by zero. -/
noncomputable def nestedFejer (n : ℕ) (k : ℤ) : ℝ :=
  max 0 (1 - (k.natAbs : ℝ) / ((n : ℝ) + 1))

theorem nestedFejer_mono (k : ℤ) : Monotone (fun n => nestedFejer n k) := by
  intro m n h
  have hh : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ h
  have hm : 0 < (m : ℝ) + 1 := by positivity
  unfold nestedFejer
  exact max_le_max le_rfl (sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) hm hh) _)

/-- Increase in triangular weight between successive cutoff levels. -/
noncomputable def nestedLevelWeight (k : ℤ) (t : ℕ) : ℝ :=
  if t = 0 then nestedFejer 0 k else nestedFejer t k - nestedFejer (t - 1) k

private theorem levelWeight_nonneg (k : ℤ) (t : ℕ) : 0 ≤ nestedLevelWeight k t := by
  unfold nestedLevelWeight
  split_ifs with h
  · exact le_max_left _ _
  · exact sub_nonneg.mpr (nestedFejer_mono k (Nat.sub_le _ _))

private theorem sum_levelWeight (k : ℤ) (n : ℕ) :
    (∑ t ∈ Finset.range (n + 1), nestedLevelWeight k t) = nestedFejer n k := by
  induction n with
  | zero => simp [nestedLevelWeight]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp [nestedLevelWeight]

/-- Square-root normalizing denominator for one asset. -/
noncomputable def nestedScale (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) + 1)

private theorem scale_pos (n : ℕ) : 0 < nestedScale n := by
  unfold nestedScale
  positivity

private theorem scale_mul_self (n : ℕ) : nestedScale n * nestedScale n = (n : ℝ) + 1 := by
  unfold nestedScale
  rw [← pow_two, Real.sq_sqrt (by positivity)]

/-- Normalized coefficient, set to zero below the level's required cutoff. -/
noncomputable def nestedGated {ι : Type*} (N : ι → ℕ) (c : ι → ℤ → ℂ)
    (k : ℤ) (t : ℕ) (a : ι) : ℂ :=
  if t ≤ N a then ((nestedScale (N a))⁻¹ : ℝ) * c a k else 0

/-- An upper bound on the asset cutoffs is enough to sum all active levels and frequencies. -/
noncomputable def nestedCovariance {ι : Type*} (M : ℕ) (N : ι → ℕ)
    (c : ι → ℤ → ℂ) : Matrix ι ι ℝ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ t ∈ Finset.range (M + 1),
    nestedLevelWeight k t • Matrix.of (fun a b =>
      (nestedGated N c k t a * conj (nestedGated N c k t b)).re)

/-- The normalized nested estimator is PSD for arbitrary complex coefficients. -/
theorem nestedCovariance_posSemidef {ι : Type*} (M : ℕ) (N : ι → ℕ)
    (c : ι → ℤ → ℂ) : (nestedCovariance M N c).PosSemidef := by
  unfold nestedCovariance
  apply Matrix.posSemidef_sum
  intro k _
  apply Matrix.posSemidef_sum
  intro t _
  exact (gram_re_posSemidef (nestedGated N c k t)).smul (levelWeight_nonneg k t)

private theorem gated_gram {ι : Type*} (N : ι → ℕ) (c : ι → ℤ → ℂ)
    (k : ℤ) (t : ℕ) (a b : ι) :
    (nestedGated N c k t a * conj (nestedGated N c k t b)).re =
      if t ≤ min (N a) (N b) then
        (c a k * conj (c b k)).re / (nestedScale (N a) * nestedScale (N b)) else 0 := by
  by_cases ha : t ≤ N a <;> by_cases hb : t ≤ N b <;>
    simp [nestedGated, le_min_iff, ha, hb, Complex.mul_re, div_eq_mul_inv, mul_inv_rev,
      -Complex.ofReal_inv]; ring

private theorem sum_levels_apply {ι : Type*} (M : ℕ) (N : ι → ℕ)
    (c : ι → ℤ → ℂ) (k : ℤ) (a b : ι) (h : min (N a) (N b) ≤ M) :
    (∑ t ∈ Finset.range (M + 1),
      nestedLevelWeight k t * (nestedGated N c k t a * conj (nestedGated N c k t b)).re) =
      nestedFejer (min (N a) (N b)) k *
        ((c a k * conj (c b k)).re / (nestedScale (N a) * nestedScale (N b))) := by
  calc
    _ = ∑ t ∈ Finset.range (min (N a) (N b) + 1),
        nestedLevelWeight k t * (nestedGated N c k t a * conj (nestedGated N c k t b)).re := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ h))
      intro t _ ht
      have hh : ¬ t ≤ min (N a) (N b) := by simp only [Finset.mem_range] at ht; omega
      rw [gated_gram, ite_eq_right hh, mul_zero]
    _ = _ := by
      rw [← sum_levelWeight, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      have hh : t ≤ min (N a) (N b) := by omega
      rw [gated_gram, ite_eq_left hh]

private theorem nestedFejer_outside (n : ℕ) (k : ℤ)
    (h : k ∉ Finset.Icc (-(n : ℤ)) (n : ℤ)) : nestedFejer n k = 0 := by
  have hi : ¬ (-(n : ℤ) ≤ k ∧ k ≤ (n : ℤ)) := by simpa using h
  have hk : n + 1 ≤ k.natAbs := by omega
  have hr : (n : ℝ) + 1 ≤ (k.natAbs : ℝ) := by exact_mod_cast hk
  unfold nestedFejer
  exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ (by positivity)).mpr (by simpa using hr)))

private theorem minFejer_apply (n : ℕ) (j : Fin (2 * n + 1)) :
    nestedFejer n (frequency n j) = (fejerWeight n j : ℝ) * ((n : ℝ) + 1) := by
  have hj : (j.val : ℤ) < 2 * (n : ℤ) + 1 := by exact_mod_cast j.isLt
  have hk : (frequency n j).natAbs ≤ n := by
    unfold frequency
    omega
  have hr : ((frequency n j).natAbs : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hnon : 0 ≤ 1 - ((frequency n j).natAbs : ℝ) / ((n : ℝ) + 1) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hn).mpr
    linarith
  unfold nestedFejer fejerWeight
  push_cast
  rw [max_eq_right hnon, div_mul_cancel₀ _ hn.ne']

private theorem sum_frequency (n : ℕ) (f : ℤ → ℝ) :
    (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), f k) =
      ∑ j : Fin (2 * n + 1), f (frequency n j) := by
  symm
  apply Finset.sum_bij (fun j _ => frequency n j)
  · intro j _
    have hj : (j.val : ℤ) < 2 * (n : ℤ) + 1 := by exact_mod_cast j.isLt
    simp only [Finset.mem_Icc, frequency]
    omega
  · intro i _ j _ h
    apply Fin.ext
    unfold frequency at h
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have hpos : 0 ≤ k + (n : ℤ) := by omega
    let j : Fin (2 * n + 1) := ⟨(k + (n : ℤ)).toNat, by omega⟩
    exact ⟨j, Finset.mem_univ _, by simp [frequency, j, Int.toNat_of_nonneg hpos]⟩
  · intros
    rfl

private theorem scale_ratio (p q : ℕ) :
    ((min p q : ℕ) : ℝ) + 1 =
      Real.sqrt ((((min p q : ℕ) : ℝ) + 1) / (((max p q : ℕ) : ℝ) + 1)) *
        (nestedScale p * nestedScale q) := by
  wlog h : p ≤ q generalizing p q
  · simpa [min_comm, max_comm, mul_comm] using this q p (by omega)
  rw [min_eq_left h, max_eq_right h]
  rw [Real.sqrt_div (by positivity)]
  change (p : ℝ) + 1 = nestedScale p / nestedScale q * (nestedScale p * nestedScale q)
  have he := (scale_pos q).ne'
  calc
    _ = nestedScale p * nestedScale p := (scale_mul_self p).symm
    _ = _ := by field_simp [he]

/-- Entrywise, nesting keeps the usual estimate at the smaller cutoff times an
overlap factor. The factor acts relative to that specific pairwise estimate. -/
theorem nestedCovariance_apply {ι : Type*} (M : ℕ) (N : ι → ℕ)
    (c : ι → ℤ → ℂ) (hM : ∀ i, N i ≤ M) (a b : ι) :
    nestedCovariance M N c a b =
      Real.sqrt ((((min (N a) (N b) : ℕ) : ℝ) + 1) /
          (((max (N a) (N b) : ℕ) : ℝ) + 1)) *
        integratedCovariance (min (N a) (N b)) c a b := by
  let m := min (N a) (N b)
  have hm : m ≤ M := (min_le_left _ _).trans (hM a)
  unfold nestedCovariance integratedCovariance
  rw [Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  calc
    _ = ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        nestedFejer m k * ((c a k * conj (c b k)).re / (nestedScale (N a) * nestedScale (N b))) := by
      apply Finset.sum_congr rfl
      intro k _
      exact sum_levels_apply M N c k a b hm
    _ = ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        nestedFejer m k * ((c a k * conj (c b k)).re / (nestedScale (N a) * nestedScale (N b))) := by
      symm
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_Icc] at *
        omega
      · intro k _ hk
        simp [nestedFejer_outside m k hk]
    _ = _ := by
      rw [sum_frequency]
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs =>
        rw [minFejer_apply, show (m : ℝ) + 1 = _ from scale_ratio (N a) (N b)]
      dsimp only [m]
      have hna := (scale_pos (N a)).ne'
      have hnb := (scale_pos (N b)).ne'
      field_simp [hna, hnb]

/-- Each marginal variance is exactly the original estimate at its own cutoff. -/
theorem nestedCovariance_diag {ι : Type*} (M : ℕ) (N : ι → ℕ)
    (c : ι → ℤ → ℂ) (hM : ∀ i, N i ≤ M) (a : ι) :
    nestedCovariance M N c a a = integratedCovariance (N a) c a a := by
  have h : (N a : ℝ) + 1 ≠ 0 := by positivity
  simp [nestedCovariance_apply M N c hM, h]

/-- When all cutoffs agree, the nested estimator reduces to the original matrix. -/
theorem nestedCovariance_common {ι : Type*} (M n : ℕ) (hn : n ≤ M)
    (c : ι → ℤ → ℂ) :
    nestedCovariance M (fun _ => n) c = integratedCovariance n c := by
  ext a b
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [nestedCovariance_apply M (fun _ => n) c (fun _ => hn), h]

end FourierCovariance
