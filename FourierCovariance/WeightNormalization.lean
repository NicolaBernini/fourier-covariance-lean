module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigidity of normalized frequency weights

A finite family of real PSD weight matrices that sums entrywise to one
consists of nonnegative multiples of the all-ones matrix. This is a
rank-one rigidity statement, independent of the Fourier kernel.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace FourierCovariance

/-- Per-frequency PSD and exact normalization on every pair force a
shared weight at every frequency. Frequencies outside `s` are unrestricted. -/
theorem noGo_common_weight {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (W : κ → Matrix ι ι ℝ)
    (hpsd : ∀ k ∈ s, (W k).PosSemidef)
    (hnorm : ∀ a b, ∑ k ∈ s, W k a b = 1)
    (r : ι) :
    ∀ k ∈ s, 0 ≤ W k r r ∧ ∀ a b, W k a b = W k r r := by
  classical
  have hcols : ∀ k ∈ s, ∀ i a b, W k i a = W k i b := by
    intro k hk i a b
    let v : ι → ℝ := Pi.single a 1 - Pi.single b 1
    have hmul (l : κ) (j : ι) : (W l).mulVec v j = W l j a - W l j b := by
      simp [v, Matrix.mulVec, dotProduct_sub]
    have hquad (l : κ) :
        dotProduct (star v) ((W l).mulVec v) =
          (W l a a - W l a b) - (W l b a - W l b b) := by
      rw [star_trivial]
      change dotProduct (Pi.single a 1 - Pi.single b 1) ((W l).mulVec v) = _
      simp only [sub_dotProduct, single_one_dotProduct, hmul]
    have hnon : ∀ l ∈ s, 0 ≤ (W l a a - W l a b) - (W l b a - W l b b) := by
      intro l hl
      rw [← hquad]
      exact (hpsd l hl).dotProduct_mulVec_nonneg v
    have hsum : ∑ l ∈ s, ((W l a a - W l a b) - (W l b a - W l b b)) = 0 := by
      simp only [Finset.sum_sub_distrib, hnorm, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hsum k hk
    have hker := (hpsd k hk).dotProduct_mulVec_zero_iff.mp ((hquad k).trans hzero)
    have hi := congrFun hker i
    rw [hmul] at hi
    exact sub_eq_zero.mp hi
  intro k hk
  refine ⟨(hpsd k hk).diag_nonneg, ?_⟩
  intro a b
  calc
    W k a b = W k a r := hcols k hk a b r
    _ = W k r a := by
      have hs := congrFun (congrFun (hpsd k hk).isHermitian.eq a) r
      simpa only [Matrix.conjTranspose_apply, star_trivial] using hs.symm
    _ = W k r r := hcols k hk r a r

section Quantitative

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Summing the frequency-wise quadratic spread gives the exact normalization gap. -/
theorem quadratic_gap_eq (s : Finset κ) (W : κ → Matrix ι ι ℝ)
    (hpsd : ∀ k ∈ s, (W k).PosSemidef)
    (hnorm : ∀ a, ∑ k ∈ s, W k a a = 1) (a b : ι) :
    (∑ k ∈ s, dotProduct (star (Pi.single a (1 : ℝ) - Pi.single b 1))
      ((W k).mulVec (Pi.single a 1 - Pi.single b 1))) =
      2 * (1 - ∑ k ∈ s, W k a b) := by
  classical
  calc
    _ = ∑ k ∈ s, (W k a a - W k a b - (W k a b - W k b b)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hs : W k b a = W k a b := by
        simpa only [Matrix.conjTranspose_apply, star_trivial] using
          congrFun (congrFun (hpsd k hk).isHermitian.eq a) b
      rw [star_trivial]
      simp only [sub_dotProduct, single_one_dotProduct, Matrix.mulVec, dotProduct_sub,
        dotProduct_single_one, hs]
    _ = _ := by
      simp only [Finset.sum_sub_distrib, hnorm]
      ring

/-- PSD and unit diagonal masses imply that the cross weight cannot exceed one. -/
theorem cross_mass_le_one (s : Finset κ) (W : κ → Matrix ι ι ℝ)
    (hpsd : ∀ k ∈ s, (W k).PosSemidef)
    (hnorm : ∀ a, ∑ k ∈ s, W k a a = 1) (a b : ι) :
    (∑ k ∈ s, W k a b) ≤ 1 := by
  classical
  have h := Finset.sum_nonneg (s := s) fun k hk =>
    (hpsd k hk).dotProduct_mulVec_nonneg (Pi.single a (1 : ℝ) - Pi.single b 1)
  rw [quadratic_gap_eq s W hpsd hnorm a b] at h
  linarith

/-- If asset `a` has no diagonal mass outside `A`, asset `b`'s exclusive tail
mass is at most one minus the squared cross mass, regardless of its sign. -/
theorem tail_mass_le_gap [DecidableEq κ] (s A : Finset κ) (hAs : A ⊆ s)
    (W : κ → Matrix ι ι ℝ) (hpsd : ∀ k ∈ s, (W k).PosSemidef)
    (hnorm : ∀ a, ∑ k ∈ s, W k a a = 1) (a b : ι)
    (hsupport : ∀ k ∈ s \ A, W k a a = 0) :
    (∑ k ∈ s \ A, W k b b) ≤ 1 - (∑ k ∈ s, W k a b) ^ 2 := by
  classical
  have hzero : ∀ k ∈ s \ A, W k a b = 0 := by
    intro k hk
    have hp := hpsd k (Finset.mem_sdiff.mp hk).1
    have hq : dotProduct (star (Pi.single a (1 : ℝ))) ((W k).mulVec (Pi.single a 1)) = 0 := by
      simpa [Matrix.mulVec] using hsupport k hk
    have hz := congrFun (hp.dotProduct_mulVec_zero_iff.mp hq) b
    have hs : W k b a = W k a b := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using
        congrFun (congrFun hp.isHermitian.eq a) b
    simpa [Matrix.mulVec, hs] using hz
  have ha : (∑ k ∈ A, W k a a) = 1 := by
    have h := Finset.sum_sdiff (f := fun k => W k a a) hAs
    rw [Finset.sum_eq_zero hsupport, zero_add, hnorm] at h
    exact h
  have hab : (∑ k ∈ A, W k a b) = ∑ k ∈ s, W k a b := by
    have h := Finset.sum_sdiff (f := fun k => W k a b) hAs
    rwa [Finset.sum_eq_zero hzero, zero_add] at h
  have hb : (∑ k ∈ A, W k b b) = 1 - ∑ k ∈ s \ A, W k b b := by
    have h := Finset.sum_sdiff (f := fun k => W k b b) hAs
    rw [hnorm] at h
    linarith
  let r : ℝ := ∑ k ∈ s, W k a b
  let v : ι → ℝ := Pi.single a r - Pi.single b 1
  have hquad (k : κ) (hk : k ∈ A) :
      dotProduct (star v) ((W k).mulVec v) =
        r ^ 2 * W k a a - (2 * r) * W k a b + W k b b := by
    have hs : W k b a = W k a b := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using
        congrFun (congrFun (hpsd k (hAs hk)).isHermitian.eq a) b
    rw [star_trivial]
    simp [v, Matrix.mulVec, dotProduct_sub, sub_dotProduct, hs]
    ring
  have h := Finset.sum_nonneg (s := A) fun k hk =>
    (hpsd k (hAs hk)).dotProduct_mulVec_nonneg v
  rw [Finset.sum_congr rfl hquad] at h
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ha, hab, hb] at h
  change 0 ≤ r ^ 2 * 1 - (2 * r) * r + (1 - ∑ k ∈ s \ A, W k b b) at h
  change _ ≤ 1 - r ^ 2
  linarith only [show r ^ 2 * 1 - (2 * r) * r = -(r ^ 2) by ring, h]

/-- A linear (possibly looser) form of the same tail bound. -/
theorem tail_mass_le_twice_gap [DecidableEq κ] (s A : Finset κ) (hAs : A ⊆ s)
    (W : κ → Matrix ι ι ℝ) (hpsd : ∀ k ∈ s, (W k).PosSemidef)
    (hnorm : ∀ a, ∑ k ∈ s, W k a a = 1) (a b : ι)
    (hsupport : ∀ k ∈ s \ A, W k a a = 0) :
    (∑ k ∈ s \ A, W k b b) ≤ 2 * (1 - ∑ k ∈ s, W k a b) := by
  refine (tail_mass_le_gap s A hAs W hpsd hnorm a b hsupport).trans ?_
  nlinarith [sq_nonneg (1 - ∑ k ∈ s, W k a b)]

end Quantitative

end FourierCovariance
