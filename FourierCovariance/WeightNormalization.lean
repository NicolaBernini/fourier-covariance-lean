module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NormNum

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

end FourierCovariance
