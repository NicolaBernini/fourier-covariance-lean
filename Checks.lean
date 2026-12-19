import FourierCovariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

#print axioms FourierCovariance.fejerWeight_nonneg
#print axioms FourierCovariance.coefficient_neg
#print axioms FourierCovariance.integratedCovariance_apply
#print axioms FourierCovariance.integratedCovariance_posSemidef
#print axioms FourierCovariance.asynchronous_panel_posSemidef
#print axioms FourierCovariance.quarterKernel_values
#print axioms FourierCovariance.quarterKernel_eq_cos
#print axioms FourierCovariance.mixedCovariance_entries
#print axioms FourierCovariance.mixedCovariance_negative_variance
#print axioms FourierCovariance.mixedCovariance_not_posSemidef
#print axioms FourierCovariance.noGo_common_weight
#print axioms FourierCovariance.normalizedMinCovariance_entries
#print axioms FourierCovariance.normalizedMinCovariance_negative_variance
#print axioms FourierCovariance.normalizedMinCovariance_not_posSemidef
#print axioms FourierCovariance.nestedCovariance_posSemidef
#print axioms FourierCovariance.nestedCovariance_apply
#print axioms FourierCovariance.nestedCovariance_diag
#print axioms FourierCovariance.nestedCovariance_common

open scoped BigOperators Matrix

#print axioms FourierCovariance.quadratic_gap_eq
#print axioms FourierCovariance.cross_mass_le_one
#print axioms FourierCovariance.tail_mass_le_gap
#print axioms FourierCovariance.tail_mass_le_twice_gap

private noncomputable def sharpWeight (x : ℝ) (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k = 0 then Matrix.vecMulVec ![1, x] (star (![1, x] : Fin 2 → ℝ))
  else Matrix.diagonal ![0, 7/16]

private theorem sharpWeight_psd (x : ℝ) (k : Fin 2) :
    (sharpWeight x k).PosSemidef := by
  unfold sharpWeight
  split
  · exact Matrix.posSemidef_vecMulVec_self_star _
  · apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num

-- Both signs attain the squared bound. The fixture uses two abstract frequency slots.
private theorem sharpTail (x : ℝ) (hx : x ^ 2 = 9/16) :
    (∑ k ∈ (Finset.univ : Finset (Fin 2)) \ {0}, sharpWeight x k 1 1) =
      1 - (∑ k : Fin 2, sharpWeight x k 0 1) ^ 2 := by
  have hs : ({0} : Finset (Fin 2)) ⊆ Finset.univ := Finset.subset_univ _
  have hn (a : Fin 2) : (∑ k : Fin 2, sharpWeight x k a a) = 1 := by
    fin_cases a <;> simp [Fin.sum_univ_two, sharpWeight]
    linarith only [hx, show x * x = x ^ 2 by ring]
  have hdiff : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have ht : ∀ k ∈ (Finset.univ : Finset (Fin 2)) \ {0}, sharpWeight x k 0 0 = 0 := by
    simp [hdiff, sharpWeight]
  have hbound := FourierCovariance.tail_mass_le_gap
    Finset.univ {0} hs (sharpWeight x) (fun k _ => sharpWeight_psd x k) hn 0 1 ht
  apply le_antisymm hbound
  norm_num [hdiff, Fin.sum_univ_two, sharpWeight, Matrix.vecMulVec_apply, hx]

example := sharpTail (3/4) (by norm_num)
example := sharpTail (-(3/4)) (by norm_num)
