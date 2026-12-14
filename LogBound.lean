import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Cyclic
open Set
set_option maxHeartbeats 1600000

def lo (x : ℝ) := (x-1)*(10*x^2+19*x+1)/(3*x*(x^2+6*x+3))
def hi (x : ℝ) := (x-1)*(x^2+19*x+10)/(3*(3*x^2+6*x+1))
def gap (x : ℝ) := Real.log x - lo x
def slope (x : ℝ) := (x-1)^5/(x^2*(x^2+6*x+3)^2)

lemma differentiates {x : ℝ} (hx : 0 < x) : HasDerivAt gap (slope x) x := by
  have i := hasDerivAt_id' x
  have a := (i.sub_const 1).mul ((((i.pow 2).const_mul 10).add (i.const_mul 19)).add_const 1)
  have b := (i.const_mul 3).mul (((i.pow 2).add (i.const_mul 6)).add_const 3)
  have d := a.div b (by simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply]; positivity)
  have e := (Real.hasDerivAt_log hx.ne').sub d
  convert e using 1
  · funext z; rfl
  simp only [slope,Pi.mul_apply,Pi.pow_apply,Pi.add_apply]
  norm_num
  field_simp
  ring

lemma log_lo {x : ℝ} (hx : 0 < x) : lo x ≤ Real.log x := by
  have hz : gap 1 = 0 := by norm_num [gap,lo]
  apply sub_nonneg.mp
  change 0 ≤ gap x
  rw [← hz]
  rcases le_total 1 x with h|h
  · have H : ∀ y ∈ Icc 1 x, 0 < y := fun y hy => lt_of_lt_of_le zero_lt_one hy.1
    have M : MonotoneOn gap (Icc 1 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun y hy =>
        (differentiates (H y hy)).continuousAt.continuousWithinAt)
        (fun y hy => (differentiates (H y (interior_subset hy))).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      have hp := H y (interior_subset hy)
      have hsub : 0 ≤ y-1 := sub_nonneg.mpr (show y ∈ Icc 1 x from interior_subset hy).1
      rw [(differentiates hp).deriv]
      unfold slope
      positivity
    exact M (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  · have H : ∀ y ∈ Icc x 1, 0 < y := fun y hy => lt_of_lt_of_le hx hy.1
    have M : AntitoneOn gap (Icc x 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun y hy =>
        (differentiates (H y hy)).continuousAt.continuousWithinAt)
        (fun y hy => (differentiates (H y (interior_subset hy))).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      have hp := H y (interior_subset hy)
      have hsub : y-1 ≤ 0 := sub_nonpos.mpr (show y ∈ Icc x 1 from interior_subset hy).2
      rw [(differentiates hp).deriv]
      unfold slope
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      rw [show 5 = 4+1 by rfl, pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub
    exact M (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

lemma log_hi {x : ℝ} (hx : 0 < x) : Real.log x ≤ hi x := by
  have h := log_lo (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  have e : lo x⁻¹ = -hi x := by
    unfold lo hi
    field_simp
    ring
  linarith

#print axioms log_lo
#print axioms log_hi
end Cyclic
