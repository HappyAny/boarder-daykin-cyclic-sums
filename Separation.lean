import Bounds
import LogBound
noncomputable section
namespace Cyclic
open Row
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

/- Geometric segments with ratio x on the full support, and y on the
   underlying grid of the 1100 support. The two slopes must balance. -/
def original (R : Row) (x y t : ℝ) :=
  t * dense R x + (1-t) * (sparse R y (y^4) / 4)

lemma support_AD {x : ℝ} (hx : 0 < x) :
    1.484075 + (-1.3214) * Real.log x ≤ dense A x := by
  have identity : dense A x - (1.484075 + (-1.3214) * lo x) =
      ((x - 23897/20000)^2 * (350471*x^3 + 3646905487*x^2/10000 + 30376516168517*x/400000000 + 430268828537233583/2000000000000) +
       (411896569098342951*x/32000000000000000 + 3039128839587515269953/800000000000000000000)) / (120000*x*(x^2 + 1)*(x^2 + 6*x + 3)) := by
    unfold dense f lo
    simp only [num,den]
    field_simp
    ring
  have h : 0 ≤ dense A x - (1.484075 + (-1.3214) * lo x) := by
    rw [identity]
    positivity
  linarith only [h,log_lo hx]

lemma support_AP {x : ℝ} (hx : 0 < x) :
    1.484075 + (-1.3214) * Real.log x ≤ sparse A x (x^4) / 4 := by
  have identity : sparse A x (x^4) / 4 - (1.484075 + (-1.3214) * lo x) =
      ((x - 181797/200000)^2 * (30000*x^4 + 6450101*x^3/10 + 4259965598361*x^2/4000000 + 11437635338882163*x/25000000000 + 3485504003587732343171/32000000000000000) +
       (21983930206621258746363*x/16000000000000000000000 + 3572612858574736243257798261/1280000000000000000000000000)) / (120000*x^3*(x^2 + 6*x + 3)) := by
    unfold sparse f lo
    simp only [num,den]
    field_simp
    ring
  have h : 0 ≤ sparse A x (x^4) / 4 - (1.484075 + (-1.3214) * lo x) := by
    rw [identity]
    positivity
  linarith only [h,log_lo hx]

theorem original_A {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hbal : t*Real.log x + (1-t)*Real.log y = 0) : 1.484075 ≤ original A x y t := by
  have d := mul_le_mul_of_nonneg_left (support_AD hx) ht
  have p := mul_le_mul_of_nonneg_left (support_AP hy) (sub_nonneg.mpr hu)
  unfold original
  linarith only [d,p,hbal]

theorem separation_A {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hbal : t*Real.log x + (1-t)*Real.log y = 0)
    (n : ℕ) (hn : 100000 ≤ n) : best A n < original A x y t := by
  have h0 : (100000:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have small : (2:ℝ)/n ≤ (2:ℝ)/100000 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h0
  linarith only [bound_A n (by omega),small,original_A hx hy ht hu hbal]

#print axioms separation_A

lemma support_BD {x : ℝ} (hx : 0 < x) :
    1.483055 + (0.6944) * Real.log x ≤ dense B x := by
  have identity : dense B x - (1.483055 + (0.6944) * hi x) =
      ((x - 1180833/1000000)^2 * (1661120*x^3 + 7355223831*x^2/3125 + 4420056409004647*x/3125000000 + 2462906185810173513143/3125000000000000) +
       (2827759528622804102811*x/625000000000000000000 + 77814881843530758180377876873/3125000000000000000000000000)) / (600000*(x^2 + 1)*(3*x^2 + 6*x + 1)) := by
    unfold dense f hi
    simp only [num,den]
    field_simp
    ring
  have h : 0 ≤ dense B x - (1.483055 + (0.6944) * hi x) := by
    rw [identity]
    positivity
  linarith only [h,log_hi hx]

lemma support_BP {x : ℝ} (hx : 0 < x) :
    1.483055 + (0.6944) * Real.log x ≤ sparse B x (x^4) / 4 := by
  have identity : sparse B x (x^4) / 4 - (1.483055 + (0.6944) * hi x) =
      ((x - 4453/5000)^2 * (450000*x^4 + 1701540*x^3 + 1792488643*x^2/500 + 1604134281593*x/625000 + 472714543059129/2500000000) +
       (280183666607311*x/31250000000000 + 1444528341031701039/62500000000000000)) / (600000*x*(3*x^2 + 6*x + 1)) := by
    unfold sparse f hi
    simp only [num,den]
    field_simp
    ring
  have h : 0 ≤ sparse B x (x^4) / 4 - (1.483055 + (0.6944) * hi x) := by
    rw [identity]
    positivity
  linarith only [h,log_hi hx]

theorem original_B {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hbal : t*Real.log x + (1-t)*Real.log y = 0) : 1.483055 ≤ original B x y t := by
  have d := mul_le_mul_of_nonneg_left (support_BD hx) ht
  have p := mul_le_mul_of_nonneg_left (support_BP hy) (sub_nonneg.mpr hu)
  unfold original
  linarith only [d,p,hbal]

theorem separation_B {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hbal : t*Real.log x + (1-t)*Real.log y = 0)
    (n : ℕ) (hn : 100000 ≤ n) : best B n < original B x y t := by
  have h0 : (100000:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have small : (2:ℝ)/n ≤ (2:ℝ)/100000 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h0
  linarith only [bound_B n (by omega),small,original_B hx hy ht hu hbal]

#print axioms separation_B

end Cyclic
