import Blocks
noncomputable section
namespace Cyclic
open Row
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

def K (R : Row) (b r : ℝ) :=
  bridge R (P b) flat + bridge R flat (D r) + bridge R (D r) (P b)

def W (R : Row) (b v r : ℝ) (p q : ℕ) :=
  sparse R b v * p + dense R r * q

variable {b v r C : ℝ} {p q : ℕ} {R : Row}

theorem closed (R : Row) (hb : 0 < b) (hv : 0 < v) (hr : 0 < r)
    (matchScales : v^p * r^q = 1) (j l : ℕ) :
    Walk R (P b) (P b) ((4*p+q)*j + 9 + l)
      (W R b v r p q * j + K R b r + 3/2 * l) := by
  obtain ⟨h₁,h₂,h₃⟩ := bridges R hb hr
  have first := (sparseWalk R hb hv).geom hv (p*j)
  have mid := ((h₁.join (padding R l)).join h₂).scale (pow_pos hv (p*j))
  have last := ((denseWalk R hr).geom hr (q*j)).scale (pow_pos hv (p*j))
  have iden : v^(p*j) * r^(q*j) = 1 := by
    rw [pow_mul, pow_mul, ← mul_pow, matchScales, one_pow]
  rw [mulV_mul, iden, mulV_one] at last
  have path := ((first.join mid).join last).join h₃
  convert path using 1
  · ring
  · simp only [K, W, Nat.cast_mul]
    ring

theorem uniform (hb : 0 < b) (hv : 0 < v) (hr : 0 < r)
    (matchScales : v^p * r^q = 1) (hL : 0 < 4*p+q)
    (rate : W R b v r p q ≤ C * ((4*p+q : ℕ) : ℝ))
    (seam : ∀ t : ℝ, 0 ≤ t → t ≤ ((4*p+q : ℕ) : ℝ) →
       K R b r + 3/2 * t ≤ C * (9+t) + 2)
    (n : ℕ) (hn : 9 ≤ n) : best R n ≤ C + 2/(n:ℝ) := by
  let L := 4*p+q
  let j := (n-9)/L
  let l := (n-9)%L
  have hlen : (4*p+q)*j + 9 + l = n := by
    have hh : l + L*j = n-9 := Nat.mod_add_div _ _
    change L*j + 9 + l = n
    omega
  have h := (closed R hb hv hr matchScales j l).bound
  rw [hlen] at h
  apply le_trans h
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']
  have hj := mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α:=ℝ) j)
  have hl : l ≤ 4*p+q := (Nat.mod_lt (n-9) hL).le
  have hk := seam l (Nat.cast_nonneg _) (by exact_mod_cast hl)
  have hs : ((4*p+q : ℕ) : ℝ) * j + 9 + l = (n:ℝ) := by exact_mod_cast hlen
  linarith only [hj,hk,congrArg (fun t : ℝ => C*t) hs]

def Converges (R : Row) (y : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |best R n - y| < ε

theorem limit_le {y : ℝ} (bound : ∀ n : ℕ, 9 ≤ n → best R n ≤ C + 2/(n:ℝ))
    (h : Converges R y) : y ≤ C := by
  by_contra! hgt
  have hd : 0 < (y-C)/2 := by linarith
  obtain ⟨m,hm⟩ := h _ hd
  obtain ⟨l,hl⟩ := exists_nat_gt (2 / ((y-C)/2))
  let n := l + m + 9
  have hl' : 2 / ((y-C)/2) < (n:ℝ) :=
    lt_of_lt_of_le hl (by exact_mod_cast (show l ≤ n by dsimp [n]; omega))
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by dsimp [n]; omega)
  have ht : 2 / (n:ℝ) < (y-C)/2 := by
    rw [div_lt_iff₀ hn, mul_comm]
    exact (div_lt_iff₀ hd).mp hl'
  have lo := (abs_lt.mp (hm n (by dsimp [n]; omega))).1
  have hi := bound n (by dsimp [n]; omega)
  linarith

lemma balance (t : ℝ) (ht : 0 < t) (p q : ℕ) :
    ((t^q)⁻¹)^p * (t^p)^q = 1 := by
  rw [inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm q p, inv_mul_cancel₀ (by positivity)]

theorem bound_A (n : ℕ) (hn : 9 ≤ n) : best A n ≤ 1.484052 + 2/(n:ℝ) := by
  refine uniform (b:=(9:ℝ)/10) (by norm_num) (by positivity) (by positivity)
    (balance (29/28) (by norm_num) 5 11) (by decide) ?_ ?_ n hn
  · norm_num [W,sparse,dense,f,den,num]
  · intro t _ ht
    norm_num [K,bridge,P,D,flat,f,den,num] at ht ⊢
    linarith

theorem bound_B (n : ℕ) (hn : 9 ≤ n) : best B n ≤ 1.483014 + 2/(n:ℝ) := by
  refine uniform (b:=(9:ℝ)/10) (by norm_num) (by positivity) (by positivity)
    (balance (61/59) (by norm_num) 5 14) (by decide) ?_ ?_ n hn
  · norm_num [W,sparse,dense,f,den,num]
  · intro t _ ht
    norm_num [K,bridge,P,D,flat,f,den,num] at ht ⊢
    linarith

theorem refute_A {y : ℝ} (hy : (1.48408:ℝ) - 0.000005 ≤ y) : ¬ Converges A y := by
  intro h
  linarith [limit_le bound_A h]

theorem refute_B {y : ℝ} (hy : (1.48306:ℝ) - 0.000005 ≤ y) : ¬ Converges B y := by
  intro h
  linarith [limit_le bound_B h]

#print axioms bound_A
#print axioms bound_B
#print axioms refute_A
#print axioms refute_B
end Cyclic
