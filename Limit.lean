import Bounds
noncomputable section
namespace Cyclic
open Row Finset
set_option maxHeartbeats 1000000

def pool (R : Row) : Set ℝ := {y | ∃ m : ℕ, 0 < m ∧ y ∈ values R m}

def optimum (R : Row) := sInf (pool R)

lemma populate (R : Row) (n : ℕ) : (values R n).Nonempty := by
  refine ⟨_, fun _ => 1, rfl, ?_, rfl⟩
  intro i _
  cases R <;> norm_num [ok,valid,den]

lemma pool_below (R : Row) (n : ℕ) (hn : 0 < n) : optimum R ≤ best R n := by
  have low : BddBelow (pool R) := by
    use 0
    rintro z ⟨m,_,x,_,hx,rfl⟩
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro i hi
    obtain ⟨ha,hb,hc,hd,hp⟩ := hx i (mem_range.mp hi)
    apply div_nonneg _ hp.le
    cases R <;> simp only [num] <;> positivity
  apply le_csInf (populate R n)
  intro z hz
  exact csInf_le low ⟨n,hn,hz⟩

lemma traverse {R : Row} {x : ℕ → ℝ} {m : ℕ} (hx : ∀ i < m, ok R x i) :
    Walk R (tri x 0) (tri x m) m (∑ i ∈ range m, cost R x i) := by
  induction m with
  | zero => rw [sum_range_zero]; exact .nil _
  | succ m ih =>
    rw [sum_range_succ]
    exact (ih fun i hi => hx i (by omega)).join (edge (hx m (by omega)))

lemma linkFlat (R : Row) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : 0 < a+c) :
    Walk R (a,b,c) flat 3 (bridge R (a,b,c) flat) ∧
    Walk R flat (a,b,c) 3 (bridge R flat (a,b,c)) := by
  simp only [flat,bridge]
  refine ⟨.cons (d:=1) ?_ (.cons (d:=1) ?_ (edge ?_)),
    .cons (d:=a) ?_ (.cons (d:=b) ?_ (edge ?_))⟩
  all_goals cases R <;> simp only [valid,den] <;> repeat' first | apply And.intro | assumption | positivity

theorem repeat_bound {R : Row} {y : ℝ} (hy : y ∈ pool R) :
    ∃ C : ℝ, ∀ n : ℕ, 6 ≤ n → best R n ≤ y + C/(n:ℝ) := by
  obtain ⟨m,hm,x,he,hx,rfl⟩ := hy
  let w := ∑ i ∈ range m, cost R x i
  let s := tri x 0
  have hwalk := traverse hx
  rw [he] at hwalk
  have h0 := hx 0 hm
  have hab : 0 < x 0 + x 2 := by
    cases R with
    | B => exact h0.2.2.2.2
    | A =>
      have ht := (hx (m-1) (by omega)).2.2.2.2
      simp only [den,show m-1+1=m by omega,show m-1+3=m+2 by omega] at ht
      simp only [tri,Prod.mk.injEq] at he
      rw [he.1,he.2.2] at ht
      exact ht
  obtain ⟨exitP,enterP⟩ := linkFlat R h0.1 h0.2.1 h0.2.2.1 hab
  refine ⟨bridge R s flat + bridge R flat s + 3/2 * m, ?_⟩
  intro n hn
  let j := (n-6)/m
  let l := (n-6)%m
  have len : m*j + 3 + l + 3 = n := by
    have hh : l + m*j = n-6 := Nat.mod_add_div _ _
    omega
  have rep : Walk R s s (m*j) (w*j) := by
    have tmp : Walk R s (mulV 1 s) m w := by rw [mulV_one]; exact hwalk
    simpa only [one_pow,mulV_one] using tmp.geom (by norm_num) j
  have hb := (((rep.join exitP).join (padding R l)).join enterP).bound
  rw [len] at hb
  apply le_trans hb
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hw : 0 ≤ w := by
    apply sum_nonneg
    intro i hi
    obtain ⟨ha,hb',hc,hd,hp⟩ := hx i (mem_range.mp hi)
    apply div_nonneg _ hp.le
    cases R <;> simp only [num] <;> positivity
  have hl : (l:ℝ) ≤ (m:ℝ) := by exact_mod_cast (Nat.mod_lt (n-6) hm).le
  have hj : (m:ℝ) * j ≤ n := by exact_mod_cast (show m*j ≤ n by omega)
  have hprod : w*j ≤ (w/m)*(n:ℝ) := by
    calc
      _ = (w/m) * ((m:ℝ)*j) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hj (div_nonneg hw hm0.le)
  change w*j + bridge R s flat + 3/2*l + bridge R flat s ≤
    w/(m:ℝ)*n + (bridge R s flat + bridge R flat s + 3/2*m)
  linarith only [hl,hprod]

theorem convergence (R : Row) : Converges R (optimum R) := by
  intro ε hε
  have hp : (pool R).Nonempty := by
    obtain ⟨y,hy⟩ := populate R 1
    exact ⟨y,1,by decide,hy⟩
  have hs : ∃ y ∈ pool R, y < optimum R + ε/2 := by
    by_contra! bad
    have low : optimum R + ε/2 ≤ optimum R := le_csInf hp bad
    linarith
  obtain ⟨y,hy,hy'⟩ := hs
  obtain ⟨C,hC⟩ := repeat_bound hy
  obtain ⟨k,hk⟩ := exists_nat_gt (C/(ε/2))
  refine ⟨k+6, ?_⟩
  intro n hn
  have h6 : 6 ≤ n := by omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have hc : C/(n:ℝ) < ε/2 := by
    rw [div_lt_iff₀ hn0,mul_comm]
    exact (div_lt_iff₀ (by positivity : (0:ℝ) < ε/2)).mp (lt_of_lt_of_le hk hkn)
  have h1 := pool_below R n (by omega)
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith [hC n h6]

theorem optA : optimum A ≤ 1.484052 := limit_le bound_A (convergence A)
theorem optB : optimum B ≤ 1.483014 := limit_le bound_B (convergence B)

#print axioms convergence
#print axioms optA
#print axioms optB
end Cyclic
