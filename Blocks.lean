import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Range

noncomputable section

/- Cyclic words are stored with their first three entries repeated at the end.
   A walk traverses one four-entry window per edge. -/
namespace Cyclic
open Finset
set_option maxHeartbeats 1800000

inductive Row where
  | A | B
open Row

def den : Row → ℝ → ℝ → ℝ → ℝ → ℝ
  | A, _, b, _, d => b+d
  | B, a, _, c, _ => a+c

def num : Row → ℝ → ℝ → ℝ → ℝ → ℝ
  | A, a, b, c, _ => a+b+c
  | B, a, b, _, d => a+b+d

def f (R : Row) (a b c d : ℝ) := num R a b c d / den R a b c d

def valid (R : Row) (a b c d : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 < den R a b c d

def cost (R : Row) (x : ℕ → ℝ) (i : ℕ) :=
  f R (x i) (x (i+1)) (x (i+2)) (x (i+3))

def ok (R : Row) (x : ℕ → ℝ) (i : ℕ) :=
  valid R (x i) (x (i+1)) (x (i+2)) (x (i+3))

abbrev V := ℝ × ℝ × ℝ
def tri (x : ℕ → ℝ) (n : ℕ) : V := (x n,x (n+1),x (n+2))

def values (R : Row) (n : ℕ) : Set ℝ :=
  {w | ∃ x : ℕ → ℝ, tri x n = tri x 0 ∧ (∀ i < n, ok R x i) ∧
    w = (∑ i ∈ range n, cost R x i) / (n:ℝ)}

def best (R : Row) (n : ℕ) : ℝ := sInf (values R n)

theorem bounded (R : Row) (n : ℕ) : BddBelow (values R n) := by
  use 0
  rintro w ⟨x,_,hx,rfl⟩
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro i hi
  obtain ⟨ha,hb,hc,hd,hp⟩ := hx i (mem_range.mp hi)
  apply div_nonneg _ hp.le
  cases R <;> simp only [num] <;> positivity

inductive Walk (R : Row) : V → V → ℕ → ℝ → Prop where
  | nil (s : V) : Walk R s s 0 0
  | cons {a b c d : ℝ} {t n w} (h : valid R a b c d)
      (tail : Walk R (b,c,d) t n w) :
      Walk R (a,b,c) t (n+1) (f R a b c d + w)

variable {R : Row} {s t u : V} {n m : ℕ} {w z : ℝ}

lemma Walk.join (p : Walk R s t n w) (q : Walk R t u m z) :
    Walk R s u (n+m) (w+z) := by
  induction p with
  | nil => simpa using q
  | cons h _ ih =>
    rw [Nat.succ_add, add_assoc]
    exact .cons h (ih q)

lemma edge {a b c d : ℝ} (h : valid R a b c d) :
    Walk R (a,b,c) (b,c,d) 1 (f R a b c d) := by
  simpa using Walk.cons h (Walk.nil (b,c,d))

lemma Walk.realize (p : Walk R s t n w) :
    ∃ x, tri x 0 = s ∧ tri x n = t ∧ (∀ i < n, ok R x i) ∧
      w = ∑ i ∈ range n, cost R x i := by
  induction p with
  | nil s =>
    refine ⟨fun i => if i = 0 then s.1 else if i = 1 then s.2.1 else s.2.2, ?_⟩
    simp [tri]
  | @cons a b c d t n w h _ ih =>
    obtain ⟨x,h0,hn,hx,hw⟩ := ih
    simp only [tri, Prod.mk.injEq] at h0
    obtain ⟨rfl,rfl,rfl⟩ := h0
    let y : ℕ → ℝ := fun i => match i with
      | 0 => a
      | j+1 => x j
    refine ⟨y,rfl,hn,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact h
      | succ j => exact hx j (Nat.lt_of_succ_lt_succ hi)
    · rw [sum_range_succ', add_comm, hw]
      rfl

theorem Walk.bound (p : Walk R s s n w) : best R n ≤ w / (n:ℝ) := by
  obtain ⟨x,h0,hn,hx,hw⟩ := p.realize
  exact csInf_le (bounded R n) ⟨x,hn.trans h0.symm,hx,by rw [hw]⟩

def mulV (a : ℝ) (s : V) : V := (a*s.1,a*s.2.1,a*s.2.2)

lemma scale_cost (R : Row) (a b c d k : ℝ) (hk : 0 < k) :
    f R (k*a) (k*b) (k*c) (k*d) = f R a b c d := by
  cases R <;> simp only [f, num, den, ← mul_add, mul_div_mul_left _ _ hk.ne']

lemma Walk.scale (p : Walk R s t n w) {k : ℝ} (hk : 0 < k) :
    Walk R (mulV k s) (mulV k t) n w := by
  induction p with
  | nil => exact .nil _
  | @cons a b c d t n w h _ ih =>
    rw [← scale_cost R a b c d k hk]
    apply Walk.cons (d := k*d) _ ih
    obtain ⟨ha,hb,hc,hd,hp⟩ := h
    refine ⟨by positivity, by positivity, by positivity, by positivity, ?_⟩
    cases R <;> simp only [den, ← mul_add] at hp ⊢ <;> exact mul_pos hk hp

lemma mulV_one (s : V) : mulV 1 s = s := by simp [mulV]
lemma mulV_mul (a b : ℝ) (s : V) : mulV a (mulV b s) = mulV (a*b) s := by
  simp [mulV,mul_assoc]

lemma Walk.geom {k : ℝ} (p : Walk R s (mulV k s) n w) (hk : 0 < k) (j : ℕ) :
    Walk R s (mulV (k^j) s) (n*j) (w*j) := by
  induction j with
  | zero => simp only [pow_zero, mulV_one, mul_zero, Nat.cast_zero]; exact .nil _
  | succ j ih =>
    have h := ih.join (p.scale (pow_pos hk j))
    rw [mulV_mul, ← pow_succ] at h
    simpa only [Nat.mul_succ, Nat.cast_succ, mul_add, mul_one] using h

def P (b : ℝ) : V := (1,b,0)
def D (r : ℝ) : V := (1,r,r^2)
def flat : V := (1,1,1)
def sparse (R : Row) (b v : ℝ) :=
  f R 1 b 0 0 + (f R b 0 0 v + (f R 0 0 v (v*b) + f R 0 v (v*b) 0))
def dense (R : Row) (r : ℝ) := f R 1 r (r^2) (r*r^2)
def bridge (R : Row) (s t : V) :=
  f R s.1 s.2.1 s.2.2 t.1 + (f R s.2.1 s.2.2 t.1 t.2.1 +
    f R s.2.2 t.1 t.2.1 t.2.2)

variable {b r v : ℝ}

lemma sparseWalk (R : Row) (hb : 0 < b) (hv : 0 < v) :
    Walk R (P b) (mulV v (P b)) 4 (sparse R b v) := by
  simp only [sparse, P, mulV, mul_zero, mul_one]
  refine .cons (d:=0) ?_ (.cons (d:=v) ?_ (.cons (d:=v*b) ?_ (edge ?_)))
  all_goals cases R <;> simp only [valid,den] <;> repeat' first | apply And.intro | positivity

lemma denseWalk (R : Row) (hr : 0 < r) :
    Walk R (D r) (mulV r (D r)) 1 (dense R r) := by
  simp only [dense,D,mulV,mul_one,← sq]
  apply edge
  cases R <;> simp only [valid,den] <;> repeat' first | apply And.intro | positivity

lemma bridges (R : Row) (hb : 0 < b) (hr : 0 < r) :
    Walk R (P b) flat 3 (bridge R (P b) flat) ∧
    Walk R flat (D r) 3 (bridge R flat (D r)) ∧
    Walk R (D r) (P b) 3 (bridge R (D r) (P b)) := by
  simp only [P,D,flat,bridge]
  refine ⟨.cons (d:=1) ?_ (.cons (d:=1) ?_ (edge ?_)),
    .cons (d:=1) ?_ (.cons (d:=r) ?_ (edge ?_)),
    .cons (d:=1) ?_ (.cons (d:=b) ?_ (edge ?_))⟩
  all_goals cases R <;> simp only [valid,den] <;> repeat' first | apply And.intro | positivity

lemma padding (R : Row) (l : ℕ) :
    Walk R flat flat l ((3:ℝ)/2*l) := by
  have h : Walk R flat (mulV 1 flat) 1 ((3:ℝ)/2) := by
    rw [mulV_one]
    have e := edge (R:=R) (a:=1) (b:=1) (c:=1) (d:=1) (by cases R <;> norm_num [valid,den])
    cases R <;> norm_num [flat,f,num,den] at e ⊢ <;> exact e
  simpa [mulV_one] using h.geom (by norm_num) l

end Cyclic
