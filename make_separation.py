"""Generate exact polynomial identities for Separation.lean. Needs SymPy."""
from pathlib import Path
from sympy import Symbol, Rational as rat, fraction, together, expand, factor, div, QQ, Poly
x = Symbol("x")
L = (x-1)*(10*x**2+19*x+1)/(3*x*(x**2+6*x+3))
U = (x-1)*(x**2+19*x+10)/(3*(3*x**2+6*x+1))
assert (1/x-L.diff(x) - (x-1)**5/(x**2*(x**2+6*x+3)**2)).cancel() == 0
assert (L.subs(x,1/x)+U).cancel() == 0
def lean(v):
    return str(v).replace("**","^")
out = """import Bounds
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

"""
def row(name, T, s, e, D, P, centers):
    global out
    h = L if name=="A" else U
    logineq = "log_lo" if name=="A" else "log_hi"
    for phase,g,center in zip("DP",(D,P),centers):
        target = "dense "+name+" x" if phase=="D" else "sparse "+name+" x (x^4) / 4"
        num,den=fraction(factor(together(g-rat(T)-rat(s)*h)))
        if den.subs(x,1)<0:
            num,den=-num,-den
        a = rat(center)
        quotient,rem=div(num,(x-a)**2,x,domain=QQ)
        assert all(i>0 for i in Poly(quotient,x).all_coeffs()+Poly(rem,x).all_coeffs())
        assert expand(num - ((x-a)**2*quotient + rem)) == 0
        print(name+phase, "center",a,"rational denominator",den)
        out += f"""lemma support_{name}{phase} {{x : ℝ}} (hx : 0 < x) :
    {T} + ({s}) * Real.log x ≤ {target} := by
  have identity : {target} - ({T} + ({s}) * {e} x) =
      ((x - {a})^2 * ({lean(quotient)}) +
       ({lean(rem)})) / ({lean(den)}) := by
    unfold {"dense" if phase=="D" else "sparse"} f {e}
    simp only [num,den]
    field_simp
    ring
  have h : 0 ≤ {target} - ({T} + ({s}) * {e} x) := by
    rw [identity]
    positivity
  linarith only [h,{logineq} hx]

"""
    out+=f"""theorem original_{name} {{x y t : ℝ}} (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hbal : t*Real.log x + (1-t)*Real.log y = 0) : {T} ≤ original {name} x y t := by
  have d := mul_le_mul_of_nonneg_left (support_{name}D hx) ht
  have p := mul_le_mul_of_nonneg_left (support_{name}P hy) (sub_nonneg.mpr hu)
  unfold original
  linarith only [d,p,hbal]

theorem separation_{name} {{x y t : ℝ}} (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hbal : t*Real.log x + (1-t)*Real.log y = 0)
    (n : ℕ) (hn : 100000 ≤ n) : best {name} n < original {name} x y t := by
  have h0 : (100000:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have small : (2:ℝ)/n ≤ (2:ℝ)/100000 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h0
  linarith only [bound_{name} n (by omega),small,original_{name} hx hy ht hu hbal]

#print axioms separation_{name}

"""

row("A","1.484075","-1.3214","lo", 1/x+1/(1+x*x), (2+2/x+x+1/x**3)/4,
    ("1.19485","0.908985"))
row("B","1.483055","0.6944","hi", x+1/(1+x*x), (2+2*x+x**3+1/x)/4,
    ("1.180833","0.8906"))
out+="end Cyclic\n"
dest=Path(__file__).with_name("Separation.lean")
if dest.is_file():
    assert dest.read_text(encoding="utf-8")==out, "Existing proof differs from generated file"
else:
    dest.write_text(out,encoding="utf-8")
