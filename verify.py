"""Check the two cyclic means with fractions. Decimal output is for display only."""
from fractions import Fraction as Q
from decimal import Decimal, localcontext
from pathlib import Path
import json

def show(x):
    with localcontext() as ctx:
        ctx.prec = 20
        return str(Decimal(x.numerator)/Decimal(x.denominator))

def f(row,a,b,c,d):
    top,bot = (a+b+c,b+d) if row == "A" else (a+b+d,a+c)
    assert min(a,b,c,d) >= 0 and bot > 0
    return Q(top,bot)

def walk(row,x):
    return sum(f(row,*x[i:i+4]) for i in range(len(x)-3))

def ring(row,x):
    return walk(row,x+x[:3])

def check(row,t,p,q,bound,old):
    b=Q(9,10)
    r,v=t**p,t**(-q)
    assert v**p*r**q==1
    P=[1,b,0]
    D=[1,r,r*r]
    F=[1,1,1]
    dense=f(row,*D,r**3)
    sparse=walk(row,P+[0,v,v*b,0])
    assert dense==(1/r+1/(1+r*r) if row=="A" else r+1/(1+r*r))
    assert sparse==(2+2/b+b+b/v if row=="A" else 2+2*b+(v+1)/b)
    K=walk(row,P+F+D+P)
    L=4*p+q
    W=p*sparse+q*dense
    C=W/L
    assert C < bound < old-Q(5,10**6)
    assert all(K+Q(3,2)*l<=bound*(9+l)+2 for l in [0,L])
    # Check the concatenation directly at every remainder for three block counts.
    for j in range(3):
        for l in range(L):
            x=[]
            scale=Q(1)
            for _ in range(p*j):
                x.extend([scale,scale*b,0,0])
                scale*=v
            x.extend([scale,scale*b,0]+[scale]*(l+3))
            for _ in range(q*j):
                x.append(scale)
                scale*=r
            assert scale==1
            x.extend(D)
            assert len(x)==L*j+9+l
            assert ring(row,x)==W*j+K+Q(3,2)*l
    n=100000
    j,l=divmod(n-9,L)
    value=(W*j+K+Q(3,2)*l)/n
    assert value < bound+Q(2,n) < old-Q(5,10**6)
    return dict(t=str(t),p=p,q=q,L=L,r=str(r),v=str(v),b=str(b),
                sparse=str(sparse),dense=str(dense),K=str(K),K_decimal=show(K),
                rate=str(C),rate_decimal=show(C),upper_constant=str(bound),
                table=str(old),rounding_floor=str(old-Q(5,10**6)),
                direct_checks=L*3,n=n,j=j,l=l,mean=str(value),mean_decimal=show(value))

def main():
    if not __debug__:
        raise RuntimeError("Assertions must be active.")
    data=dict(A=check("A",Q(29,28),5,11,Q("1.484052"),Q("1.48408")),
              B=check("B",Q(61,59),5,14,Q("1.483014"),Q("1.48306")))
    for row in "AB":
        print(row, {k:data[row][k] for k in ("rate_decimal","K_decimal","direct_checks","n","j","l","mean_decimal")})
    target=Path(__file__).with_name("certificate.json")
    if target.exists():
        assert json.loads(target.read_text(encoding="utf-8"))==data
    else:
        target.write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    print("Exact arithmetic checks passed.")

if __name__=="__main__":
    main()
