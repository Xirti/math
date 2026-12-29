"""Exact finite arithmetic for ETNC round 1. No L-values or motivic claims."""
from itertools import product
from fractions import Fraction as F
import platform

def mul(a,b,p=None,cyc=False):
    n=len(a); c=[0]*n
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if cyc or i+j<n:
                c[(i+j)%n]+=x*y
    return tuple(x if p is None else x%p for x in c)

def power(a,k,p=None,cyc=False):
    r=(1,)+(0,)*(len(a)-1)
    while k:
        if k%2: r=mul(r,a,p,cyc)
        a=mul(a,a,p,cyc); k//=2
    return r

def ordered(n,k): return tuple(int(i==k) for i in range(n))
print('Python',platform.python_version())
u=tuple(F(x,3) for x in (1,2,0,1,-1,0,1,-1,0))
assert power(u,3,cyc=True)==ordered(9,3)
assert any(x.denominator==3 for x in u)
assert mul(u,(u[0],*u[:0:-1]),cyc=True)==ordered(9,0)
for h in range(3):
    assert sum(0 if j%3==0 else j for j in range(h,9,3))%9==3*h
print('C9: rational group-basis u^3=g^3; u*u#=1; restriction equals generator of C3.')
c3=lambda a:2 if a%3==0 else -1
c9=lambda a:6 if a%9==0 else -3 if a%3==0 else 0
accepted=0
for s,t,a,b in product((-1,1),(-1,1),range(3),range(9)):
    nums=[1+s*c3(a-j)+t*c9(b-j) for j in range(9)]
    integral=all(x%9==0 for x in nums)
    assert integral==(s==t==1 and (a-b)%3==0)
    # with integral deflation (s=1), compares the specific Res and Defl generators
    if s==1: assert integral==(s==t and (a-b)%3==0)
    accepted+=int(integral)
assert accepted==9
print('C9: actual integer inverse Fourier coefficients for',accepted,'of 108 normalized phase tuples.')
for m in (1,2):
    n=2**m; cnt=0
    for rest in product((-1,1),repeat=n-1):
        signs=(1,)+rest
        nums=[sum(x*(-1)**((j&k).bit_count()) for j,x in enumerate(signs)) for k in range(n)]
        cnt+=all(x%n==0 for x in nums)
    assert cnt==n
    print('Normalized sign tuples integral for elementary 2-group rank',m,':',cnt,'of',2**(n-1))
for p,n in ((2,2),(3,2),(2,3),(3,3)):
    top=p**(n-1); low=p**(n-2); one=ordered(top,0)
    total=hidden=0
    for xs in product(range(p),repeat=top):
        if xs[0]==0: continue
        total+=1
        if xs[:low]==one[:low]:
            hidden+=1; assert power(xs,p,p)==one
    assert total==(p-1)*p**(top-1)
    assert hidden==p**(top-low)
    print(f'F_{p}[T]/T^{top}: {total} units; {hidden} invisible; all invisible p-powers=1.')
print('All finite assertions passed; no analytic or arithmetic ETNC identity was checked.')

