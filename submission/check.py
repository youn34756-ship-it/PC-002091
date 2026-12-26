"""Independent small-case consistency checks. No asymptotic inference."""
from fractions import Fraction as Q
from itertools import product
from cmath import exp, pi
from math import floor

def phase(x):
    return exp(2j*pi*float(x))

def check_dft(R):
    H = 2*R+1
    pairs = list(product(range(-R,R+1),repeat=2))
    sample = {(u,v):complex(1+u-2*v,u*v) for u,v in pairs}
    coeff = {(a,b):sum(z*phase(Q(-a*u-b*v,H)) for (u,v),z in sample.items())/H**2
             for a,b in pairs}
    for t in [None,Q(-3,7),Q(5,13),Q(0)]:
        def weight(u,v):
            return int(u*u==v*v) if t is None else phase(t*(u*u-v*v))
        direct = sum(z*weight(*uv) for uv,z in sample.items())
        expanded = sum(c*sum(phase(Q(a*u+b*v,H))*weight(u,v)
                             for u,v in pairs) for (a,b),c in coeff.items())
        assert abs(direct-expanded)<1e-9
    print('DFT and diagonal agree for',H**2,'samples')

def check_height(N):
    for j in range(37):
        t = Q(j,37)
        def sq(q,p):
            return Q(q,N)**2+(N*(q*t-p))**2
        def candidates(q):
            a = floor(q*t)
            return min(sq(q,a),sq(q,a+1))
        small = min([N*N]+[candidates(q) for q in range(1,N*N+1)])
        full = min([N*N]+[candidates(q) for q in range(1,N*N+10)])
        assert small==full
        for Y in range(1,N+1):
            if small*Y*Y<=1:
                assert any(abs(q*t-round(q*t))*N*Y<=1 for q in range(1,N//Y+1))
    print('Height tests passed at N =',N)

def check_kernel():
    for n,m in product([-7,-2,1,3,9], repeat=2):
        L = 48
        f = [Q((j*5+3)%17,10) for j in range(L)]
        K = [[1/(1+abs(Q(n*i-m*j,L)))**2/L for j in range(L)] for i in range(L)]
        C = max(max(sum(r)*abs(m) for r in K),max(sum(c)*abs(n) for c in zip(*K)))
        val = sum(K[i][j]*f[i]*f[j] for i in range(L) for j in range(L))
        assert val**2*abs(n*m) <= (C*sum(z*z for z in f))**2
    print('Schur bound passed on 25 signed frequency pairs')

if __name__=='__main__':
    check_dft(4)
    for N in (2,4,8):
        check_height(N)
    check_kernel()
    print('All finite diagnostics passed.')
