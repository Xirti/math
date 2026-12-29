#!/usr/bin/env python3
"""Exact, standalone certificate for the finite data in Two independent regulators.

Python 3.8+; no network and no nonstandard packages. Point counts enumerate
square roots of the defining right side; no Frobenius/point-count library.
This verifies finite algebra, not the analytic or motivic proofs.
"""
from collections import Counter
from itertools import product
from math import isqrt


def trim(f, p):
    f = [a % p for a in f]
    while f and not f[-1]:
        f.pop()
    return f


def gcd_mod(f, g, p):
    f, g = trim(f, p), trim(g, p)
    while g:
        r = f[:]
        while len(r) >= len(g):
            c = r[-1] * pow(g[-1], -1, p) % p
            k = len(r) - len(g)
            for j, a in enumerate(g):
                r[k + j] -= c * a
            r = trim(r, p)
        f, g = g, r
    return [(a * pow(f[-1], -1, p)) % p for a in f]


def counts(p, t, e):
    """Use pairs (a,b)=a+b*sqrt(d) and count the square-root fibres."""
    d = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)
    elems = list(product(range(p), range(p) if e == 2 else [0]))

    def mul(x, y):
        a, b = x
        c, h = y
        return (a*c + d*b*h) % p, (a*h + b*c) % p

    def add_integer(x, k):
        return (x[0] + k) % p, x[1]

    def f(x):
        # The original model completed to a square: h^2 + 4 h k,
        # h=x(x-1), k=x^3+t x^2-(t+1)x+1.
        h = mul(x, add_integer(x, -1))
        k = add_integer(mul(add_integer(mul(add_integer(x, t), x), -t-1), x), 1)
        four_k = mul((4, 0), k)
        return mul(h, ((h[0] + four_k[0]) % p, (h[1] + four_k[1]) % p))

    nroots = Counter(mul(y, y) for y in elems)
    return 1 + sum(nroots[f(x)] for x in elems)


def verify(p, t, expected):
    T = 4*t+1
    # Coefficients in order of increasing exponent, from
    # f_T=T*x^2*(x-1)^2+4*x*(x-1)*(x^3-x+1).
    coeff = [0, -4, T+8, -2*T-4, T-4, 4]
    deriv = [k*coeff[k] for k in range(1, len(coeff))]
    assert coeff[-1] % p and gcd_mod(coeff, deriv, p) == [1]
    n1, n2 = (counts(p, t, e) for e in (1, 2))
    s = p+1-n1
    numerator = s*s+n2-p*p-1
    assert numerator % 2 == 0
    b = numerator // 2
    D, N = s*s-4*(b-2*p), (b+2*p)**2-4*p*s*s
    row = n1, n2, s, b, D, N
    assert row == expected and b % p
    assert all(v > 0 and isqrt(v)**2 != v for v in (D, N))
    # Both roots of beta^2-s beta+b-2p lie strictly inside (-2sqrt(p),2sqrt(p)).
    A = 16*p - s*s - D
    assert A > 0 and A*A > 4*s*s*D
    print(f"{p:2} {t:2}  {n1:2} {n2:3}  {s:2} {b:2}   {D:2} {N:3}")


def main():
    print(" p  t  N1  N2   s  b    D   N")
    verify(3, 1, (5, 13, -1, 2, 17, 52))
    verify(7, 3, (7, 61, 1, 6, 33, 372))
    verify(11, 3, (15, 117, -3, 2, 89, 180))
    # Distinct real quadratic fields in each of the two CRT pairs.
    assert isqrt(33*89)**2 != 33*89 and isqrt(17*33)**2 != 17*33
    assert 3 % 7 == 3 and 3 % 11 == 3 and 77 == 7*11
    assert 10 % 3 == 1 and 10 % 7 == 3 and 21 == 3*7
    # Build the limiting matrix by columns, in the order log|z|,log|z-1|,1.
    v0, v1, vi = (1, 0, 0), (1, 2, 1), (0, 0, 1)
    A = [(r-a, r-b, 2*(a+b+r)) for a, b, r in zip(v0, v1, vi)]
    (a,b,c), (d,e,f), (g,h,i) = A
    det = a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    assert A == [(-1, -1, 4), (0, -2, 4), (1, 0, 4)] and det == 12
    print(f"annular matrix without pi: {A}; determinant = {det}")
    print("PASS: reduction smoothness, direct counts, field data and leading matrix.")


if __name__ == "__main__":
    main()
