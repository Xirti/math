# Two independent regulators in a genus-two pencil

[Research index](../README.md) · [Read the manuscript (PDF)](two-regulators.pdf)

**KeSuu — preliminary manuscript, 29 December 2026**

This research and manuscript were developed with AI assistance. This edition has not been peer reviewed. It is a research draft and makes no claim of priority.

## Contents

- [`two-regulators.pdf`](two-regulators.pdf) — six-page manuscript.
- [`two-regulators.tex`](two-regulators.tex) — complete LaTeX source, including references.
- [`verify_reductions.py`](verify_reductions.py) — standalone verification of the finite-field computations (Python 3.8+, standard library only).

## Main results and their scope

The paper addresses the expectation in L. A’Campo, H. Bekki and A. Horawa, [*On a rank-two case of Beilinson’s conjecture*, arXiv:2612.03407v1](https://arxiv.org/abs/2612.03407v1), §1.9(2), p. 8.

1. For the explicit matrix in ABH, Theorem 5.5, p. 39, the determinant is asymptotic to 12π³(log T)⁵/T³, with relative error O(1/log T), where T = 4t + 1. The coefficient is for ordinary Euclidean area, row multipliers (1, 2 Re z, |z|²), and columns (log|z|, log|z−1|, 1) on the specified completed-square equation.
2. For every sufficiently large positive integer t, the two Scholl-integral classes in the standard motive have independent real regulators and the **rational** Picard number is one. The classes are also independent in the rational motivic cohomology of the generic fibre over ℚ(t).
3. On the two progressions t ≡ 3 (mod 77) and t ≡ 10 (mod 21), the **geometric** endomorphism ring is ℤ. In particular, those Jacobians are absolutely simple.

The asymptotic does not provide a closed formula for all parameters, nor an effective threshold. The paper does not establish an exact motivic rank or lattice index, a formula for L″, or the equivariant Tamagawa number conjecture.

For the integrality and Picard-number argument, see [A. J. Scholl, *Integral elements in K-theory and products of modular curves*, Theorem 1.1.6(i),(iii)](https://www.dpmms.cam.ac.uk/~ajs1005/preprints/k1.pdf#page=4).

## Reproduction

A standard TeX Live installation with pdfLaTeX, Latin Modern, AMS mathematical packages, geometry, microtype, booktabs, xcolor and hyperref is sufficient.

```sh
pdflatex -interaction=nonstopmode -halt-on-error two-regulators.tex
pdflatex -interaction=nonstopmode -halt-on-error two-regulators.tex
python3 verify_reductions.py
```

The script verifies good reduction by polynomial gcd, counts square roots above each x by exhaustive enumeration over the two finite fields, and checks the real-field discriminants, negative discriminants in both embeddings, nonsquare norms, congruence classes and leading matrix. The expected output is:

```text
 p  t  N1  N2   s  b    D   N
 3  1   5  13  -1  2   17  52
 7  3   7  61   1  6   33 372
11  3  15 117  -3  2   89 180
annular matrix without pi: [(-1, -1, 4), (0, -2, 4), (1, 0, 4)]; determinant = 12
PASS: reduction smoothness, direct counts, field data and leading matrix.
```

The included certificate was executed successfully. The final PDF was compiled twice with pdfTeX 1.40.26, with no unresolved cross-references or overfull boxes, and all six pages were inspected. Computational checks verify only the finite data, not the analytic or motivic proofs.

## File integrity (SHA-256)

- PDF: `d68bef4379283421de6aaa3e2a64e3ef841abd813cf6eee78420b99f9a1e15fa`
- TeX: `fc564e35977d329c9e8bdab0bc08a3f273b31daccd51108313afab535f9553ba`
- Python certificate: `3c8cd4733475ec6ebef96ea37fdeabbb374513347dc9683293def00994b298d6`

The PDF checksum identifies the included artifact; timestamps may change when rebuilding. The archive contains no third-party source PDFs or build artifacts.
