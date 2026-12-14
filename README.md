# Sharper upper bounds for two cyclic sums of Boarder and Daykin

[Research note (PDF)](output/pdf/cyclic-sums.pdf) · [Lean results](CyclicSums.lean) · [Prior work](PRIOR_ART.md) · [中文说明](README.zh-CN.md)

Boarder and Daykin reported two numerical estimates in [Table 2, p. 214](https://doi.org/10.1017/S0013091500009949) in 1973. A free weight within each pair of nonzero entries gives strictly smaller means. This repository contains the construction, a proof for every length $n\ge 9$, and a comparison with the whole balanced geometric model.

For a cyclic word of nonnegative reals, write $(a,b,c,d)=(x_i,x_{i+1},x_{i+2},x_{i+3})$. Each denominator must be positive. Let $m_R(n)$ be the infimum of the mean of summand $R$ over all admissible words of length $n$.

| Row | Summand | Table 2 | Lower bound on the balanced model | Upper bound on the limiting infimum |
|---|---|---:|---:|---:|
| A, abc/bd | $(a+b+c)/(b+d)$ | 1.48408 | 1.484075 | **1.484052** |
| B, abd/ac | $(a+b+d)/(a+c)$ | 1.48306 | 1.483055 | **1.483014** |

The two rightmost columns refer to different sets. The lower bounds apply to the balanced two-segment formula from sequence (7) and Eq. (13). The upper bounds apply to the unrestricted infima. For each row the limit exists and equals $\inf_{n\ge1}m_R(n)$. At every $n\ge9$, adding $2/n$ to the last column gives a valid finite upper bound. Thus every $n\ge100000$ already separates our construction from the full balanced model.

The original upper estimates remain valid. The evidence rules out their proposed asymptotic sharpness, even allowing for rounding. The exact limiting values remain undetermined here.

## Construction

One sparse block starts with the triple $(1,b,0)$ and ends at $v(1,b,0)$ in four steps. The original geometric grid forces $v=b^4$. Set $b=9/10$ and let $v$ vary independently. A dense step multiplies the triple $(1,r,r^2)$ by $r$. Use $p=5$, $v=t^{-q}$ and $r=t^p$.

| Row | $t$ | $q$ | Steps per repeat | Constructed mean at $n=100000$ |
|---|---:|---:|---:|---:|
| A | 29/28 | 11 | 31 | 1.4840668831 |
| B | 61/59 | 14 | 34 | 1.4830300503 |

The scale returns to one because $v^p r^q=1$. Nine extra steps connect the two parts through the triple $(1,1,1)$ and close the cycle. Extra ones fill any remaining length. The [note](paper.tex) gives the costs and the four polynomial certificates.

## Reproduce the results

Run the following commands from the repository root. The first check uses only the Python standard library. It evaluates 195 short cycles window by window and checks the long examples by exact block counts.

```sh
python verify.py
```

To regenerate the polynomial identities in memory and compare them with [Separation.lean](Separation.lean), use Python with SymPy.

```sh
python -m pip install -r requirements.txt
python make_separation.py
```

The Lean proof does not call Python. Install Lean through [elan](https://github.com/leanprover/elan). The toolchain file selects Lean 4.36.0. The manifest pins [Mathlib](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and its dependencies.

```sh
lake exe cache get
python check.py
```

If you already have the pinned Lake packages and compiled Mathlib objects, run `python check.py --packages /path/to/.lake/packages`. This serial check writes its own objects to `.lake/verification`. It verifies the dependency revisions and inspects all 11 axiom reports. The expected dependencies are `propext`, `Classical.choice`, and `Quot.sound`. See the [verification output](verification.txt).

| File | Result |
|---|---|
| [Blocks.lean](Blocks.lean) | Valid windows, walks, realization by cyclic words and scale invariance |
| [Bounds.lean](Bounds.lean) | Finite bounds with every transition included |
| [Limit.lean](Limit.lean) | Existence of both limits and the unrestricted upper bounds |
| [LogBound.lean](LogBound.lean) | Rational bounds for the logarithm |
| [Separation.lean](Separation.lean) | Two supporting lines and four polynomial identities for the balanced model |

Run `bash build.sh` with pdfLaTeX and REVTeX 4.2 to typeset the paper. The script renders previews if Poppler is available.

## Scope and provenance

This is an AI-assisted research note with machine-checked mathematics. It has not undergone peer review. The literature check covers the sources listed in [PRIOR_ART.md](PRIOR_ART.md) through 14 December 2026. We make no priority claim. The historical interpretation and the mapping of the published notation to the definitions require human review.

The code and formal proofs use [GPL-3.0-only](LICENSE). Third-party materials retain their own licenses.
