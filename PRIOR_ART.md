# What the older papers establish

**Literature check on 14 December 2026.** We found no matching or stronger published upper bound for either of the two specific summands in the material inspected. We also found no comparison that separates these constructions from the entire balanced sequence (7) model. This is a bounded search result. It does not establish priority.

## The two rows in this repository

[Boarder and Daykin (1973)](https://doi.org/10.1017/S0013091500009949) allow zeros in the cyclic word and require positive denominators. Their notation concatenates the letters of a linear sum. In their [original article](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/ADB86387060B550AF598DA019FAA5329/S0013091500009949a.pdf/inequalities_for_certain_cyclic_sums_ii.pdf), see pp. 209, 213–214 and 216.

- Table 2 prints 1.48408 for $(a+b+c)/(b+d)$ and 1.48306 for $(a+b+d)/(a+c)$.
- The authors suggest sharpness after Lemma 5. This is a tentative statement about the table as a whole.
- The dense and sparse geometric segments, the paired support pattern and the balance of exponential scales all come from the original article.
- The comparison in this repository concerns the interior formula for sequence (7) with Eq. (13). Varying the ratio inside each pair independently of the ratio between pairs yields a strictly smaller mean. The finite proof accounts for every transition.
- The proof does not assert that these are two named conjectures, that either has remained open continuously, or that the new bounds are exact.

## A different question about length

An earlier investigation also examined the general monotonicity suggestion after Lemma 2 on p. 212. For one family, the exact infima follow from earlier results. We exclude this observation from the main result.

For $h\ge1$, take the infimum $J_n(h)$ of the **sum** with summand

$$
\frac{x_{i+h}+x_{i+2h+1}}{x_i+x_{i+h}+x_{i+2h+1}}.
$$

At $m=3h+1$, the two offsets are opposite. Ordering the cycle by multiples of $h$ is a permutation since $\gcd(h,m)=1$. The sum becomes

$$
m-\sum_i\frac{y_i}{y_{i-1}+y_i+y_{i+1}}.
$$

[Daykin (1971), Eq. (5) and Section 3](https://doi.org/10.1017/S0013091500026985) give the sharp upper bound $\lfloor m/2\rfloor$ for the subtracted sum. Hence $J_m(h)=\lceil m/2\rceil$.

At $n=3h+2$, order the cycle by multiples of $s=2h+1$. We have $3s=2n-1$ and $2s\equiv h\pmod n$. Thus this is a permutation and the summand becomes $(b+c)/(a+b+c)$. [Boarder and Daykin (1973), Theorem 1, p. 213](https://doi.org/10.1017/S0013091500009949) give $J_n(h)=2$. In particular $J_7(2)=4$ and $J_8(2)=2$. The drop can therefore grow without bound as the offsets vary.

The reindexing above is our deduction. We did not find an explicit attribution for this exact pairing of lengths. The two sharp ingredients predate this project. This argument uses the cited theorems and is outside the Lean files for the two Table 2 rows.

## Other work checked

| Source | Relation to the two rows |
|---|---|
| [Baston (1974)](https://doi.org/10.1017/S0013091500010221) | Examines other estimates of the 1973 paper and uses sums over consecutive intervals. |
| [Sadov (2015), Remark 3.1](https://arxiv.org/pdf/1509.01578) | Compares an asymptotic construction with the $a/(b+c+d)$ entry. Its denominator has three consecutive terms. |
| [Czarnecki and Kiciński (2020)](https://arxiv.org/abs/2004.08882) | Studies exponents and permutations in cyclic inequalities. |
| [Sadov (2021)](https://arxiv.org/abs/2106.10877) | Studies graphic sums with maximum or minimum denominators. |
| [Sadov (2022), p. 6](https://arxiv.org/pdf/2212.05968) | Revisits the row $a/(b+c+d)$ and related generalizations. |
| [Sheremet (2026)](https://arxiv.org/abs/2606.05504) | Studies stability of the equal point and a global constant across Shapiro–Diananda sums with consecutive denominators. |

We searched by DOI, title, author, both row labels, the old and new decimal pairs, and variants of “cyclic sums” and “nonconsecutive denominators”. We compared the journal's cited-by list, [OpenAlex](https://openalex.org/W2135169730), [OpenCitations](https://opencitations.net/index/api/v2/citations/doi:10.1017/s0013091500009949), Semantic Scholar, arXiv full-text search and public GitHub searches. Citation counts overlap. An OpenAlex follow-up hit a rate limit.

Coverage remains incomplete. The search did not locate the full 1972 Reading thesis by J. C. Boarder. For several older works we could check only metadata, previews or abstracts. These include [Diananda](https://doi.org/10.1017/S0305004100047484), [Elbert](https://doi.org/10.1007/BF02276104), [Godunova and Levin](https://doi.org/10.1007/BF01147447), [Clausing](https://doi.org/10.1007/978-3-0348-7565-3_3), [Mitrinović, Pečarić and Fink](https://doi.org/10.1007/978-94-017-1043-5_16), and [Fink](https://doi.org/10.1007/978-94-015-9086-0_13). Equivalent results may use different notation or occur in unindexed sources.
