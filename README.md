# Hanlon–Moon–Park Conjecture 6.3: Cycles are Granular

**Complete resolution of Conjecture 6.3 of Hanlon, Moon, and Park**, *On the Homology of 2-Step Nilpotent Lie Algebras Indexed by Trees*, arXiv:2612.37901v1 (December 22, 2026).

**Sole human author:** Pranav Bijwe (MIT License). See the transparent AI disclosure below.

## Main theorem

For every integer $`n \ge 3`$, the cycle graph $`C_n`$ is **granular**: for every realizable weight $`\mu`$ on $`C_n`$, the weight-graded Chevalley–Eilenberg homology $`H_*^\mu(C_n)`$ is concentrated in at most one homological degree.

Moreover, for every basic weight $`\mu \in \{1,2\}^n`$, putting $`S = \sum_i \mu_i`$, the homology is concentrated in degree

```math
F(S) = \left\lfloor \frac{2S+1}{3} \right\rfloor
```

with exact dimension

```math
\dim H_{F(S)}^\mu(C_n) = \begin{cases} 2, & S \equiv 0 \pmod 3, \\ 1, & S \not\equiv 0 \pmod 3. \end{cases}
```

Non-basic realizable weights $`\mu`$ (equivalently, weights with some $`\mu_i \in \{0,3\}`$) reduce to path weights on $`P_{n-1}`$ and are granular by Theorem 3.2 of arXiv:2612.37901v1 (paths are spiders).

## 10-line proof summary

1. Let $`W_n`$ be the weight set with endpoints in $`\{0,1,2\}`$ and internal entries in $`\{1,2\}`$.
2. **Lemma 1 (Euler coefficients):** For the path Euler polynomial $`\chi_n = \prod_i (1-z_i)\prod_{i<n}(1-z_i z_{i+1})`$, the coefficient at $`a \in W_n`$ is $`0`$ if $`\sigma(a) \equiv 2 \pmod 3`$, and $`(-1)^{F(\sigma(a))}`$ otherwise. Induct using $`(1-z_1)(1-z_1z_2)\chi_{n-1}`$.
3. **Lemma 2 (path homology degrees):** For $`a \in W_n`$, $`H_*^a(P_n)=0`$ if $`\sigma(a)\equiv 2 \pmod 3`$, and otherwise is one-dimensional in degree $`F(\sigma(a))`$.
4. For $`a_1 = 0`$, the weight complex of $`P_n`$ is literally a $`P_{n-1}`$ weight complex.
5. For $`a_1 = 2`$, right-wedging by $`x_1 \wedge e_1`$ gives a degree-$`2`$ chain isomorphism to $`P_{n-1}`$.
6. For $`a_1 = 1`$, right-wedging by $`e_1`$ embeds $`C_{*-1}^{a^1}(P_{n-1})`$ as a subcomplex with quotient $`C_{*-1}^{a^0}(P_{n-1})`$.
7. The resulting long exact sequence, together with $`F(\sigma-2)+1=F(\sigma)`$ when $`\sigma\equiv 0`$ and $`F(\sigma-1)+1=F(\sigma)`$ when $`\sigma\equiv 1`$, proves Lemma 2 by induction.
8. Non-basic weights on $`C_n`$: $`\mu_i = 0`$ deletes vertex $`i`$ and its incident edges, giving a path $`P_{n-1}`$; $`\mu_i = 3`$ factors out $`x_i \wedge y_{i-1,i} \wedge y_{i,i+1}`$ by right-wedging, again giving a path $`P_{n-1}`$.
9. **Basic weights $`\mu \in \{1,2\}^n`$:** cutting $`e_n`$ gives the short exact sequence of chain complexes $`0 \to C_{*-1}^{\nu}(P_n) \to C_*^\mu(C_n) \to C_*^\mu(P_n) \to 0`$, where $`\nu`$ decrements the two endpoints of $`\mu`$.
10. In residue $`S\equiv 0 \pmod 3`$ both outer terms are one-dimensional in the same degree because $`F(3k-2)+1 = 2k = F(3k)`$; otherwise one outer term vanishes. This gives the dimension formula and granularity.

## Verification summary

All checks are exact and reproducible offline.

| Check | Scope | Result |
| --- | --- | --- |
| Lean 4.37.1 standalone audit | `lean/HanlonCyclesGranular.lean`, zero Mathlib | PASS: 0 warnings, 0 sorry, 0 custom axioms, 0 `native_decide` |
| Lean 4 formalized pillars | `F` identities, Lemma 1 on all $`W_n`$, Lemma 2, basic cycle formula, non-basic reductions, `cycles_are_granular`, $`\partial^2=0`$ and right-wedge map on $`P_4,C_3`$ | All proved for arbitrary $`n \ge 3`$ |
| Exact rational verifier | `verify/verify_hanlon_cycles.py`, pure `fractions.Fraction`, zero floats | PASS in ~0.6 s |
| Lemma 1 and Lemma 2 | All `1,146` weights of $`W_n`$, $`n = 1,\dots,8`$ | PASS |
| Exhaustive cycle homology | All realizable weights of $`C_3,\dots,C_7`$ (`40, 134, 464, 1582, 5408`) | PASS |
| Larger cycles | $`C_8, C_9, C_{10}`$ basic and non-basic spot checks | PASS |
| Red-beam controls | 7 planted-error and positive controls | All PASS |

The seven controls include a non-granular 6-vertex dog-bone tree, a granular subdivided dog-bone, a non-granular 8-vertex tree, the broken $`W_n`$ hypothesis $`P_3(1,0,1)`$, a perturbed $`F(s)=\lfloor 2s/3\rfloor`$, a perturbed mod-3 dimension rule, and a wrong left-wedge chain-map sign.

## Reproduce

```bash
bash verify/replay.sh
```

This runs the deterministic Lean 4 audit (strict warnings, `autoImplicit false`, bounded axioms) and the standalone exact verifier; it exits `0` iff all checks pass.

## Repository layout

- `PROOF.md` — complete publication-grade proof.
- `README.md` — overview, main theorem, verification summary.
- `lean/HanlonCyclesGranular.lean` — zero-Mathlib Lean 4.37.1 formalization.
- `verify/verify_hanlon_cycles.py` — exact rational standalone verifier.
- `verify/audit_lean.py` — deterministic Lean audit tool.
- `verify/replay.sh` — one-command replay.

## Transparent AI disclosure

This repository was produced by a human-directed AI workflow.

- **Human author and maintainer:** Pranav Bijwe (sole human author, MIT License).
- **Gemini 4 Neon:** orchestration, isolated 5-Gate Blind Skeptical Referee verification, and chain-map/citation audit.
- **DeepSeek:** path Euler-characteristic and edge-cut short-exact-sequence proof, Lean 4 formalization, and verification packaging.

All mathematical and computational claims are self-contained and backed by the standalone Lean 4.37.1 formalization and exact, replayable verification artifacts in this repository.

## Citation

P. Hanlon, A. Moon, and G. Park, *On the Homology of 2-Step Nilpotent Lie Algebras Indexed by Trees*, arXiv:2612.37901v1 (2026), Theorem 3.2 and Conjecture 6.3.
