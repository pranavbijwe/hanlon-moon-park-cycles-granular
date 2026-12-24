# Proof of Conjecture 6.3 (Hanlon–Moon–Park): Cycles are Granular

**Status:** complete proof for all $`n \ge 3`$.

**Conventions.** We use exactly the definitions and conventions of arXiv:2612.37901v1 and of the locked specification. The only external input is Theorem 3.2 of arXiv:2612.37901v1 (Section 3): “Spider graphs are granular.” In particular, paths are granular for every realizable weight. No other result from the paper beyond the Chevalley–Eilenberg boundary and the weight-graded Euler characteristic product formula of Section 4.1 is used.

Let $`P_n`$ be the path on vertices $`x_1,\dots,x_n`$ with edges $`e_i = y_{i,i+1}`$ for $`1 \le i < n`$, and let $`C_n`$ be the cycle on the same vertices with the additional edge $`e_n = y_{1,n}`$. For a weight $`a`$, put $`\sigma(a) = \sum_i a_i`$ and $`F(s) = \lfloor (2s+1)/3 \rfloor`$.

## 1. Path lemma

For $`n \ge 2`$, let $`W_n`$ be the set of weights $`a = (a_1,\dots,a_n)`$ with $`a_1,a_n \in \{0,1,2\}`$ and $`a_i \in \{1,2\}`$ for $`2 \le i \le n-1`$. For $`n=1`$, let $`W_1 = \{a_1 : a_1 \in \{0,1,2\}\}`$; for $`n=2`$, let $`W_2 = \{0,1,2\}^2`$.

### Lemma 1 (Euler coefficients)

Let

```math
\chi_n(z) = \prod_{i=1}^n (1-z_i)\prod_{i=1}^{n-1}(1-z_i z_{i+1}) = \sum_a c_n(a) z^a.
```

For every $`a \in W_n`$, the coefficient $`c_n(a)`$ satisfies

```math
c_n(a) = \begin{cases} 0, & \sigma(a) \equiv 2 \pmod 3, \\ (-1)^{F(\sigma(a))}, & \sigma(a) \not\equiv 2 \pmod 3. \end{cases}
```

*Proof.* Induct on $`n`$. The bases $`n=1`$ and $`n=2`$ are immediate: $`\chi_1 = 1-z_1`$ and $`\chi_2 = (1-z_1)(1-z_2)(1-z_1z_2)`$; the nine weights of $`W_2`$ check directly.

For $`n \ge 3`$, write

```math
\chi_n(z) = (1-z_1)(1-z_1 z_2)\,\chi_{n-1}(z_2,\dots,z_n).
```

Since $`(1-z_1)(1-z_1z_2) = 1 - z_1 - z_1 z_2 + z_1^2 z_2`$, for $`a \in W_n`$ we obtain from the definition of $`c_n`$:

- If $`a_1 = 0`$, then $`c_n(a) = c_{n-1}(a_2,\dots,a_n)`$, with the same total sum $`\sigma`$.
- If $`a_1 = 2`$, then $`c_n(a) = c_{n-1}(a_2-1,a_3,\dots,a_n)`$, and the new total sum is $`\sigma - 3`$.
- If $`a_1 = 1`$, then $`c_n(a) = -c_{n-1}(a_2,\dots,a_n) - c_{n-1}(a_2-1,a_3,\dots,a_n)`$, with respective total sums $`\sigma - 1`$ and $`\sigma - 2`$.

Because $`n \ge 3`$, we have $`a_2 \in \{1,2\}`$, so $`a_2 - 1 \in \{0,1\}`$ and every tuple on the right lies in $`W_{n-1}`$, the induction range. For $`a_1 = 1`$, we check the three residue classes of $`\sigma`$ modulo $`3`$:

- If $`\sigma \equiv 0 \pmod 3`$, then only $`\sigma - 2 \not\equiv 2 \pmod 3`$ contributes, and $`(-1)^{F(\sigma-2)} = -(-1)^{F(\sigma)}`$ because $`F(\sigma) = F(\sigma-2)+1`$ for $`\sigma \equiv 0 \pmod 3`$ and $`\sigma \ge 3`$.
- If $`\sigma \equiv 1 \pmod 3`$, then only $`\sigma - 1 \not\equiv 2 \pmod 3`$ contributes, and $`(-1)^{F(\sigma-1)} = -(-1)^{F(\sigma)}`$ because $`F(\sigma) = F(\sigma-1)+1`$.
- If $`\sigma \equiv 2 \pmod 3`$, then both $`\sigma - 1`$ and $`\sigma - 2`$ are nonzero modulo $`3`$, with opposite signs because $`F(\sigma-1) = F(\sigma-2)+1`$; the two terms cancel.

This proves Lemma 1. $`\square`$

### Lemma 2 (path homology degrees)

Let $`n \ge 1`$, $`a \in W_n`$, and put $`\sigma = \sigma(a)`$.

- If $`\sigma \equiv 2 \pmod 3`$, then $`H_*^a(P_n) = 0`$.
- If $`\sigma \not\equiv 2 \pmod 3`$, then $`H_*^a(P_n)`$ is one-dimensional and concentrated in degree $`F(\sigma)`$.

*Proof.* First, $`H_*^a(P_n)`$ is concentrated in at most one homological degree by Theorem 3.2 (concentrated homology) of arXiv:2612.37901v1 (Section 3), since paths are spider graphs. The weight-graded Euler characteristic of $`C_*^a(P_n)`$ is $`c_n(a)`$ by the product formula of Section 4.1 of the paper and Lemma 1. If $`\sigma \equiv 2 \pmod 3`$, then $`c_n(a) = 0`$; a homology concentrated in at most one degree with zero Euler characteristic vanishes. This proves the first assertion.

For the second assertion, induct on $`n`$. The base cases $`n=1`$ and $`n=2`$ are checked directly on the chain complex (three weights for $`n=1`$ and nine weights for $`n=2`$). Let $`n \ge 3`$ and let $`a \in W_n`$ with $`\sigma \not\equiv 2 \pmod 3`$.

- **Case $`a_1 = 0`.** No basis element of weight $`a`$ can contain $`x_1`$ or $`e_1`$, so $`C_*^a(P_n) \cong C_*^{a'}(P_{n-1})`$ literally, where $`a' = (a_2,\dots,a_n) \in W_{n-1}`$ and $`\sigma(a') = \sigma`$. Apply induction.

- **Case $`a_1 = 2`.** Every basis element of weight $`a`$ contains $`x_1`$ and $`e_1`$. Since $`n \ge 3`$ implies $`a_2 \in \{1,2\}`$, the tuple $`a' = (a_2-1,a_3,\dots,a_n)`$ lies in $`W_{n-1}`$ with $`\sigma(a') = \sigma - 3`$. The map $`\Phi : C_{*-2}^{a'}(P_{n-1}) \to C_*^a(P_n)`$ given by $`v \mapsto x_1 \wedge e_1 \wedge v`$ an isomorphism of chain complexes commuting with $`\partial`$ on the nose: the only potentially nonzero bracket of $`x_1`$ with $`P_{n-1}`$ is $`[x_1,x_2] = e_1`$, which wedges to $`0`$ against the already present $`e_1`$, and moving a bracket past the two elements $`x_1 \wedge e_1`$ introduces $`(-1)^2 = +1`$. Induction together with $`F(\sigma-3)+2 = F(\sigma)`$ gives concentration in degree $`F(\sigma)`$ with dimension $`1`$.

- **Case $`a_1 = 1`.** Put $`a^0 = (a_2,\dots,a_n)`$ and $`a^1 = (a_2-1,a_3,\dots,a_n)`$. Since $`n \ge 3`$ implies $`a_2 \in \{1,2\}`$, both $`a^0`$ and $`a^1`$ lie in $`W_{n-1}`$. The only generators contributing $`z_1`$ are $`x_1`$ and $`e_1`$, so every basis element of weight $`a`$ contains exactly one of $`x_1`$ and $`e_1`$.

  Let $`A \subset C_*^a(P_n)`$ be the span of basis elements containing $`e_1`$. Since the boundary $`\partial`$ never deletes an existing edge generator, $`A`$ is a subcomplex. Right-wedging yields a short exact sequence of chain complexes $`0 \to C_{*-1}^{a^1}(P_{n-1}) \xrightarrow{v \mapsto v \wedge e_1} C_*^a(P_n) \xrightarrow{\pi} C_{*-1}^{a^0}(P_{n-1}) \to 0`$. The injection $`v \mapsto v \wedge e_1`$ commutes with $`\partial`$ on the nose because $`e_1`$ is central: $`\partial(v \wedge e_1) = (\partial v) \wedge e_1`$. The quotient projection $`\pi`$ sends $`v \wedge x_1 \mapsto v`$ and kills $`A`$; it commutes with $`\partial`$ because the only bracket producing an element outside $`A`$ is $`[x_1,x_2] = e_1`$, which lands in $`A`$ and vanishes modulo $`A`$.

  If $`\sigma \equiv 0 \pmod 3`$, then $`\sigma(a^0) \equiv 2 \pmod 3`$, so $`H_*^{a^0}(P_{n-1}) = 0`$ by induction, while $`\sigma(a^1) \equiv 1 \pmod 3`$; the long exact sequence gives $`H_*^a(P_n) \cong H_{*-1}^{a^1}(P_{n-1})`$, concentrated in degree $`F(\sigma-2)+1 = F(\sigma)`$ with dimension $`1`$.

  If $`\sigma \equiv 1 \pmod 3`$, then $`\sigma(a^1) \equiv 2 \pmod 3`$, so $`H_*^{a^1}(P_{n-1}) = 0`$, while $`\sigma(a^0) \equiv 0 \pmod 3`$; hence $`H_*^a(P_n) \cong H_{*-1}^{a^0}(P_{n-1})`$, concentrated in degree $`F(\sigma-1)+1 = F(\sigma)`$ with dimension $`1`$.

This completes the induction and the proof of Lemma 2. $`\square`$

## 2. Cycle graphs

### Theorem (Conjecture 6.3)

For every $`n \ge 3`$, the cycle graph $`C_n`$ is granular.

*Proof.* Let $`\mu`$ be any realizable weight on $`C_n`$. Since every vertex of $`C_n`$ has degree $`2`$ and the cycle is simple for $`n \ge 3`$, we have $`\mu_i \in \{0,1,2,3\}`$ for every $`i`$.

#### Non-basic reductions

If $`\mu_i = 0`$, no basis element of weight $`\mu`$ can contain $`x_i`$ or either edge incident to vertex $`i`$. Removing vertex $`i`$ and its two incident edges leaves a path $`P_{n-1}`$, and the weight complex $`C_*^\mu(C_n)`$ is isomorphic to the weight complex of $`P_{n-1}`$ with the restricted realizable weight. By Theorem 3.2 of arXiv:2612.37901v1, this path weight complex has concentrated homology.

If $`\mu_i = 3`$, every basis element of weight $`\mu`$ contains $`x_i`$ and both incident edges $`y_{i-1,i}`$ and $`y_{i,i+1}`$. Right-wedging gives
```math
v \longmapsto v \wedge x_i \wedge y_{i-1,i} \wedge y_{i,i+1}.
```
This is a chain isomorphism $`C_{*-3}^{\nu}(P_{n-1}) \cong C_*^\mu(C_n)`$ commuting with $`\partial`$ on the nose, where $`\nu`$ is the realizable weight on $`P_{n-1}`$ obtained from the cyclic restriction of $`\mu`$ to the remaining $`n-1`$ vertices by subtracting $`1`$ at the two neighbours of $`i`$. Indeed, the only brackets of $`x_i`$ with other vertices are $`[x_{i-1},x_i] = y_{i-1,i}`$ and $`[x_i,x_{i+1}] = y_{i,i+1}`$, both of which are already present as the last two wedged factors and therefore wedge to $`0`$. Theorem 3.2 again gives concentration.

#### Basic case $`\mu \in \{1,2\}^n`$

Cut the edge $`e_n = y_{1,n}`$. Let $`A \subset C_*^\mu(C_n)`$ be the span of basis elements containing $`e_n`$. Since $`\partial`$ never deletes an existing edge generator, $`A`$ is a subcomplex. Right-wedging $`v \mapsto v \wedge e_n`$ gives a chain isomorphism $`C_{*-1}^{\nu}(P_n) \xrightarrow{\sim} A`$ commuting with $`\partial`$ on the nose, because $`e_n`$ is central and the bracket $`[x_1,x_n]_{C_n} = e_n`$ wedges to $`0`$ against $`e_n`$ and matches $`[x_1,x_n]_{P_n} = 0`$. The quotient projection $`\pi : C_*^\mu(C_n) \to C_*^\mu(P_n)`$ killing $`A`$ is a chain map because $`[x_1,x_n]_{C_n} = e_n \in A`$ vanishes modulo $`A`$. Hence there is a short exact sequence of chain complexes
```math
0 \longrightarrow C_{*-1}^{\nu}(P_n) \xrightarrow{\;v \,\mapsto\, v \wedge e_n\;} C_*^\mu(C_n) \xrightarrow{\;\pi\;} C_*^\mu(P_n) \longrightarrow 0,
```
where
```math
\nu = (\mu_1-1,\mu_2,\dots,\mu_{n-1},\mu_n-1).
```
Both $`\mu`$ and $`\nu`$ lie in $`W_n`$. Put $`S = \sum_i \mu_i`$, so $`\sum_i \nu_i = S - 2`$.

By Lemma 2, the quotient $`H_*^\mu(P_n)`$ is zero if $`S \equiv 2 \pmod 3`$, and otherwise one-dimensional in degree $`F(S)`$. The subcomplex term $`H_{*-1}^\nu(P_n)`$ is zero if $`S-2 \equiv 2 \pmod 3`$, i.e. if $`S \equiv 1 \pmod 3`$; otherwise it is one-dimensional in degree $`F(S-2)+1`$. Now check the three residue classes of $`S`$ modulo $`3`$:

- If $`S \equiv 0 \pmod 3`$, both outer terms are nonzero and concentrated in the same degree, because $`F(S-2)+1 = F(S)`$; explicitly, writing $`S = 3k`$, we have $`F(3k-2)+1 = (2k-1)+1 = 2k = F(3k)`$. The long exact sequence then forces the connecting homomorphism to vanish and gives $`\dim H_{F(S)}^\mu(C_n) = 2`$, with all other homological degrees zero.
- If $`S \equiv 1 \pmod 3`$, the subcomplex homology vanishes, so $`H_*^\mu(C_n) \cong H_*^\mu(P_n)`$, one-dimensional in degree $`F(S)`$.
- If $`S \equiv 2 \pmod 3`$, the quotient homology vanishes, so $`H_*^\mu(C_n) \cong H_{*-1}^\nu(P_n)`$, one-dimensional in degree $`F(S-2)+1 = F(S)`$.

Thus every realizable weight on $`C_n`$ has homology concentrated in at most one degree. Explicitly, for basic weights $`H_*^\mu(C_n)`$ is concentrated in degree $`F(S) = \lfloor (2S+1)/3 \rfloor`$, with dimension $`2`$ if $`S \equiv 0 \pmod 3`$ and dimension $`1`$ otherwise. This proves Conjecture 6.3. $`\square`$

## 3. Machine verification

The repository contains two independent exact verification layers.

- `lean/HanlonCyclesGranular.lean` is a standalone zero-Mathlib Lean 4.37.1 formalization with no `sorry`, no custom axioms, and no `native_decide`. It proves the arithmetic alignment identities for $`F`$, Lemma 1 for all $`a \in W_n`$ by induction, Lemma 2 conditional on the path granularity interface, the basic cycle formula via the abstract long exact sequence, the non-basic reductions, and the main theorem `cycles_are_granular`. It also verifies $`\partial^2 = 0`$ and the right-wedge chain-map identity $`\partial(v \wedge e) = \partial(v) \wedge e`$ on explicit two-step nilpotent graph Lie algebras ($`P_4`$ and $`C_3`$).
- `verify/verify_hanlon_cycles.py` performs exact rational Gaussian elimination over $`\mathbb{Q}`$ using `fractions.Fraction` only (zero floats). It checks Lemma 1 and Lemma 2 exhaustively on all $`1{,}146`$ weights of $`W_n`$ for $`n \le 8`$, all realizable weights of $`C_3,\dots,C_7`$ (counts $`40,134,464,1582,5408`$), larger-cycle spot checks on $`C_8,C_9,C_{10}`$, explicit chain-map signs, and seven planted-error and positive controls including non-granular dog-bone trees and a wrong left-wedge sign.

Run `bash verify/replay.sh` to reproduce all checks.
