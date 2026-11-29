# quadratic-producer-rank

Lean 4 + Mathlib proofs about **how many products a quadratic law needs**.

A *bilinear producer* computes $(g^\top x)(u^\top x)$ and a *square producer* computes
$c\,(a^\top x)^2$. A layer that sums $m$ bilinear producers,
$f(x)=\sum_j d_j(g_j^\top x)(u_j^\top x)$, is the quadratic form of the symmetric matrix
$M=\tfrac12\sum_j d_j(g_ju_j^\top+u_jg_j^\top)$.

Every statement is proved by the Lean kernel with no `sorry`, no warnings, and
only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. All of them are in
[`QuadraticProducerRank.lean`](QuadraticProducerRank.lean).

**Classes.** `[L]`: new statement or construction, proved in Lean. `[L-known]`: Lean formalization of a known result. `refuted`: constructive counterexample in Lean. `example`: an instance that shows a phenomenon. All of them are kernel-checked: no `sorry`, no warnings, axioms within `propext`, `Classical.choice`, `Quot.sound`.

| Class | Statement | Lean name |
|-------|-----------|-----------|
| `[L-known]` | A symmetric matrix whose quadratic form vanishes identically is zero (polarization) | `eq_zero_of_quadratic_eq_zero` |
| `[L-known]` | The quadratic form of $A\,\mathrm{diag}(c)\,A^\top$ is $\sum_k c_k(a_k^\top x)^2$ | `quadratic_of_factored` |
| `[L-known]` | **Lower bound.** If $x^\top Mx=\sum_{k<r}c_k(a_k^\top x)^2$ for all $x$, then $M=A\,\mathrm{diag}(c)\,A^\top$ and $\operatorname{rank}M\le r$. No rewriting of the layer with fewer than $\operatorname{rank}M$ square producers exists | `rank_le_of_squares` |
| `[L-known]` | **Two squares per bilinear producer**: $(g^\top x)(u^\top x)=\tfrac14((g+u)^\top x)^2-\tfrac14((g-u)^\top x)^2$, so $2m$ squares always suffice | `bilinear_eq_squares` |
| `example` | **Joint elimination beats the producer count**: $(x_0+x_1)x_0+(-x_1)x_0=x_0^2$, one product instead of two | `joint_elimination_example` |
| `refuted` | **Refutation**: $x_0^2+x_1^2$ is not a single square $c(a^\top x)^2$ (its matrix has rank 2) | `no_single_square` |
| `[L-known]` | **Upper bound (spectral theorem)**: a real symmetric $M$ is a sum of exactly $\operatorname{rank}M$ weighted squares | `exists_rank_squares` |
| `[L-known]` | **Exact producer count**: the minimal number of weighted squares realizing $x^\top Mx$ is $\operatorname{rank}M$ | `min_squares_eq_rank` |

## Producers shared by several protected readers ([`SharedProducers.lean`](SharedProducers.lean))

A layer read by several protected readers $\ell$ has one joint law per reader, $x\mapsto x^\top M_\ell x$.
A shared realization uses one family of linear forms $a_1,\dots,a_s$ with weights per reader:
$x^\top M_\ell x=\sum_kc_{\ell k}(a_k^\top x)^2$.

| Class | Statement | Scope | Lean name |
|-------|-----------|-------|-----------|
| `[L]` | **Span lower bound**: every shared realization has $s\ge\dim\operatorname{span}\{M_\ell\}$, and $s\ge\operatorname{rank}M_\ell$ for each reader | Any finite or infinite family of symmetric laws | `shared_lower_bound`, `shared_rank_bound` |
| `refuted` | **The largest individual rank does not suffice**: $x_0^2$, $x_1^2$ and $(x_0+x_1)^2$ each have rank 1, but no two shared producers realize all three (their span has dimension 3) | Shows the span bound is the binding constraint, not the per-reader rank | `three_laws_need_three` |
| `[L]` | **Identical readers share everything**: $N$ readers with one law are served by the producers of a single reader | The shared count does not grow with the number of readers | `identical_readers` |

## Two readers sharing squares ([`SharedSquarePencil.lean`](SharedSquarePencil.lean))

Two readers with laws $x^\top Ax$ and $x^\top Bx$ ($A$ invertible) share $r$ squares when
$A=L^\top\operatorname{diag}(\alpha)L$ and $B=L^\top\operatorname{diag}(\beta)L$ for one
$L\in\mathbb R^{r\times n}$. The spectrum of the pencil decides the cost: if $A^{-1}B$ has $n$
distinct eigenvalues, the minimum is $n$ when they are all real and $n+1$ otherwise, so **one
extra square serves every complex pair at once**. The written proof of the upper bound and its
limits are in [`PENCIL-RANK.md`](PENCIL-RANK.md).

| Class | Statement | Lean name |
|-------|-----------|-----------|
| `[L-known]` | **Spectral obstruction**: with $n$ shared squares and $A$ invertible there is no non-real eigenpair ($(B-sA)u+tAv=0$, $(B-sA)v-tAu=0$, $t\ne0$ force $u=v=0$). This is simultaneous diagonalization by congruence (Uhlig 1979; Horn and Johnson, §4.5) | `eigenpair_eq_zero` |
| `[L-known]` | **Lower bound**: a non-real eigenvalue of $A^{-1}B$ forces at least $n+1$ shared squares | `lower_bound` |
| `[L]` | **Exact minimum 5** for $x_0^2-x_1^2+x_2^2-x_3^2$ and $2x_0x_1+4x_2x_3$ (rotation speeds $1$ and $2$), with explicit integer forms | `minimum_five`, `five_squares`, `realizes_five` |
| `[L]` | **Sharing beats blocks**: realizing the two blocks separately costs at least $3+3=6$ | `blockwise_cost`, `block_needs_three` |
| `[L]` | **Multiplicity lower bound**: a non-real eigenvalue of geometric multiplicity $g$ forces at least $n+g$ shared squares (the real form of its eigenspace injects into $(\ker L^\top)^2$) | `multiplicity_lower_bound`, `realizes_multiplicity_bound` |
| `[L]` | **Equal speeds share nothing**: $x_0^2-x_1^2+x_2^2-x_3^2$ and $2x_0x_1+2x_2x_3$ need exactly $6$ squares, against $5$ for speeds $1$ and $2$ | `minimum_six`, `realizes_six`, `four_le_finrank_eigenpairSpace` |
| written proof | $n+1$ shared squares suffice whenever $A^{-1}B$ has $n$ distinct eigenvalues (bordering construction); not formalized | [`PENCIL-RANK.md`](PENCIL-RANK.md) |
| written proof | For pencils diagonalizable over $\mathbb C$, $\operatorname{ssr}=n+g$ with $g$ the largest multiplicity of a non-real eigenvalue (layering); not formalized | [`PENCIL-RANK.md`](PENCIL-RANK.md) |
| written proof | **All regular pencils**: $\operatorname{ssr}=n+\delta$, with $\delta$ the largest number of bad Jordan blocks at one eigenvalue. This equals Ja'Ja''s bilinear rank: sharing squares costs nothing beyond unrestricted products. The upper bound comes from non-derogatory bordering with an exact sign rule plus layering. The lower bound uses Ja'Ja' (cited) and `multiplicity_lower_bound` | [`PENCIL-RANK.md`](PENCIL-RANK.md) |
| open | Conditioning of the bordered certificate; formalizing the upper bounds; three or more readers | [`PENCIL-RANK.md`](PENCIL-RANK.md) |

`scripts/pencil_bordering.py` checks the bordering construction on random pencils and reports
its conditioning (numerical evidence only).

## Three readers ([`ThreeReaders.lean`](ThreeReaders.lean))

With a third reader the overhead of sharing becomes linear in `n`. If $A$ is invertible, every
shared realization of $(A,B,C)$ with $r$ squares satisfies
$\operatorname{rank}(BA^{-1}C-CA^{-1}B)+2n\le2r$ (Strassen's commutator bound). It is proved here
through the Koszul flattening $\begin{pmatrix}0&C&-B\-C&0&A\B&-A&0\end{pmatrix}$, with no
condition on the weights. For generic triples the commutator has full rank, so they need at least
$1.5n$ squares, whereas a generic pair needs $n$ or $n+1$.

| Class | Statement | Lean name |
|-------|-----------|-----------|
| `[L-known]` | Koszul/Strassen bound $\operatorname{rank}(BA^{-1}C-CA^{-1}B)+2n\le2r$ | `koszul_lower_bound` |
| `[L]` | Each shared square adds rank two to the flattening; the flattening of three diagonal laws of size $r$ has rank $\le2r$ | `rank_koszul_diagonal_le`, `koszul_congr` |
| `[L]` | The kernel of the flattening embeds in the kernel of the commutator, so its rank is $\ge2n+\operatorname{rank}$ | `rank_koszul_ge` |
| `[L]` | $\sum x_i^2$, $\sum(i+1)x_i^2$, $2x_0x_1+2x_2x_3$ on $\mathbb R^4$ need **exactly 6** shared squares, while the pairs with $\sum x_i^2$ need only 4 | `minimum_six_three`, `pair_AB`, `pair_AC` |

## Why it matters

The quantity that governs how many products a layer needs is the **rank of its joint quadratic
law**, not the number of producers it is written with. Rank is a certified floor that no
rewriting can go below, and when the joint rank is below $m$, producers can be eliminated
outright. The floor is exact: $\operatorname{rank}M$ squares always suffice
(`min_squares_eq_rank`).

## Verify

```bash
lake exe cache get
scripts/audit.sh            # compiles each file and checks sorry, warnings and axioms
```

Pin: `leanprover/lean4:v4.33.1`, Mathlib `0df444a` (v4.33.1).
