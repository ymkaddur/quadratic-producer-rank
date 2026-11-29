# Two quadratic readers sharing squares

Let $A, B$ be real symmetric $n\times n$ matrices with $A$ invertible. The *shared square rank*
$\operatorname{ssr}(A,B)$ is the least $r$ such that both $x^\top Ax$ and $x^\top Bx$ are linear
combinations of the same $r$ squares of real linear forms:
$A = L^\top\operatorname{diag}(\alpha)L$, $B = L^\top\operatorname{diag}(\beta)L$ with
$L\in\mathbb R^{r\times n}$.

## Statement

**Theorem.** Suppose $A^{-1}B$ has $n$ distinct eigenvalues. Then $\operatorname{ssr}(A,B)=n$ if
every eigenvalue is real, and $\operatorname{ssr}(A,B)=n+1$ otherwise.

So a single extra square serves *every* non-real eigenvalue pair at once. For $k$ rotation
blocks $x_j^2-y_j^2,\ 2s_jx_jy_j$ with distinct speeds $s_j$ the shared cost is $2k+1$, while
realizing the blocks one by one costs $3k$ (each block alone needs three squares).

| Part | Status |
|------|--------|
| $\operatorname{ssr}\ge n$, and $\operatorname{ssr}=n$ forces $A^{-1}B$ to be diagonalizable over $\mathbb R$ (no non-real eigenpair) | `[L-known]`: simultaneous diagonalization by congruence (Uhlig 1979; Horn and Johnson, *Matrix Analysis*, §4.5). Lean: `eigenpair_eq_zero`, `lower_bound` |
| $\operatorname{ssr}=n$ when all eigenvalues are real and distinct | known (same references); not re-formalized here |
| $\operatorname{ssr}\le n+1$ for distinct eigenvalues, real or not | written proof below; checked numerically (`scripts/pencil_bordering.py`); **not formalized** |
| $x_0^2-x_1^2+x_2^2-x_3^2,\ 2x_0x_1+4x_2x_3$ needs exactly $5$ shared squares; blockwise realizations need $6$ | `[L]`: `minimum_five`, `five_squares`, `blockwise_cost` |

## Semisimple pencils: the extra squares count the largest complex eigenspace

**Theorem.** Suppose $A^{-1}B$ is diagonalizable over $\mathbb C$, and let $g$ be the largest
geometric multiplicity of a non-real eigenvalue ($g=0$ if the spectrum is real). Then
$$\operatorname{ssr}(A,B)=n+g.$$

The distinct-eigenvalue theorem above is the case $g\le1$. For $k$ rotation blocks the cost is
$n$ plus the largest number of blocks that share a speed. Equal speeds share nothing: $3k$
squares for $k$ equal blocks. Distinct speeds share everything: $2k+1$.

| Part | Status |
|------|--------|
| **Lower bound** $\operatorname{ssr}\ge n+g$ for every pencil with $A$ invertible and every non-real eigenvalue of geometric multiplicity $g$ (no semisimplicity needed) | `[L]`: `multiplicity_lower_bound`, `realizes_multiplicity_bound` |
| $2x_0x_1+2x_2x_3$ with $x_0^2-x_1^2+x_2^2-x_3^2$ (equal speeds) needs exactly $6$ shared squares | `[L]`: `minimum_six`, `four_le_finrank_eigenpairSpace`, `realizes_six` |
| **Upper bound** $\operatorname{ssr}\le n+g$ for semisimple pencils (layering) | written proof below; **not formalized** |

*Lower bound.* Let $\lambda=s+it$ with $t\ne0$ and let
$S=\{(u,v):(B-sA)u+tAv=0,\ (B-sA)v-tAu=0\}$, the real form of the eigenspace, of dimension $2g$.
With $r$ squares, $B-sA=L^\top D_cL$ where $c_j=\beta_j-s\alpha_j$. The map
$\Phi(u,v)=(D_cLu+tD_\alpha Lv,\ D_cLv-tD_\alpha Lu)$ sends $S$ into $\ker L^\top\times\ker L^\top$,
which has dimension $2(r-n)$ because $L$ has rank $n$. The map is injective: in coordinate $j$ it is
the $2\times2$ matrix $\begin{pmatrix}c_j&t\alpha_j\\-t\alpha_j&c_j\end{pmatrix}$ with determinant
$c_j^2+t^2\alpha_j^2$, which vanishes only when $\alpha_j=\beta_j=0$. If $\Phi(u,v)=0$ then
$\alpha_j(Lu)_j=\alpha_j(Lv)_j=0$ for every $j$, so $Au=Av=0$ and $u=v=0$. Hence $2g\le2(r-n)$.

*Upper bound (layering).* A semisimple real symmetric pencil with $A$ invertible splits into an
$A$- and $B$-orthogonal direct sum of real blocks: $1\times1$ blocks for real eigenvalues and
$2\times2$ blocks with spectrum $\{\lambda,\bar\lambda\}$. Eigenspaces of distinct eigenvalues are
orthogonal for the bilinear form $v^\top Aw$, and on $E_\lambda$ this form is nondegenerate, so
$E_\lambda$ has a basis $v_1,\dots,v_m$ with $v_i^\top Av_j=\delta_{ij}$. Since
$\bar v_i\in E_{\bar\lambda}$ is orthogonal to $E_\lambda$, the real planes
$\operatorname{span}(\operatorname{Re}v_i,\operatorname{Im}v_i)$ are mutually orthogonal for $A$ and
for $B$. Put all real blocks in one layer, which is diagonalizable and costs its dimension. Then
distribute the complex blocks over $g$ layers, each holding at most one block per eigenvalue
pair. Each such layer has distinct eigenvalues and costs its dimension plus one, by the bordering
theorem. Stacking the layer realizations gives $n+g$ squares.

## General regular pencils: $\operatorname{ssr}=n+\delta$

**Theorem.** Let $A,B$ be real symmetric with $A$ invertible. Call a Jordan block of $A^{-1}B$
*bad* if its eigenvalue is non-real, or if its eigenvalue is real and the block has size at least $2$.
Let $\delta$ be the largest number of bad blocks at a single eigenvalue. Then
$$\operatorname{ssr}(A,B)=n+\delta .$$
Equivalently, $\delta$ is the number of invariant polynomials of the pencil that are not products of
distinct real linear factors. So the shared-square rank equals Ja'Ja''s bilinear rank of the pencil:
for two quadratic readers, sharing squares costs nothing beyond what unrestricted bilinear products
cost.

| Part | Status |
|------|--------|
| $\operatorname{ssr}\ge n+\delta$ | Non-real eigenvalues: `[L]` `multiplicity_lower_bound`. Real Jordan blocks: Ja'Ja''s formula $n+\delta$ for the bilinear rank of nonsingular pencils (SIAM J. Comput. 8, 1979), since a shared realization is a bilinear one; cited, not re-derived |
| $\operatorname{ssr}\le n+1$ for non-derogatory pencils (one Jordan block per eigenvalue), every sign characteristic | written proof below; the sign rule is checked exactly on eight pencils (`scripts/pencil_nonderogatory.py`) |
| $\operatorname{ssr}\le n+\delta$ in general | layering, written |

*Non-derogatory bordering.* Let $\chi$ be the monic characteristic polynomial of $A^{-1}B$ (degree
$n$, repeated roots allowed). Choose distinct rational nodes $\mu_0,\dots,\mu_n$ that are not roots of $\chi$
and a scalar $s\ne0$. Set $V_j=\prod_{k\ne j}(\mu_j-\mu_k)$, $a_j=s\,V_j/\chi(\mu_j)$ and $b_j=\mu_ja_j$,
and restrict $\operatorname{diag}(a)$, $\operatorname{diag}(b)$ to the hyperplane $H=\{\sum y_j=0\}$.

1. $\det(\lambda A_H-B_H)$ is a positive multiple of $\prod_j a_j\cdot\sum_j\prod_{k\ne j}(\lambda-\mu_k)/a_j$.
   This polynomial of degree at most $n$ takes the value $(\prod_k a_k/s)\,\chi(\mu_j)$ at each node, so by
   Lagrange interpolation it is a multiple of $\chi$.
2. Every eigenvalue of the restriction has geometric multiplicity one. An eigenvector is
   $y_j\propto1/(b_j-\lambda a_j)$, unique up to scale. The restriction is therefore non-derogatory, with
   the same Jordan structure as $A^{-1}B$.
3. *Sign characteristic.* Take a real root $\lambda_0$ of multiplicity $m$ and the secular function
   $f(\lambda)=\sum_j1/(\lambda a_j-b_j)=\chi(\lambda)/(s\,N_0(\lambda))$, where $N_0=\prod_j(\lambda-\mu_j)$.
   $\det(\lambda A_H-B_H)$ is a positive multiple of $\prod_j(\lambda a_j-b_j)\,f(\lambda)$. On $H$, the restricted
   form $\lambda_0A_H-B_H$ has inertia $(p-1,q-1,1)$, where $(p,q)$ is the inertia of $\operatorname{diag}(\lambda_0a_j-b_j)$.
   The analytic eigenvalue function of $\lambda A_H-B_H$ that vanishes at $\lambda_0$ therefore has leading
   coefficient of sign $-\operatorname{sign}f^{(m)}(\lambda_0)$. By the Gohberg–Lancaster–Rodman characterization,
   this sign is the sign characteristic $\varepsilon(\lambda_0)$:
   $$\varepsilon(\lambda_0)=-\operatorname{sign}(s)\,\operatorname{sign}\chi^{(m)}(\lambda_0)\,\operatorname{sign}N_0(\lambda_0).$$
4. The factor $\operatorname{sign}N_0(\lambda_0)=(-1)^{\#\{j:\mu_j>\lambda_0\}}$ is controlled by where the nodes
   sit. As in the distinct case, one node per sign change between consecutive real roots, one to
   the right if needed and the rest on the left realize any prescribed signs. $\operatorname{sign}(s)$ adds a free
   global flip.
5. Real symmetric pencils with $A$ invertible are classified up to congruence by Jordan structure and
   sign characteristic (Thompson 1991; Lancaster and Rodman, SIAM Review 2005). The restriction is
   therefore congruent to $(A,B)$, and its $n+1$ coordinate squares realize $(A,B)$.

*Layering.* Decompose $(A,B)$ into an orthogonal direct sum of canonical blocks. Put every real block
of size one into a single layer, which is diagonalizable with real spectrum and costs its dimension.
Distribute the bad blocks over $\delta$ layers with at most one block per eigenvalue in each layer. Each
such layer is non-derogatory and costs its dimension plus one. The total is $n+\delta$.

*Conditioning caveat.* Existence is exact, but a sign pattern with many changes between consecutive
real eigenvalues forces nodes into narrow gaps, and the condition number of $A_H$ grows. An
independent audit replayed the sign rule 680 times on ten Jordan structures with random nodes and
found no contradiction. With nodes in $[-2,4.5]$ at mutual distance at least $0.35$, it found a
realization with $\operatorname{cond}(A_H)<10^7$ for only $6$ of the $16$ sign patterns of $[0]\oplus[1]\oplus J_2(2)\oplus J_2(3)$.
Realizable does not mean well conditioned; this is the same open problem as for the bordered
certificate.

*Numerical caveat.* A real Jordan block is a limit of diagonalizable pencils with real spectrum. Its
*border* shared-square rank is therefore $n$: the residual of an $n$-square search tends to $0$
without ever reaching it (about $4.6\cdot10^{-6}$ for $J_3(0)$ in our runs). Lower bounds for real
Jordan blocks cannot be seen numerically and rest on exact arguments.

## Proof of the upper bound (bordering)

Write $q(\lambda)=\det(B-\lambda A)$, of degree $n$ with leading coefficient
$c_n=(-1)^n\det A\ne0$ and simple roots $\lambda_1,\dots,\lambda_n$. For each $k$ pick
$v_k\ne0$ with $(B-\lambda_kA)v_k=0$, choosing $v_{\bar k}=\overline{v_k}$ for conjugate roots.

*Step 0 (rank-one adjugates).* $B-\lambda_kA$ is symmetric of rank $n-1$, so its adjugate is
symmetric of rank one with columns in the kernel: $\operatorname{adj}(B-\lambda_kA)=\gamma_k
v_kv_k^\top$. Jacobi's formula $q'(\lambda)=\operatorname{tr}(\operatorname{adj}(B-\lambda A)(-A))$
gives $q'(\lambda_k)=-\gamma_k\,v_k^\top Av_k$ (bilinear, no conjugation). Since the root is
simple, $\gamma_k\ne0$ and $v_k^\top Av_k\ne0$.

*Step 1 (the bordered pencil).* For $a_0\ne0$, $b\in\mathbb R^n$, $b_0\in\mathbb R$ put
$$\tilde A=\begin{pmatrix}A&0\\0&a_0\end{pmatrix},\qquad
\tilde B=\begin{pmatrix}B&b\\b^\top&b_0\end{pmatrix}.$$
Expanding along the last row and column,
$g(\lambda):=\det(\tilde B-\lambda\tilde A)=q(\lambda)(b_0-\lambda a_0)-b^\top\operatorname{adj}(B-\lambda A)\,b$,
a polynomial of degree $n+1$ with leading coefficient $-a_0c_n$.

*Step 2 (interpolation).* Fix distinct real nodes $\mu_0,\dots,\mu_n$, none a root of $q$, and
set $N(\lambda)=c_n\prod_j(\lambda-\mu_j)$. We make $g=-a_0N$. At a root,
$g(\lambda_k)=-\gamma_k(v_k^\top b)^2$, so we need $(v_k^\top b)^2=\rho_k:=a_0N(\lambda_k)/\gamma_k$.
For a non-real root take any complex square root $\sigma_k$ of $\rho_k$ and
$\sigma_{\bar k}=\overline{\sigma_k}$ (consistent, since $\rho_{\bar k}=\overline{\rho_k}$). For a
real root we need $\rho_k>0$ (Step 3) and take $\sigma_k=\sqrt{\rho_k}$. The $v_k$ are linearly
independent (distinct eigenvalues), so $v_k^\top b=\sigma_k$ has a unique solution
$b\in\mathbb C^n$; the system is invariant under conjugation, so $b$ is real. Then
$h=g+a_0N$ has degree at most $n$ and vanishes at all $\lambda_k$. Its $\lambda^n$ coefficient is
affine in $b_0$ with slope $c_n\ne0$; choosing $b_0$ to cancel it leaves a polynomial of degree
$<n$ with $n$ roots, so $h\equiv0$ and $\det(\tilde B-\lambda\tilde A)=-a_0N(\lambda)$.

*Step 3 (signs at the real roots).* The required signs $\operatorname{sign}N(\lambda_k)=
\operatorname{sign}(a_0\gamma_k)$ at the real roots $\lambda_{(1)}<\dots<\lambda_{(s)}$ are
arbitrary, and $\operatorname{sign}N(\lambda)=\operatorname{sign}(c_n)(-1)^{\#\{j:\mu_j>\lambda\}}$.
Put one node between consecutive real roots where the required sign changes, one node to the
right of $\lambda_{(s)}$ if its sign needs fixing, and all remaining nodes to the left of
$\lambda_{(1)}$. At most $s\le n$ nodes are used before the last group, so the construction
always has room for the $n+1$ nodes.

*Step 4 (restriction).* $\tilde A^{-1}\tilde B$ has $n+1$ distinct real eigenvalues and
$\det\tilde A=a_0\det A\ne0$, so the bordered pencil is simultaneously diagonalizable by
congruence: $\tilde A=P^\top D_\alpha P$, $\tilde B=P^\top D_\beta P$ with $P$ invertible.
Restricting to the hyperplane $t=0$ (the first $n$ coordinates), $L=P_{[:,1..n]}$ gives
$A=L^\top D_\alpha L$, $B=L^\top D_\beta L$ with $n+1$ squares. $\square$

## Scope and limits

* **Repeated eigenvalues.** Settled for semisimple pencils by the multiplicity theorem above:
  $k$ copies of the *same* rotation block need $3k$ squares, the blockwise cost, so the extra
  square is shared only between distinct speeds. The Lean lower bound `multiplicity_lower_bound`
  holds for every pencil. The case $k=2$ is the exact `minimum_six`. A numerical search agrees
  (`scripts/pencil_bordering.py --equal-speeds`). Pencils with Jordan blocks remain open.
* **Conditioning.** The bordered certificate is exact over $\mathbb R$ but its coefficients can
  be badly conditioned when the nodes are far from the spectrum (an independent audit measured
  condition numbers up to $10^{10}$ and a strong correlation between the condition number and the
  floating-point error). Bounding the condition number in terms of the spectral separation, and
  choosing nodes that minimize it, is open.
* **Three or more readers.** For nets of three or more quadratic laws the shared rank is a
  partially symmetric tensor rank; nothing here extends to that case.
* **Exact instance.** The rational certificate in `SharedSquarePencil.lean` was found by the
  same bordering with nodes $-2,-1,0,1,2$ and $a_0=30$; its five integer forms are listed in the
  docstring of `L₀` and checked by `ring`.
