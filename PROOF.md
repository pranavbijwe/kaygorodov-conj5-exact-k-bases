# Proof of Conjecture 5 (`conj:k`): $N(A) = k$ for Every Integer $k \ge 1$

**Source.** I. Kaygorodov, A. Khudoyberdiyev, and R. Yusupov, *"Algebras with a multiplicative basis: 2-dimensional algebras, embeddings, and open questions"*, `arXiv:2612.38449v1` (Dec 23, 2026), Conjecture 5 (`conj:k`).

**Theorem.** For every integer $k \ge 1$ there exists a finite-dimensional complex algebra $A$ with exactly $N(A) = k$ multiplicative bases up to permutation and rescaling of the basis vectors. For every $k \ge 3$ the witnessing algebra can be chosen to have dimension $k$.

All algebras below are over $\mathbb{C}$ and are not assumed associative, commutative, or unital. A basis $`\{b_1, \dots, b_n\}`$ of $A$ is **multiplicative** if every product $b_i b_j$ is a scalar multiple of a single basis vector (zero products are allowed). Two multiplicative bases are **equivalent** if they differ by a permutation of the basis vectors and multiplication of each basis vector by a nonzero scalar in $`\mathbb{C}^*`$. $N(A) \in \{0,1,2,\dots\} \cup \{\infty\}$ is the number of equivalence classes of multiplicative bases.

---

## 1. Preamble: algebraically independent structure constants

The algebraic closure $\overline{\mathbb{Q}}$ of $\mathbb{Q}$ in $\mathbb{C}$ is countable while $\mathbb{C}$ is uncountable. Hence

$$
\mathrm{trdeg}_{\overline{\mathbb{Q}}}(\mathbb{C}) = 2^{\aleph_0}.
$$

Indeed, for a transcendence basis $T$ of $\mathbb{C}$ over $\overline{\mathbb{Q}}$, the field $\overline{\mathbb{Q}}(T)$ has cardinality $`\max(\aleph_0, |T|)`$, its algebraic closure has the same cardinality, and this algebraic closure is $\mathbb{C}$, so $`|T| = 2^{\aleph_0}`$. In particular, for every integer $m \ge 1$ we may choose complex numbers $`c_{ij}`$ ($1 \le i \ne j \le m$) that are algebraically independent over $\overline{\mathbb{Q}}$; set $`c_{ii} = 1`$. The proof below is uniform in $m$ and holds for every such choice.

---

## 2. The auxiliary algebra $I_m$

For $m \ge 1$ let $`e_1, \dots, e_m`$ be a basis of an $m$-dimensional vector space $I_m$, and define a bilinear product on $I_m$ by

$$
e_i e_j = c_{ij} e_i \qquad (1 \le i,j \le m),
$$

with $`c_{ii} = 1`$ and the off-diagonal $`c_{ij}`$ ($i \ne j$) algebraically independent over $\overline{\mathbb{Q}}$. For $`x = (x_1, \dots, x_m)`$ and $`y = (y_1, \dots, y_m)`$ in coordinates relative to $`e_1, \dots, e_m`$,

$$
(xy)_i = x_i \sum_{j=1}^m c_{ij} y_j = x_i (Cy)_i,
$$

where $`C = (c_{ij})_{1 \le i,j \le m}`$. Equivalently, $xy = \mathrm{diag}(x) C y = \mathrm{diag}(Cy) x$.

For a nonempty subset $S \subseteq \{1, \dots, m\}$, write $`C_S = (c_{ij})_{i,j \in S}`$ and $`\mathbf{1}_S`$ for the all-ones vector indexed by $S$.

**Claim 2.1.** For every nonempty $S$ the matrix $C_S$ is invertible, and $`C_S^{-1} \mathbf{1}_S`$ has all coordinates nonzero.

*Proof.* Expand $`\det C_S`$ by permutations of $S$. The identity permutation contributes $1$. Every nonidentity permutation $\pi$ of $S$ contributes a monomial containing at least one off-diagonal variable $`c_{i,\pi(i)}`$ with $i \ne \pi(i)$, and distinct permutations give distinct sets of off-diagonal pairs because the function $\pi$ is determined by its values $\pi(i)$ at moved points and by $\pi(i)=i$ at fixed points. Since the off-diagonal $`c_{ij}`$ are algebraically independent over $\overline{\mathbb{Q}}$ and all coefficients are $\pm 1 \ne 0$, distinct permutation monomials cannot cancel, and the identity monomial $1$ is distinct from all other monomials. Therefore $`\det C_S \ne 0`$ as a polynomial, hence $`\det C_S \ne 0`$ at our chosen transcendental values.

By Cramer's rule, the $i$-th coordinate of $`C_S^{-1}\mathbf{1}_S`$ equals $`\det(C_S^{(i)}) / \det C_S`$, where $`C_S^{(i)}`$ is obtained from $C_S$ by replacing column $i$ with $`\mathbf{1}_S`$. Evaluating at all off-diagonal $`c_{ij} = 0`$ sends $C_S$ to the identity matrix $I_S$, and sends $`C_S^{(i)}`$ to the matrix whose $i$-th column is $`\mathbf{1}_S`$ and whose other columns are standard basis vectors $e_j$ ($j \in S$, $j \ne i$). Its determinant is $1$: by multilinearity in column $i$, write $`\mathbf{1}_S = \sum_{j \in S} e_j`$; the term $j=i$ gives $`\det I_S = 1`$, and for $j \ne i$ column $j$ appears twice, giving determinant $0$. Thus the numerator polynomial for coordinate $i$ has constant term $1$ and is nonzero; algebraic independence of the off-diagonal variables implies its value is nonzero. Hence every coordinate of $`C_S^{-1}\mathbf{1}_S`$ is nonzero. $\square$

For every nonempty $S$ define the vector $`z_S \in I_m`$ supported on $S$ by

$$
(z_S)_i = \begin{cases} (C_S^{-1}\mathbf{1}_S)_i & \text{if } i \in S, \\ 0 & \text{if } i \notin S. \end{cases}
$$

Then $`C_S z_S = \mathbf{1}_S`$ on $S$, so $(z_S^2)_i = (z_S)_i (C z_S)_i = (z_S)_i$ for $i \in S$ and $0$ for $i \notin S$. Hence $z_S^2 = z_S$ is an idempotent with support exactly $S$.

**Claim 2.2 (no nonzero square-zero elements).** If $`x \in I_m`$ and $x^2 = 0$, then $x = 0$.

*Proof.* Let $S = \mathrm{supp}(x)$. For $i \in S$ we have $`x_i \ne 0`$, and $0 = (x^2)_i = x_i (C x)_i$ gives $(C_S x_S)_i = (Cx)_i = 0$ because $x_j = 0$ for $j \notin S$. Thus $C_S x_S = 0$; since $C_S$ is invertible by Claim 2.1, $x_S = 0$, so $x = 0$. $\square$

**Important warning (zero divisors exist in $I_m$).** Having no nonzero square-zero elements does not imply that arbitrary products of nonzero elements are nonzero: for $m \ge 2$, $e_1$ and $`w = c_{12} e_1 - e_2`$ are both nonzero, $`e_1^2 = e_1 \ne 0`$, and $`w^2 = (1 - c_{12} c_{21}) e_2 \ne 0`$ (since $`c_{12} c_{21}`$ is not $1$), yet

$$
e_1 (c_{12} e_1 - e_2) = c_{11} c_{12} e_1 - c_{12} e_1 = c_{12} e_1 - c_{12} e_1 = 0.
$$

(Indeed $e_1^2 = e_1$, $`e_1 e_2 = c_{12} e_1`$.) All arguments below explicitly allow products of two basis vectors to vanish; only squares of nonzero elements are guaranteed nonzero.

---

## 3. Lemma 1 (rigidity of $I_m$)

**Lemma 1.** For every $m \ge 1$ the only multiplicative bases of $I_m$ are

$$
\{\lambda_1 e_1, \dots, \lambda_m e_m\}, \qquad \lambda_1, \dots, \lambda_m \in \mathbb{C}^*.
$$

*Proof.* Let $`B = \{v_1, \dots, v_m\}`$ be a multiplicative basis of $I_m$. For a nonzero vector $v$ let $`\mathrm{supp}(v) = \{i : v_i \ne 0\}`$ be its coordinate support, and put

$$
s = \min_{v \in B} |\mathrm{supp}(v)| \ge 1.
$$

Choose $v \in B$ with $`|\mathrm{supp}(v)| = s`$ and let $S = \mathrm{supp}(v)$. Define

$$
B_S = \{w \in B : \mathrm{supp}(w) = S\}.
$$

Every $`w \in B_S`$ satisfies $w^2 \ne 0$ by Claim 2.2, and $\mathrm{supp}(w^2) \subseteq \mathrm{supp}(w) = S$. Since $w^2 = \mu u$ for some $u \in B$ and nonzero scalar $\mu$, minimality of $s$ gives $`|\mathrm{supp}(u)| \ge s`$; on the other hand $\mathrm{supp}(u) = \mathrm{supp}(w^2) \subseteq S$ has size at most $s$. Hence $\mathrm{supp}(w^2) = S$ for every $`w \in B_S`$, and in particular

$$
(Cw)_i \ne 0 \qquad \text{for all } w \in B_S,\ i \in S,
$$

because $`(w^2)_i = w_i (Cw)_i \ne 0`$ and $`w_i \ne 0`$.

**Step 1: $B_S$ is closed under multiplication and $`\mathrm{span}(B_S) = I_S`$.** For $`v,w \in B_S`$,

$$
(vw)_i = v_i \sum_{j \in S} c_{ij} w_j = v_i (C_S w_S)_i \qquad (i \in S),
$$

and $v_i = 0$ for $i \notin S$, so $vw$ is supported in $S$. If $vw = 0$, then $C_S w_S = 0$ because $`v_i \ne 0`$ on $S$, contradicting invertibility of $C_S$. Hence $vw \ne 0$: in fact we only use here the diagonal vector $v$ and invertibility of $C_S$. Since $B$ is a multiplicative basis, $vw = \mu u$ for some $u \in B$ and $\mu \ne 0$. Then $\mathrm{supp}(u) = \mathrm{supp}(vw) \subseteq S$, so $`|\mathrm{supp}(u)| \ge s`$ and $\mathrm{supp}(u) \subseteq S$ force $\mathrm{supp}(u) = S$, i.e. $`u \in B_S`$. Thus $B_S$ is multiplicatively closed up to nonzero scalars.

Now fix any $`v \in B_S`$. For an arbitrary $w \in B$, the support of $vw$ is contained in $\mathrm{supp}(v) = S$ (since $(vw)_i = v_i (Cw)_i = 0$ whenever $v_i = 0$). If $vw = 0$, then $`vw = 0 \in \mathrm{span}(B_S)`$. If $vw \ne 0$, multiplicativity of $B$ gives $vw = \mu u$ with $u \in B$, $\mu \ne 0$. Then $\mathrm{supp}(u) = \mathrm{supp}(vw) \subseteq S$ is nonempty, so minimality of $s$ gives $\mathrm{supp}(u) = S$, i.e. $`u \in B_S`$; hence $`vw \in \mathbb{C} B_S \subseteq \mathrm{span}(B_S)`$. Thus for every $w \in B$ we have $`vw \in \mathrm{span}(B_S)`$. Since $B$ spans $I_m$, linearity in $w$ gives

$$
v \cdot I_m \subseteq \mathrm{span}(B_S) \subseteq I_S.
$$

On the other hand left multiplication by $v$, $`L_v(y) = v y = \mathrm{diag}(v) C y`$, has image $`L_v(I_m) = \mathrm{diag}(v)(C(I_m)) = \mathrm{diag}(v)(I_m) = I_S`$, because $C$ is invertible and $`v_i \ne 0`$ exactly on $S$. Hence $`I_S \subseteq \mathrm{span}(B_S) \subseteq I_S`$, so $`\mathrm{span}(B_S) = I_S`$. In particular $`|B_S| = s`$, because $`B_S \subseteq B`$ is linearly independent and spans an $s$-dimensional space. Thus $B_S$ is itself a multiplicative basis of $`I_S \cong I_s`$, where the coefficients $`c_{ij}`$ for $i,j \in S$ are still algebraically independent over $\overline{\mathbb{Q}}$ with diagonal entries $1$.

**Step 2: the case $s = 1$.** Suppose $s = 1$. Pick $v \in B$ with $\mathrm{supp}(v) = \{i\}$, so $v$ is a nonzero scalar multiple of $e_i$. Replacing $v$ by $e_i$ rescales one basis vector by a nonzero scalar (this preserves the multiplicative basis property and does not change the equivalence class), so we may assume $`e_i \in B`$.

Right multiplication by $e_i$ on $I_m$ is

$$
R_{e_i}(x) = x e_i = (x_1 c_{1i}, \dots, x_m c_{mi}) = \mathrm{diag}(c_{1i}, \dots, c_{mi}) x.
$$

Here $`c_{ii} = 1`$, and the remaining $`c_{1i}, \dots, c_{mi}`$ ($j \ne i$) are algebraically independent over $\overline{\mathbb{Q}}$. Consequently all diagonal entries $`c_{1i}, \dots, c_{mi}`$ are nonzero and, for every integer $d \ge 1$, their $d$-th powers $`c_{1i}^d, \dots, c_{mi}^d`$ are pairwise distinct: if $`c_{ji}^d = c_{ki}^d`$ for $j \ne k$, then:
- if one of $j,k$ equals $i$, say $j = i$, then $`c_{ki}^d = 1`$, so the transcendental number $`c_{ki}`$ is a root of the nonzero polynomial $X^d - 1 \in \overline{\mathbb{Q}}[X]$, contradiction;
- if both $j,k \ne i$, then $`c_{ji}^d - c_{ki}^d = 0`$ is a nonzero polynomial over $\overline{\mathbb{Q}}$ in two independent transcendental variables, contradiction.

In the basis $B$, the matrix of $`R_{e_i}`$ is column-monomial: for every $w \in B$, the product $e_i w$ is a scalar multiple of a basis vector. Since $`R_{e_i}`$ is invertible (all $`c_{ji} \ne 0`$), this scalar is nonzero for every $w$, so the matrix is a weighted permutation matrix. Suppose its permutation part had a cycle of length $d \ge 2$, say $`R_{e_i} w_r = \mu_r w_{r+1}`$ for $r = 1, \dots, d$ (indices modulo $d$) with all $`\mu_r \in \mathbb{C}^*`$. Then on the $d$-dimensional span of $`\{w_1, \dots, w_d\}`$, the operator $`R_{e_i}^d`$ acts as the nonzero scalar $`\Lambda = \mu_1 \cdots \mu_d`$, so $\Lambda$ is an eigenvalue of $`R_{e_i}^d`$ with eigenspace of dimension at least $d \ge 2$. However, in the standard basis $`e_1, \dots, e_m`$, the operator $`R_{e_i}^d`$ is diagonal with pairwise distinct diagonal entries $`c_{1i}^d, \dots, c_{mi}^d`$, so every eigenspace of $`R_{e_i}^d`$ is one-dimensional. Contradiction.

Therefore the permutation part of $`R_{e_i}`$ consists only of $1$-cycles. Every $w \in B$ is an eigenvector of $`R_{e_i}`$. Since $`R_{e_i}`$ is diagonal in the standard basis with pairwise distinct eigenvalues, its eigenvectors are precisely the nonzero scalar multiples of the coordinate vectors $`e_1, \dots, e_m`$. Hence every $w \in B$ is a nonzero scalar multiple of some $e_k$; as $`|B| = m`$ and $B$ is a basis, after a permutation and rescaling, $`B = \{\lambda_1 e_1, \dots, \lambda_m e_m\}`$. This completes the case $s = 1$.

**Step 3: $2 \le s < m$ is impossible.** Suppose $2 \le s < m$. By Step 1, $B_S$ is a multiplicative basis of the $s$-dimensional algebra $`I_S \cong I_s`$, whose off-diagonal coefficients are still algebraically independent over $\overline{\mathbb{Q}}$ and whose diagonal coefficients are $1$. By the induction hypothesis applied to the smaller dimension $s < m$ (the case $m = 1$ is immediate and will be noted below), every element of $B_S$ must be a nonzero scalar multiple of a coordinate vector in $I_S$, hence have support size $1$. But every element of $B_S$ has support size $s \ge 2$ by definition. Contradiction.

We now record the base case $m = 1$: then $`I_1 = \mathbb{C} e_1`$ with $e_1^2 = e_1$, and any multiplicative basis $B = \{v\}$ has $`v = \lambda e_1`$ with $`\lambda \in \mathbb{C}^*`$ (and $`v^2 = \lambda^2 e_1 = \lambda v`$ is automatically proportional to $v$), so the lemma holds for $m = 1$. Hence for the rest of the argument assume $m \ge 2$ and $s \ge 1$ with $s \ne 2, \dots, m-1$.

**Step 4: the case $s = m$ is impossible for $m \ge 2$.** Suppose $s = m$, i.e. every vector of $B$ has full support $S = \{1, \dots, m\}$. For $v \in B$, as shown at the start of the proof, $\mathrm{supp}(v^2) = S$, so $`(Cv)_i \ne 0`$ for every $i \in \{1, \dots, m\}$. Thus

$$
R_v = \mathrm{diag}(Cv)
$$

is invertible, and in the basis $B$ it is a weighted permutation matrix. Let $d$ be the order of its permutation part; every cycle length lies in $\{1, \dots, m\}$, so $d$ divides $M = \mathrm{lcm}(1, \dots, m)$. Then $R_v^d$ is diagonal in the basis $B$ (each basis vector is mapped to a scalar multiple of itself), and $`R_v^d = \mathrm{diag}((Cv)_1^d, \dots, (Cv)_m^d)`$ is also diagonal in the standard basis.

We claim a linear map diagonal in both the standard basis and the basis $B$ is a scalar multiple of the identity. Indeed, write $`D = \mathrm{diag}(\lambda_1, \dots, \lambda_m)`$ in the standard basis and suppose $D w = \mu w$ with $w \in B$; since $w$ has full support, $`w_i \ne 0`$ for all $i$, and $`(\lambda_i - \mu) w_i = 0`$ forces $`\lambda_i = \mu`$ for every $i$. Hence $R_v^d$ is scalar, so all $(Cv)_i^d$ are equal and therefore all $(Cv)_i^M$ are equal (because $d$ divides $M$). This common value $`\alpha_v = (Cv)_i^M`$ is nonzero because $`(Cv)_i \ne 0`$. Choose $`\mu \in \mathbb{C}^*`$ with $`\mu^M = \alpha_v^{-1}`$; replacing $v$ by $\mu v$ (a nonzero rescaling of a basis vector, preserving multiplicativity and the equivalence class) gives $`(C(\mu v))_i^M = 1`$ for every $i$. Thus, after rescaling each basis vector individually, we have a basis $`B = \{v_1, \dots, v_m\}`$ such that

$$
C v_\beta = \zeta_\beta \in \mu_M^m \qquad (\beta = 1, \dots, m), \tag{1}
$$

where $`\mu_M = \{\zeta \in \mathbb{C}^* : \zeta^M = 1\}`$ and $`\mu_M^m`$ denotes coordinatewise $M$-th roots of unity.

Now fix $\alpha, \beta \in \{1, \dots, m\}$. Since $`v_\alpha v_\beta`$ is a nonzero scalar multiple of some basis vector $`v_\gamma`$, there is $`\lambda_{\alpha,\beta} \in \mathbb{C}^*`$ with $`v_\alpha v_\beta = \lambda_{\alpha,\beta} v_\gamma`$. Using $`v_\alpha v_\beta = \mathrm{diag}(v_\alpha) C v_\beta = \mathrm{diag}(v_\alpha)\zeta_\beta`$ and $`v_\alpha = C^{-1}\zeta_\alpha`$, and multiplying by $C$, we obtain the rational-function identity in the entries of $C$:

$$
C\,\mathrm{diag}(C^{-1}\zeta_\alpha)\,\zeta_\beta = \lambda_{\alpha,\beta}\,\zeta_\gamma. \tag{2}
$$

The scalar $`\lambda_{\alpha,\beta}`$ lies in $\mathbb{C}$ and may not be algebraic over $\mathbb{Q}$, so we first eliminate it before specializing. Since $C^{-1} = (\det C)^{-1}\mathrm{adj}(C)$, clearing denominators in (2) gives

$$
P(C) := C\,\mathrm{diag}(\mathrm{adj}(C)\zeta_\alpha)\,\zeta_\beta = \lambda_{\alpha,\beta}(\det C)\,\zeta_\gamma.
$$

For every pair of coordinates $k, \ell \in \{1, \dots, m\}$ this implies the $2 \times 2$ minor identity

$$
P_k(C)\,\zeta_{\gamma,\ell} - P_\ell(C)\,\zeta_{\gamma,k} = 0. \tag{3}
$$

Both $`\zeta_{\gamma,\ell}`$ and $`\zeta_{\gamma,k}`$ lie in $`\mu_M \subset \overline{\mathbb{Q}}`$, and $`P_k(C), P_\ell(C)`$ are polynomials in the entries of $C$ with coefficients in $`\mathbb{Q}(\zeta_\alpha, \zeta_\beta) \subset \overline{\mathbb{Q}}`$. Identity (3) holds at our algebraically independent off-diagonal values $`c_{ij}`$ (with diagonal entries $`c_{ii} = 1`$); hence, since the off-diagonal $`c_{ij}`$ are algebraically independent over $\overline{\mathbb{Q}}$, (3) is a polynomial identity in the variables $`c_{ij}`$ ($i \ne j$) with coefficients in $\overline{\mathbb{Q}}$. Consequently it holds under every specialization of these variables into a commutative $\mathbb{Q}$-algebra, in particular under $`C = I + \varepsilon E_{k\ell}`$ for any distinct $k,\ell$, where $`E_{k\ell}`$ is the matrix with $1$ in position $(k,\ell)$ and $0$ elsewhere and $\varepsilon$ is an indeterminate.

Fix distinct $k, \ell$ and set $`C = I + \varepsilon E_{k\ell}`$. Then $\det C = 1$, and since $`E_{k\ell}^2 = 0`$ for $k \ne \ell$,

$$
C^{-1} = I - \varepsilon E_{k\ell}, \qquad \mathrm{adj}(C) = C^{-1} = I - \varepsilon E_{k\ell}.
$$

Put $`u = C^{-1}\zeta_\alpha`$ and $`w = \mathrm{diag}(u)\zeta_\beta`$, so $P(C) = C w$. Coordinatewise, $`u_i = \zeta_{\alpha,i}`$ for $i \ne k$, while $`u_k = \zeta_{\alpha,k} - \varepsilon \zeta_{\alpha,\ell}`$; in particular $`u_\ell = \zeta_{\alpha,\ell}`$. Hence $`w_i = u_i \zeta_{\beta,i}`$ and

$$
P_\ell(C) = (Cw)_\ell = w_\ell = \zeta_{\alpha,\ell}\zeta_{\beta,\ell},
$$

because $`E_{k\ell} w`$ has its only possibly nonzero entry in row $k$ (as $k \ne \ell$). Similarly

$$
P_k(C) = (Cw)_k = w_k + \varepsilon w_\ell = (\zeta_{\alpha,k} - \varepsilon \zeta_{\alpha,\ell})\zeta_{\beta,k} + \varepsilon \zeta_{\alpha,\ell}\zeta_{\beta,\ell}
$$

so

$$
P_k(C) = \zeta_{\alpha,k}\zeta_{\beta,k} + \varepsilon\,\zeta_{\alpha,\ell}(\zeta_{\beta,\ell} - \zeta_{\beta,k}). \tag{4}
$$

Now evaluate identity (3) for this pair $(k,\ell)$ and this specialization. The left-hand side is

$$
\bigl(\zeta_{\alpha,k}\zeta_{\beta,k} + \varepsilon\,\zeta_{\alpha,\ell}(\zeta_{\beta,\ell} - \zeta_{\beta,k})\bigr)\zeta_{\gamma,\ell} - \zeta_{\alpha,\ell}\zeta_{\beta,\ell}\zeta_{\gamma,k}.
$$

Its coefficient of $\varepsilon$ is $`\zeta_{\alpha,\ell}(\zeta_{\beta,\ell} - \zeta_{\beta,k})\zeta_{\gamma,\ell}`$. All three factors $`\zeta_{\alpha,\ell}`$, $`\zeta_{\gamma,\ell}`$ are roots of unity, hence nonzero, so comparing coefficients of $\varepsilon$ yields

$$
\zeta_{\beta,\ell} = \zeta_{\beta,k} \qquad \text{for all } k \ne \ell.
$$

Therefore every vector $`\zeta_\beta`$ is constant: $`\zeta_\beta = \eta_\beta (1, \dots, 1)`$ for some $`\eta_\beta \in \mu_M`$. Consequently all vectors $`\zeta_1, \dots, \zeta_m`$ span a space of dimension at most $1$. On the other hand $`\zeta_\beta = C v_\beta`$ and $C$ is invertible, so $`\zeta_1, \dots, \zeta_m`$ are the images of the basis $`v_1, \dots, v_m`$ under an invertible linear map and therefore span an $m$-dimensional space. This contradiction rules out $s = m$ when $m \ge 2$.

For $m \ge 2$, Steps 2, 3, and 4 leave only $s = 1$, which is settled by Step 2; for $m = 1$ the lemma was noted in Step 3. This completes the proof of Lemma 1. $\square$

---

## 4. Lemma 2 (finite multiplicatively closed subsets of $I_m$)

**Lemma 2.** Let $Z$ be a nonempty finite subset of $I_m$ closed under the multiplication of $I_m$ (possibly containing $0$). Then either $Z = \{0\}$, or there exist a nonempty subset $S \subseteq \{1, \dots, m\}$ and a finite subgroup $`\mu_d \subset \mathbb{C}^*`$ ($d \ge 1$) such that

$$
Z \setminus \{0\} = \{\lambda z_S : \lambda \in \mu_d\}
$$

and $`Z \subseteq \{0\} \cup \{\lambda z_S : \lambda \in \mu_d\}`$. In particular the affine span of $Z$ has dimension at most $1$.

*Proof.* If $Z = \{0\}$ there is nothing to prove. Assume $Z$ contains a nonzero element. Let

$$
s = \min \{|\mathrm{supp}(y)| : y \in Z,\ y \ne 0\} \ge 1,
$$

choose $S \subseteq \{1, \dots, m\}$ of size $s$ attained by some nonzero element of $Z$, and define

$$
Z_S = \{y \in Z : \mathrm{supp}(y) = S\}.
$$

For $`y \in Z_S`$ we have $y^2 \ne 0$ by Claim 2.2 (as $y \ne 0$), and $y^2 \in Z$ by closure. Since $\mathrm{supp}(y^2) \subseteq S$, minimality of $s$ gives $\mathrm{supp}(y^2) = S$; hence $`(Cy)_i \ne 0`$ for all $i \in S$.

For $`y, y' \in Z_S`$, the product $y' y$ has support exactly $S$: indeed for $i \in S$,

$$
(y' y)_i = y'_i \sum_{j \in S} c_{ij} y_j = y'_i (C_S y_S)_i = y'_i (Cy)_i \ne 0,
$$

while for $i \notin S$ we have $y'_i = 0$. Thus $`y' y \in Z_S`$ by closure. Fix $`y \in Z_S`$. Right multiplication $`R_y = \mathrm{diag}(Cy)`$ restricts to an invertible diagonal operator on $I_S$ (its diagonal entries $(Cy)_i$ for $i \in S$ are nonzero), and it maps the finite set $Z_S$ into itself; hence it acts bijectively on $Z_S$. Some positive power $R_y^L$ fixes every element of $Z_S$. Evaluating at any $`y_0 \in Z_S`$ (which has $`(y_0)_i \ne 0`$ for all $i \in S$) gives

$$
(R_y^L y_0)_i = (Cy)_i^L (y_0)_i = (y_0)_i \implies (Cy)_i^L = 1 \qquad (i \in S).
$$

Thus $`\zeta_y := Cy`$ restricted to $S$, i.e. $`\zeta_y = C_S y_S \in \mu_L^S`$, has all entries roots of unity (depending on $y$ and $L$).

Now let $`y, y' \in Z_S`$ and write $`y'' = y y' \in Z_S`$. In coordinates on $S$, using $`y = C_S^{-1}\zeta_y`$ (since $`\zeta_y = C_S y_S`$) and $(y' y)_i$ formula, we have $`y y' = \mathrm{diag}(C_S^{-1}\zeta_y)\zeta_{y'}`$ on $S$; multiplying by $C_S$ yields the polynomial identity (with coefficients in $\overline{\mathbb{Q}}$)

$$
C_S\,\mathrm{diag}(C_S^{-1}\zeta_y)\,\zeta_{y'} = \zeta_{y''}. \tag{5}
$$

(Note that $`C_S\,(yy')_S = (C(yy'))_i`$ for $i \in S$ equals $`\zeta_{y''}`$ because $`y'' \in Z_S`$ satisfies $`C_S y''_S = \zeta_{y''}`$. The entries of $`\zeta_y, \zeta_{y'}, \zeta_{y''}`$ all lie in $`\mu_L \subset \overline{\mathbb{Q}}`$.)

If $`|S| = 1`$, then every element of $Z_S$ is already a scalar multiple of $e_i$ ($S = \{i\}$) and the support condition holds; the scalar subgroup argument below still applies. If $`|S| \ge 2`$, multiply (5) by $`\det C_S`$ and clear denominators; as in Lemma 1, this is a polynomial identity in the variables $`c_{ij}`$ ($i,j \in S$, $i \ne j$) with coefficients in $\overline{\mathbb{Q}}$ (because the $`c_{ij}`$ for $i,j \in S$ are algebraically independent over $\overline{\mathbb{Q}}$ and the $\zeta$'s lie in $\overline{\mathbb{Q}}$). Specialize to $`C_S = I_S + \varepsilon E_{k\ell}`$ for distinct $k, \ell \in S$. Exactly as in (4) with $`P = C_S\,\mathrm{diag}(\mathrm{adj}(C_S)\zeta_y)\zeta_{y'}`$ and $`\det C_S = 1`$, we get $`P_\ell = \zeta_{y,\ell}\zeta_{y',\ell}`$ and $`P_k = \zeta_{y,k}\zeta_{y',k} + \varepsilon\zeta_{y,\ell}(\zeta_{y',\ell} - \zeta_{y',k})`$; since (5) makes $P$ a constant vector independent of $\varepsilon$, comparing the $\varepsilon$-coefficient yields

$$
\zeta_{y,\ell}(\zeta_{y',\ell} - \zeta_{y',k}) = 0.
$$

As $`\zeta_{y,\ell} \ne 0`$, we obtain $`\zeta_{y',\ell} = \zeta_{y',k}`$ for all distinct $k,\ell \in S$. Hence $`\zeta_{y'}`$ is constant on $S$, so $`y' = C_S^{-1}\zeta_{y'}`$ is a scalar multiple of the unique vector $z_S$ satisfying $`C_S z_S = \mathbf{1}_S`$. Thus every $`y' \in Z_S`$ has the form $`y' = \lambda z_S`$ with $`\lambda \in \mathbb{C}^*`$.

Let $`\Lambda = \{\lambda \in \mathbb{C}^* : \lambda z_S \in Z_S\}`$. This set is nonempty (since $Z_S$ is nonempty) and finite, and it is closed under multiplication: for $\lambda, \mu \in \Lambda$,

$$
(\lambda z_S)(\mu z_S) = \lambda \mu z_S^2 = \lambda \mu z_S \in Z_S
$$

because $z_S^2 = z_S$. A nonempty finite multiplicatively closed subset of the group $`\mathbb{C}^*`$ is a finite subgroup: for $\lambda \in \Lambda$ the powers $\lambda, \lambda^2, \dots$ lie in $\Lambda$, so $\lambda^a = \lambda^b$ for some $1 \le a < b$, whence $\lambda^{b-a} = 1 \in \Lambda$ and $\lambda^{-1} = \lambda^{b-a-1} \in \Lambda$. Thus $`\Lambda = \mu_d`$ for some $d \ge 1$, so $`Z_S = \{\lambda z_S : \lambda \in \mu_d\}`$ and (taking $\lambda = 1$) $`z_S \in Z_S`$.

Now take any nonzero $y \in Z$ and let $T = \mathrm{supp}(y)$. We show $T \subseteq S$. We have $0 \notin T$. Consider the vector $y z_S$. For every $i$,

$$
(y z_S)_i = y_i (C z_S)_i.
$$

For $i \in S$ we have $(C z_S)_i = 1$; for $i \notin S$ we have

$$
\lambda_i := (C z_S)_i = \sum_{j \in S} c_{ij} (z_S)_j.
$$

The set $`\{\lambda_i : i \notin S\}`$ is algebraically independent over $`K_S := \overline{\mathbb{Q}}(c_{pq} : p,q \in S)`$, because for each $i \notin S$ the number $`\lambda_i`$ is a nonzero linear form in the fresh variables $`\{c_{ij} : j \in S\}`$ with coefficients $`(z_S)_j \in K_S^*`$ (nonzero by Claim 2.1), the blocks of variables for distinct $i \notin S$ being disjoint. In particular every $`\lambda_i`$ ($i \notin S$) is nonzero, transcendental over $\overline{\mathbb{Q}}$, not a root of unity, and no two distinct $`\lambda_i`$'s are equal; moreover their powers are pairwise distinct (see also Lemma 1, Step 4).

For any $i \in T$, if $i \in S$ then $(Cz_S)_i = 1$, and if $i \notin S$ then $`(Cz_S)_i = \lambda_i \ne 0`$; hence $`(y z_S)_i \ne 0`$ for all $i \in T$, and $y_i = 0$ for $i \notin T$, so $`\mathrm{supp}(y z_S) = T`$. By closure, $`y z_S \in Z_T := \{y' \in Z : \mathrm{supp}(y') = T\}`$. Moreover right multiplication $`R_{z_S} = \mathrm{diag}(Cz_S)`$ maps $Z_T$ into itself (for any $`y' \in Z_T`$, its product with $z_S$ has support $T$ as just shown). On the coordinates $T$, the diagonal entries $(Cz_S)_i$ are nonzero for all $i \in T$: they equal $1$ for $i \in S$ and $`\lambda_i \ne 0`$ for $i \notin S$. Hence $`R_{z_S}`$ restricts to an invertible diagonal operator on $I_T$, so it maps the finite set $Z_T$ bijectively onto itself. Some power $`R_{z_S}^L`$ fixes every element of $Z_T$. Evaluating at any $`y_0 \in Z_T`$ (which has $`(y_0)_i \ne 0`$ for all $i \in T$) gives $(Cz_S)_i^L = 1$ for all $i \in T$. If there were $i \in T \setminus S$, then $`\lambda_i = (Cz_S)_i`$ would be a root of unity, contradicting its algebraic independence over $\overline{\mathbb{Q}}$. Hence $T \subseteq S$. By minimality of $`s = |S|`$, we have $`|T| \ge s`$, so $T = S$. Therefore every nonzero element of $Z$ has support $S$, i.e. every nonzero element lies in $`Z_S = \{\lambda z_S : \lambda \in \mu_d\}`$. Thus $`Z \subseteq \{0\} \cup \{\lambda z_S : \lambda \in \mu_d\}`$ and, since $`0 \notin \mu_d`$, we have $`Z \setminus \{0\} = \{\lambda z_S : \lambda \in \mu_d\}`$. The affine span of $`Z \subseteq \{0\} \cup \mathbb{C}^* z_S`$ is contained in the line $`\mathbb{C} z_S`$, so its dimension is at most $1$. $\square$

---

## 5. The algebras $A_m$ and their multiplicative bases

For $m \ge 2$ define the $(m+1)$-dimensional algebra

$$
A_m = \mathbb{C} h \oplus I_m,
$$

with multiplication extending that of $I_m$ by

$$
h^2 = h, \qquad h x = x h = 0 \quad \text{for all } x \in I_m.
$$

**Theorem 3.** For every $m \ge 2$, $N(A_m) = m + 1$.

*Proof.* Let $B$ be a multiplicative basis of $A_m$. Write every $b \in B$ uniquely as $`b = \alpha_b h + x_b`$ with $`\alpha_b \in \mathbb{C}`$ and $`x_b \in I_m`$. Set

$$
U = \{b \in B : \alpha_b \ne 0\}, \qquad W = \{b \in B : \alpha_b = 0\}, \qquad r = |U|, \quad s_W = |W|.
$$

Then $r + s_W = m + 1$. Since $B$ spans $A_m$, we must have $r \ge 1$ (otherwise $`B \subseteq I_m`$ spans a space of dimension at most $m < m+1$). Rescale every $u \in U$ by a nonzero scalar so that its $h$-coordinate equals $1$; write

$$
u = h + z_u \qquad (u \in U,\ z_u \in I_m),
$$

and set $`Z = \{z_u : u \in U\}`$, $`|Z| = r`$. Distinct $u$ give distinct $z_u$.

For $u, u' \in U$ we have

$$
u u' = (h + z_u)(h + z_{u'}) = h^2 + h z_{u'} + z_u h + z_u z_{u'} = h + z_u z_{u'}.
$$

Its $h$-coordinate is $1$, so a nonzero scalar multiple of some $v \in B$; comparing $h$-coordinates shows $v \in U$ and the scalar equals $1$ (since both $u u'$ and $v$ have $h$-coordinate $1$). Hence $u u' = v \in U$ and $`z_u z_{u'} = z_v \in Z`$. Thus $Z$ is a finite subset of $I_m$ closed under multiplication (possibly containing $0$, if $h = h + 0 \in U$).

Products involving $W$ lie in $I_m$: for $w, w' \in W$ we have $`w w' \in I_m`$; for $`u = h + z_u \in U`$ and $w \in W$,

$$
u w = h w + z_u w = z_u w \in I_m, \qquad w u = w h + w z_u = w z_u \in I_m.
$$

In particular $V := \mathrm{span}(W)$ is a subalgebra of $I_m$ (indeed $w w'$ is a scalar multiple of some basis element with $h$-coordinate $0$, hence of some element of $W$ or zero), $W$ is a multiplicative basis of $V$, and $V$ is invariant under left and right multiplication by every element of $Z$. Moreover the differences $`z_u - z_{u'}`$ ($u,u' \in U$) span a space of dimension $r - 1$: the elements $`u - u_0 = z_u - z_{u_0}`$ for $`u \in U \setminus \{u_0\}`$ are linearly independent because they are differences of a linearly independent subset of $B$; and they lie in $V$ (they are linear combinations of $B$ with $h$-coordinate $0$). By Lemma 2, the affine span of $Z$ has dimension at most $1$. Since $Z$ consists of $r$ distinct points, the linear span of its difference set $`\{z_u - z_{u'}\}`$ has dimension $\dim(\mathrm{aff}(Z)) \le 1$, so $r - 1 \le 1$, i.e. $r \in \{1, 2\}$.

**Case $r = 2$.** By Lemma 2, the nonzero elements of $Z$ form $`\{\lambda z_S : \lambda \in \mu_d\}`$ for some nonempty $S$ and finite subgroup $`\mu_d`$. Since $`|Z| = 2`$, either $Z \setminus \{0\}$ has size $2$ (so $d = 2$ and $`\mu_2 = \{1, -1\}`$, giving $`Z = \{z_S, -z_S\}`$) or $`|Z \setminus \{0\}| = 1`$ and $0 \in Z$ (so $d = 1$ and $`Z = \{0, z_S\}`$). In both cases $`z_S \in Z`$. Since $`|U| = 2`$ and $`|W| = m - 1`$, we have $\dim V = m - 1$, i.e. $V$ is a hyperplane of $I_m$. Also $`z_S \notin V`$: otherwise $`z_1, z_2 \in V`$ (as both are scalar multiples of $z_S$), so $`U = \{h + z_1, h + z_2\} \subseteq \mathrm{span}(h, V)`$, and then $B \subseteq \mathrm{span}(h, V)$ would span a space of dimension at most $1 + (m - 1) = m < m+1$, contradicting that $B$ is a basis. Because $Z$ contains a nonzero scalar multiple of $z_S$ and $V$ is invariant under multiplication by every element of $Z$, $V$ is invariant under left and right multiplication by $z_S$.

Consider right multiplication $R_z$ by $z = z_S$ on $I_m$:

$$
R_z(x) = x z, \qquad (R_z(x))_i = x_i (C z)_i.
$$

Thus $`R_z = \mathrm{diag}(C z_S)`$, with diagonal entries equal to $1$ for $i \in S$ and equal to

$$
\lambda_i := (C z_S)_i \qquad (i \notin S).
$$

The numbers $`\{\lambda_i : i \notin S\}`$ are algebraically independent over $`K_S = \overline{\mathbb{Q}}(c_{pq} : p,q \in S)`$ (proved in Lemma 2: each $`\lambda_i`$ is a nonzero linear form in fresh variables with nonzero coefficients in $`K_S^*`$). In particular the $`\lambda_i`$ are nonzero, pairwise distinct, none equals $1$, none is a root of unity, and for every integer $d \ge 1$ their $d$-th powers are pairwise distinct and distinct from $1$ (a relation $`\lambda_i^d = \lambda_j^d`$ or $`\lambda_i^d = 1`$ is a nonzero polynomial relation over $K_S$). Moreover $z_S^2 = z_S$ means $R_z(z_S) = z_S$, so $R_z$ is invertible and the line $`\mathbb{C} z_S`$ is a $1$-eigenline. Since $`z_S \notin V`$ and $\dim V = m - 1$, we have $`I_m = V \oplus \mathbb{C} z_S`$, and $V$ is $R_z$-invariant. Therefore the characteristic polynomial of the restriction of $R_z$ to $V$ is obtained from that of $R_z$ on $I_m$ by dividing by $t - 1$; its eigenvalues are

$$
1 \text{ with multiplicity } |S| - 1, \qquad \text{and } \lambda_i \text{ for } i \notin S.
$$

In the basis $W$ of $V$, the matrix of the restriction of $R_z$ to $V$ is a weighted permutation matrix: for $w \in W$, $z w \in \mathbb{C} W \cup \{0\}$ because $u w$ is a product of two basis vectors (with $u = h + z_u$, and $z$ is a scalar multiple of $z_1$ or $z_2$; more directly $V$ is invariant and $W$ is a multiplicative basis of $V$). Since $R_z$ is invertible, every entry weight is nonzero and no $w \in W$ is sent to $0$.

We claim every permutation cycle of this weighted permutation matrix has length $1$. Suppose there is a cycle of length $d \ge 2$, say $`R_z w_j = \mu_j w_{j+1}`$ for $j = 1, \dots, d$ cyclically, with all $`\mu_j \in \mathbb{C}^*`$. On the $d$-dimensional span of the cycle, the characteristic polynomial of the restriction of $R_z$ is $t^d - \Lambda$, where $`\Lambda = \mu_1 \cdots \mu_d`$ (this is the characteristic polynomial of a weighted $d$-cycle matrix: up to sign, the only nonzero cycle cover of the directed cycle is the full cycle, giving constant term $\pm \Lambda$ and all intermediate coefficients zero). Since $\Lambda \ne 0$, the polynomial $t^d - \Lambda$ has $d$ pairwise distinct roots in $\mathbb{C}$ (its derivative $d t^{d-1}$ vanishes only at $0$, which is not a root). Therefore the cycle contributes $d$ distinct eigenvalues to the restriction of $R_z$ on $V$.

Now these $d \ge 2$ distinct eigenvalues must be selected from the multiset $`\{1 \text{ (multiplicity } |S| - 1\text{)}\} \cup \{\lambda_i : i \notin S\}`$:
- If $1$ is a root of $t^d - \Lambda$, then $\Lambda = 1$ and all $d$ distinct roots of $t^d - \Lambda$ are $d$-th roots of unity. Since at most one of the $d$ distinct roots can equal $1$ (and $1$ has multiplicity at most $`|S| - 1`$, but the cycle's $d$ roots are distinct), at least one of the other $d - 1 \ge 1$ roots is some $`\lambda_i`$ ($i \notin S$) or a second occurrence of $1$. It cannot be $1$ (the roots are distinct and the eigenvalue $1$ appears once as a root of $t^d - 1$); hence some $`\lambda_i`$ is a root of unity, contradiction.
- If $1$ is not a root, all $d$ distinct roots belong to $`\{\lambda_i : i \notin S\}`$; picking two distinct roots $`\lambda_i, \lambda_j`$ with $i \ne j$ (the roots are distinct, so $i \ne j$) gives $`(\lambda_i/\lambda_j)^d = 1`$, hence $`\lambda_i^d = \lambda_j^d`$, contradicting the pairwise distinctness of the $d$-th powers.

Thus every cycle has length $1$: every $w \in W$ is an eigenvector of the restriction of $R_z$ to $V$. Because the eigenvalues $`\lambda_i`$ ($i \notin S$) are pairwise distinct and different from $1$, the eigenspace of $R_z$ on $I_m$ for eigenvalue $`\lambda_i`$ is exactly $`\mathbb{C} e_i`$. For each $i \notin S$, the eigenvalue $`\lambda_i`$ occurs with multiplicity $1$ in the characteristic polynomial of the restriction of $R_z$ to $V$, so $W$ contains a nonzero eigenvector $`w_i \in V`$ with eigenvalue $`\lambda_i`$; then $`w_i \in \mathbb{C} e_i \cap V`$, so $`e_i \in V`$ for every $i \notin S$. The remaining $`|S| - 1`$ vectors of $W$ are eigenvectors with eigenvalue $1$, and the eigenvalue 1 eigenspace of $R_z$ in $V$ is $`V \cap I_S`$; call this subset $`W_S \subseteq W`$ (it has $`|S| - 1`$ elements). Consequently $`I_S = \mathbb{C} z_S \oplus (V \cap I_S)`$ and the set $`\{z_S\} \cup W_S`$ spans $I_S$ and has cardinality $`1 + (|S| - 1) = |S|`$, so it is a basis of $I_S$.

We check that $`\{z_S\} \cup W_S`$ is a multiplicative basis of $I_S$, checking all four product types:
- $`z_S z_S = z_S \in \mathbb{C} z_S`$.
- For $`w \in W_S`$, $`w \subseteq I_S`$ and $w z_S = w$ (since $`R_z = \mathrm{diag}(Cz_S)`$ has diagonal entries $1$ on $S$ and $w$ is supported on $S$); also $`z_S w \in I_S`$ because $(z_S w)_i = (z_S)_i (Cw)_i = 0$ for $i \notin S$, and since $u w$ is a product of two basis vectors proportional to a basis element with $h$-coordinate $0$, we have $`z_S w \in \mathbb{C} W \cup \{0\}`$; being supported in $S$, it lies in $`\mathbb{C} W_S \cup \{0\}`$.
- For $`w, w' \in W_S`$, their product lies in $I_S$ (both supported in $S$) and is proportional to an element of $W$ (multiplicativity of $B$, since $h$-coordinate is $0$); an element of $W$ supported in $S$ belongs to $W_S$, so $`w w' \in \mathbb{C} W_S \cup \{0\}`$.
- The case $z_S z_S$ is already covered, and $z_S w$ / $w z_S$ are covered above.

Thus $`\{z_S\} \cup W_S`$ is a multiplicative basis of $`I_S \cong I_{|S|}`$ (the diagonal coefficients for indices in $S$ are still $1$ and the off-diagonal ones remain algebraically independent). By Lemma 1 applied to $I_S$, every element of this basis is a nonzero scalar multiple of a single coordinate vector $e_i$ ($i \in S$). But $z_S$ has full support $`|S|`$ in $I_S$. If $`|S| \ge 2`$, $z_S$ cannot be a scalar multiple of a coordinate vector, contradiction. Therefore $`|S| = 1`$, say $S = \{i\}$; then $z_S = e_i$ (since $`z_{\{i\}} = C_{\{i\}}^{-1} 1 = 1`$), $W_S$ is empty, and the remaining elements of $W$ are nonzero scalar multiples of $e_j$ for $j \notin S = \{i\}$ (as these are exactly the remaining eigenvalue lines $`\lambda_j`$). Write $`W = \{\gamma_j e_j : j \ne i\}`$ with all $`\gamma_j \ne 0`$.

Since $m \ge 2$, choose $j \ne i$. The element $`u = h + z_u \in U`$ corresponding to $z_S$ satisfies $u = h + z_S = h + e_i$ (because $`z_S \in Z`$; in the case $`Z = \{z_S, -z_S\}`$, one of the two elements of $U$ has $z_u = z_S$; in the case $`Z = \{0, z_S\}`$, the nonzero element has $z_u = z_S$). Now $`u \cdot (\gamma_j e_j) \in U \cdot W`$ must be proportional to a basis vector in $B$ or vanish. But

$$
(h + e_i)(\gamma_j e_j) = \gamma_j e_i e_j = \gamma_j c_{ij} e_i \ne 0,
$$

because $`\gamma_j \ne 0`$ and $`c_{ij} \ne 0`$ (off-diagonal transcendental). This vector has $h$-coordinate $0$, so it must be proportional to an element of $W$, i.e. to $`\gamma_k e_k`$ for some $k \ne i$. However it is supported on $\{i\}$ while $`\gamma_k e_k`$ ($k \ne i$) has support $\{k\}$, contradiction. Hence $r = 2$ is impossible.

**Case $r = 1$.** Write $U = \{u\}$ with $u = h + z$, $`z \in I_m`$. Then $`|W| = m`$ and $W$ spans a subspace $`V = \mathrm{span}(W) \subseteq I_m`$ of dimension $`m = \dim I_m`$, so $V = I_m$, and $W$ is a multiplicative basis of $I_m$. By Lemma 1, after a permutation and rescaling of the elements of $W$ (which preserves the multiplicative basis property and the equivalence class), we have

$$
W = \{e_1, \dots, e_m\}.
$$

Now $u^2 = (h + z)^2 = h + z^2$ must be proportional to some basis vector of $B$. Its $h$-coordinate is $1$, and among the elements of $B$ only $u$ has nonzero $h$-coordinate (since $r = 1$); therefore the proportionality scalar is $1$ and $u^2 = u$, i.e. $z^2 = z$.

We classify all idempotents of $I_m$. If $`z \in I_m`$ and $z^2 = z$, let $S = \mathrm{supp}(z)$. If $S$ is empty then $z = 0$. Otherwise for every $i \in S$, $`(z^2)_i = z_i (Cz)_i = z_i \ne 0`$ gives $(Cz)_i = 1$; hence $`C_S z_S = \mathbf{1}_S`$, so $`z_S = C_S^{-1}\mathbf{1}_S = z|_S`$ and $z = z_S$. Conversely both $0$ and every $z_S$ are idempotent. Thus $`z \in \{0\} \cup \{z_S : S \ne \emptyset\}`$.

For every $j \in \{1, \dots, m\}$, the products $u e_j = (h + z) e_j = z e_j$, $e_j u = e_j z$, and $`e_j e_k = c_{jk} e_j`$ must each be zero or proportional to a single basis vector in $B$. In particular, for $z = z_S$ with $S \ne \emptyset$ and any $j$, the vector $z_S e_j$ has coordinates

$$
(z_S e_j)_i = (z_S)_i c_{ij} \qquad (1 \le i \le m).
$$

For $i \in S$, $`(z_S)_i \ne 0`$ and $`c_{ij} \ne 0`$ (if $i \ne j$, $`c_{ij}`$ is transcendental; if $i = j$, $`c_{ii} = 1`$), so $z_S e_j$ has support exactly $S$. If $`|S| \ge 2`$, then $z_S e_j$ is supported on at least two coordinates and hence is not proportional to any coordinate vector $e_k$ (and it is nonzero), contradiction. Therefore $`|S| \le 1`$.

- If $z = 0$, then $`B = \{h, e_1, \dots, e_m\}`$; all products are $h^2 = h$, $h e_j = e_j h = 0$, $`e_i e_j = c_{ij} e_i`$, which are zero or scalar multiples of basis vectors, so this is a multiplicative basis.
- If $S = \{i\}$, then $`z = z_{\{i\}} = e_i`$, so $u = h + e_i$; we check that $`B_i = \{h + e_i, e_1, \dots, e_m\}`$ is multiplicative: $(h + e_i)^2 = h + e_i^2 = h + e_i$; $`(h + e_i) e_j = e_i e_j = c_{ij} e_i`$; $`e_j (h + e_i) = e_j e_i = c_{ji} e_j`$; and $`e_j e_k = c_{jk} e_j`$. Every product is zero or a scalar multiple of a basis vector.

Thus every multiplicative basis of $A_m$ is equivalent to one of the $m + 1$ bases

$$
B_0 = \{h, e_1, \dots, e_m\}, \qquad B_i = \{h + e_i, e_1, \dots, e_m\} \quad (i = 1, \dots, m).
$$

Finally, these $m + 1$ bases are pairwise inequivalent. Recall that equivalence allows only permutation and nonzero rescaling, which preserves the set of projective lines spanned by basis vectors. In every basis $B_i$ ($0 \le i \le m$, with $B_0$ corresponding to $z = 0$), the coordinate vectors $e_j$ ($1 \le j \le m$) span the lines $`\mathbb{C} e_j`$, all of which have $h$-coordinate $0$. The unique basis vector with nonzero $h$-coordinate is:
- $h = (1, 0, \dots, 0)$ in $B_0$;
- $h + e_i = (1, e_i)$ in $B_i$ ($i \ge 1$).

For $i \ge 1$, $h$ is not proportional to $h + e_i$ (compare the $e_i$-coordinate: $0$ versus $1$), and for $i \ne j$ both in $\{1, \dots, m\}$, $h + e_i$ is not proportional to $h + e_j$ (matching the $h$-coordinate forces scalar $1$, then compare the $e_i$-coordinate: $1$ versus $0$). Neither $h$ nor any $h + e_i$ is proportional to a coordinate vector $e_j$ (compare the $h$-coordinate). Hence the $m + 1$ projective line sets are pairwise distinct, so the $m + 1$ bases are pairwise inequivalent. Therefore $N(A_m) = m + 1$. $\square$

---

## 6. Small values of $k$ and conclusion

**$k = 1$.** The one-dimensional complex algebra $\mathbb{C}$ has a unique multiplicative basis class: any basis is $\{v\}$ with $`v \in \mathbb{C}^*`$, and $v^2$ is automatically a scalar multiple of $v$; any two nonzero scalars differ by rescaling. Hence $N(\mathbb{C}) = 1$.

**$k = 2$.** Let $`A_{21}^{1,0}`$ be the two-dimensional algebra with basis $e_1, e_2$ and products

$$
e_1^2 = e_1, \qquad e_1 e_2 = e_1, \qquad e_2 e_1 = 0, \qquad e_2^2 = e_2.
$$

(This is the algebra with $N = 2$ in Proposition `prop:number` of `arXiv:2612.38449v1`; we give a self-contained proof.) In coordinates $(x_1, x_2) = x_1 e_1 + x_2 e_2$ the product is

$$
(x_1, x_2)(y_1, y_2) = \bigl(x_1(y_1 + y_2),\, x_2 y_2\bigr).
$$

Indeed, $e_1^2 = e_1$, $e_1 e_2 = e_1$, $e_2 e_1 = 0$, $e_2^2 = e_2$ give precisely these structure constants. There are no nonzero square-zero elements: $x^2 = (x_1(x_1+x_2), x_2^2) = 0$ implies $x_2 = 0$ and then $x_1^2 = 0$, so $x = 0$.

Let $\{u, v\}$ be any multiplicative basis. Since $u^2, v^2$ are nonzero and each is proportional to $u$ or $v$, consider first the case that neither $u$ nor $v$ lies in the coordinate axes $`\mathbb{C} e_1 \cup \mathbb{C} e_2`$. Write $u = (r_1 u_2, u_2)$ with $`r_1 = u_1/u_2 \in \mathbb{C}^*`$ and $v = (r_2 v_2, v_2)$ with $`r_2 = v_1/v_2 \in \mathbb{C}^*`$. Then $u^2 = u_2^2 (r_1(r_1+1), 1)$. Since $`r_1 \ne 0`$, $u^2$ cannot be proportional to $u = u_2(r_1,1)$ (that would give $r_1(r_1+1) = r_1$, i.e. $r_1 = 0$); so $u^2$ is proportional to $v$. Comparing the first coordinates after cancelling second coordinates gives $r_1(r_1+1) = r_2$. Similarly $v^2$ is proportional to $u$ and gives $r_2(r_2+1) = r_1$. Next $uv = (u_1(v_1+v_2), u_2 v_2) = u_2 v_2 (r_1(r_2+1), 1)$ is nonzero and must be proportional to $u$ or $v$. Proportionality to $u$ gives $r_1(r_2+1) = r_1$, hence $r_1 r_2 = 0$, impossible since $`r_1, r_2 \ne 0`$. Proportionality to $v$ gives $r_1(r_2+1) = r_2$; together with $r_2 = r_1(r_1+1)$ this yields $r_1^3 = 0$, again impossible. Hence at least one of $u, v$ lies in $`\mathbb{C} e_1 \cup \mathbb{C} e_2`$. After permuting and rescaling (preserving the equivalence class), assume either $u = e_1$ or $u = e_2$.

If $u = e_1$, write $v = (v_1, v_2)$ with $`v_2 \ne 0`$ (else $v$ is proportional to $e_1$). Products with $e_1$ are $e_1^2 = e_1$, $e_1 v = (v_1+v_2)e_1$, $v e_1 = (v_1,0) = v_1 e_1$; and $v^2 = (v_1(v_1+v_2), v_2^2)$ cannot be proportional to $e_1$ because $`v_2^2 \ne 0`$. Hence $v^2$ is proportional to $v$, say $v^2 = \lambda v$. Comparing second coordinates gives $`\lambda = v_2`$, and then first coordinates give $v_1(v_1+v_2) = v_2 v_1$, so $v_1^2 = 0$ and $v_1 = 0$. Thus $v = v_2 e_2$, and after rescaling the basis is $`\{e_1, e_2\}`$.

If $u = e_2$, write $v = (v_1, v_2)$ with $`v_1 \ne 0`$ (else $v$ is proportional to $e_2$). Products with $e_2$ are $e_2^2 = e_2$, $v e_2 = (v_1, v_2) = v$, and $e_2 v = (0, v_2) = v_2 e_2$. Now $v^2 = (v_1(v_1+v_2), v_2^2)$ must be proportional to $e_2$ or to $v$. If $v^2$ is proportional to $v$, say $v^2 = \lambda v$: when $`v_2 \ne 0`$, comparing second coordinates gives $`\lambda = v_2`$, and comparing first coordinates gives $v_1(v_1+v_2) = v_2 v_1$, so $v_1 = 0$, impossible; when $v_2 = 0$, $v = v_1 e_1$ gives the first case. Hence $v^2$ is proportional to $e_2$, which forces $v_1(v_1+v_2) = 0$, so $v_2 = -v_1$ and $v = v_1(e_1 - e_2)$. After rescaling the basis is $`\{e_1 - e_2, e_2\}`$.

Thus exactly two equivalence classes occur, represented by $`\{e_1, e_2\}`$ and $`\{e_1 - e_2, e_2\}`$, so $`N(A_{21}^{1,0}) = 2`$.

**$k \ge 3$.** Set $m = k - 1 \ge 2$ and take $A = A_m$ from Section 5. Then $`\dim A_m = m + 1 = k`$ and $N(A_m) = m + 1 = k$ by Theorem 3.

This proves Conjecture 5 for every integer $k \ge 1$; for every $k \ge 3$ the witnessing finite-dimensional complex algebra has dimension exactly $k$. $\blacksquare$

---

## 7. Machine-checked certificates

The proof has been independently checked by:

- `verify/verify_conj5.py`: exact symbolic adjugate specialization for $m = 2, \dots, 5$; exact symbolic verification of all $m + 1$ explicit bases and pairwise inequivalence for $m = 2, \dots, 8$; exhaustive exact $2$-dimensional Gröbner enumeration of $`N(A_{21}^{1,0}) = 2`$ over all $16$ target patterns and both projective charts; exhaustive exact Gröbner verification of $N(I_2) = 1$ and $N(A_2) = 3$ (all cases $r = 1, 2, 3$) for the rational choice $`c_{11} = 1`$, $`c_{12} = 2`$, $`c_{21} = 3`$, $`c_{22} = 1`$; and all $6$ planted-error checks confirming that the hypotheses and the repaired zero-divisor statement are sharp.
- `lean/KaygorodovConj5.lean`: standalone zero-Mathlib Lean $4.37.1$ formalization of the algebraic backbone for arbitrary $m : \mathbb{N}$ and arbitrary commutative ring $K$, including all $m+1$ explicit bases and product identities, pairwise projective inequivalence, the exact matrix specialization $`(I + \varepsilon E_{k\ell})(I - \varepsilon E_{k\ell}) = I`$ and coordinates of $`(Cw)_\ell`$ and $(Cw)_k$, the zero-divisor witness, and the concrete $k = 1$ and $k = 2$ bases, with $0$ sorry, $0$ custom axioms, $0$ `native_decide`, and $0$ warnings.
