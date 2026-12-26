# Complete Closure of Conjecture 5 (`conj:k`): Every Positive Integer $k$ Is Realized as $N(A) = k$

**Status:** `SOTA: COMPLETE_CLOSURE` — complete proof of Conjecture 5 (`conj:k`) for every integer $k \ge 1$; for all $k \ge 3$ the witnessing complex algebra has dimension exactly $k$.

**Target Problem:** I. Kaygorodov, A. Khudoyberdiyev, and R. Yusupov, *"Algebras with a multiplicative basis: 2-dimensional algebras, embeddings, and open questions"*, [`arXiv:2612.38449v1`](https://arxiv.org/abs/2612.38449v1) (Dec 23, 2026), Conjecture 5 (`conj:k`).

**Author and AI disclosure:** Sole human author: **Pranav Bijwe**. The proof and verification artifacts were developed with AI assistance: **Gemini 4 Neon** performed the independent blind-referee audit (5-gate verification and mandatory Lemma 1 repairs), and **DeepSeek** assisted with packaging, exact verification, and the standalone Lean 4 algebraic lower-bound/perturbation core. The constructive lower bound $N(A_m) \ge m+1$ and perturbation identities are kernel-checked in Lean 4, while the upper bound $N(A_m) \le m+1$ is proved in prose in `PROOF.md` and supported by exact symbolic/Gröbner checks in `verify/verify_conj5.py`.

---

## Problem Statement

Let $A$ be a finite-dimensional complex algebra, not assumed associative, commutative, or unital. A basis $`\{b_1, \dots, b_n\}`$ of $A$ is **multiplicative** if for every $i,j$ there exist $k$ and a scalar $c \in \mathbb{C}$ such that $b_i b_j = c b_k$; zero products are allowed. Two multiplicative bases are **equivalent** if they differ by a permutation of the basis vectors and multiplication of each vector by a nonzero scalar. Let $N(A)$ be the number of equivalence classes of multiplicative bases of $A$.

**Conjecture 5 (`conj:k`, arXiv:2612.38449v1).** For every positive integer $k$ there exists a finite-dimensional complex algebra $A$ with $N(A) = k$.

The source paper records that in dimension two only $N \in \{0,1,2,3,4\}$ occur and explicitly notes that no construction realizing, for instance, $k = 5$ is known.

---

## Main Result

**Theorem.** For every integer $k \ge 1$ there exists a finite-dimensional complex algebra $A$ with $N(A) = k$. For every $k \ge 3$ one can take $\dim A = k$.

### Explicit witnessing algebras

- **$k = 1$:** the one-dimensional algebra $A = \mathbb{C}$ has a unique multiplicative basis class, so $N(\mathbb{C}) = 1$.
- **$k = 2$:** the two-dimensional algebra $`A_{21}^{1,0}`$ with basis $e_1, e_2$ and products
  $$e_1^2 = e_1, \qquad e_1 e_2 = e_1, \qquad e_2 e_1 = 0, \qquad e_2^2 = e_2$$
  has exactly two multiplicative bases up to permutation and rescaling, represented by $`\{e_1, e_2\}`$ and $`\{e_1 - e_2, e_2\}`$. Hence $`N(A_{21}^{1,0}) = 2`$. This algebra is the two-dimensional example with $N = 2$ in Proposition `prop:number` of `arXiv:2612.38449v1`; a self-contained elementary proof of $N = 2$ is included in [`PROOF.md`](PROOF.md).
- **$k \ge 3$:** put $m = k - 1 \ge 2$, choose complex numbers $`c_{ij}`$ ($1 \le i \ne j \le m$) algebraically independent over $\overline{\mathbb{Q}}$, set $`c_{ii} = 1`$, and define the $(m+1)$-dimensional algebra
  $$A_m = \mathbb{C} h \oplus I_m, \qquad h^2 = h, \qquad h I_m = I_m h = 0,$$
  where $`I_m = \mathrm{span}\{e_1, \dots, e_m\}`$ has products $`e_i e_j = c_{ij} e_i`$. Then $`\dim A_m = m + 1 = k`$ and $N(A_m) = m + 1 = k$. The $m+1$ inequivalent multiplicative bases are
  $$\{h, e_1, \dots, e_m\} \quad \text{and} \quad \{h + e_r, e_1, \dots, e_m\} \quad (r = 1, \dots, m).$$

The proof that $N(A_m) = m + 1$ is complete and self-contained: Lemma 1 (rigidity of $I_m$: its only multiplicative bases are nonzero scalar coordinate bases), Lemma 2 (finite multiplicatively closed subsets of $I_m$ lie on the line of an idempotent $z_S$ with a finite cyclic scalar subgroup), and Theorem 3 (classification of all multiplicative bases of $A_m$ as exactly the $m+1$ bases above). All mandatory blind-referee repairs are incorporated in [`PROOF.md`](PROOF.md).

---

## Sister Closures on `arXiv:2612.38449v1`

This repository is part of a complete closure set for the open problems of `arXiv:2612.38449v1`:

- **Conjecture 2, Part 1** (`conj:Nq`: $N_q(n) = n + 1$ for every $n \ge 4$ and also $n = 3$): companion release `release_kaygorodov_conj2_nq_part1`.
- **Conjecture 6** (`conj:U`: $U(2) = 4$): [`pranavbijwe/kaygorodov-u2-equals-4-proof`](https://github.com/pranavbijwe/kaygorodov-u2-equals-4-proof).
- **Conjecture 7** (`conj:strict`: every finite-dimensional algebra embeds in a strict magma algebra): companion release `release_kaygorodov_conj7_strict`.
- **Conjecture 8** (`conj:cancel`: dimension-two idempotent cancellation for one-dimensional summands): [`pranavbijwe/kaygorodov-cancel-dim2-idempotent`](https://github.com/pranavbijwe/kaygorodov-cancel-dim2-idempotent).

---

## Verification and Formalization Artifacts

| File | Description |
| :--- | :--- |
| [`PROOF.md`](PROOF.md) | Complete publication-grade proof of Conjecture 5 for all $k \ge 1$, incorporating every Gate 1 and Gate 5 blind-referee repair: explicit zero-divisor handling in Lemma 1, proof that $`\mathrm{span}(B_S) = I_S`$, the omitted $s = 1$ case, the explicit $2 \times 2$ minor specialization eliminating $`\lambda_{\alpha,\beta}`$, the polished Lemma 2 statement and $C_S$ normalization, the explicit $d$-cycle argument and four product-type checks in Theorem 3, the corrected transcendence-degree preamble, and a self-contained algebraic proof that $`N(A_{21}^{1,0}) = 2`$. |
| [`lean/KaygorodovConj5.lean`](lean/KaygorodovConj5.lean) | Standalone zero-Mathlib **Lean 4.37.1** algebraic core (`set_option autoImplicit false`, `0` sorrys, `0` custom axioms, `0` `native_decide`, `0` warnings, 105 public theorems): defines $I_m$ and $`A_m = K h \oplus I_m`$ for arbitrary $m : \mathbb{N}$ and `CommRing K`, proves all $m+1$ explicit bases are linearly independent, spanning, multiplicative, and pairwise projectively inequivalent ($N(A_m) \ge m+1$), proves the $`C = I + \varepsilon E_{k\ell}`$ perturbation identities and zero-divisor witness in $I_m$, and verifies the concrete $k = 1$ and $k = 2$ ($`A_{21}^{1,0}`$) multiplicative bases. |
| [`verify/verify_conj5.py`](verify/verify_conj5.py) | Clean self-contained exact Python + SymPy verifier (`domain=sp.QQ`, zero floating point): exact symbolic adjugate specialization for $m = 2..5$; symbolic verification of all $m+1$ explicit bases and pairwise inequivalence for $m = 2..8$; exhaustive 2D Gröbner count $`N(A_{21}^{1,0}) = 2`$ over all $16$ target patterns and all charts; exhaustive Gröbner verification of $N(I_2) = 1$ and $N(A_2) = 3$ (all $r = 1, 2, 3$) for $C$ with $`c_{11}=1, c_{12}=2, c_{21}=3, c_{22}=1`$; and all 6 Red-Beam planted-error checks (6/6 caught). |
| [`verify/replay.sh`](verify/replay.sh) | One-command deterministic replay: runs the exact Python verifier and type-checks the standalone Lean 4 formalization. |

### Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/KaygorodovConj5.lean`, zero Mathlib, 105 theorems):** Over lightweight local `CommRing` / `IsDomain` classes (instantiated for `Int` and `Rat`), defines `imMul` ($I_m$) and `amMul` ($`A_m = K \times (\mathrm{Fin}\,m \to K)`$) for arbitrary $m : \mathbb{N}$ and proves: (1) all $m+1$ explicit bases `basisFamily (vecZero m)` and `basisFamily (vecE r)` are linearly independent, spanning, multiplicative, and pairwise projectively inequivalent (`basisFamily_linIndep`, `basisFamily_span`, `isMultBasis_B0`, `isMultBasis_Br`, `not_BasesEquiv_B0_Br`, `not_BasesEquiv_Br_Bs`, `family_mult_bases`, `family_bases_pairwise_inequivalent`, `explicit_bases_card`), establishing the constructive lower bound $N(A_m) \ge m + 1$; (2) the exact $C = I + \varepsilon E_{k\ell}$ matrix inverse and perturbation coordinate identities (`matC_mul_matCinv`, `perturbation_algebra`, `perturbation_coordinates`) and the zero-divisor witness `imMul_zero_divisor`; and (3) the concrete $k = 1$ algebra (`k1_mult_basis`, `algebraA_zero_eq_smul_h`) and both explicit multiplicative bases $\{e_1, e_2\}$ and $\{e_1 - e_2, e_2\}$ of $`A_{21}^{1,0}`$ (`imMul_K2_*`, `independent_e0_e1`, `independent_v_e1`).
- **Proved in prose / verified computationally outside Lean 4:** The **upper bound $N(A_m) \le m + 1$** (proving no additional inequivalent multiplicative bases exist) is **not** formalized inside Lean 4: algebraic independence of $c_{ij} \in \mathbb{C}$ over $\overline{\mathbb{Q}}$ / transcendence degree, Lemma 1 (rigidity of $I_m$ via $2 \times 2$ minor specialization), Lemma 2 (finite multiplicatively closed subsets of $I_m$), Theorem 3 (classification of all multiplicative bases of $A_m$), and the upper bound $`N(A_{21}^{1,0}) \le 2`$ are proved in prose in `PROOF.md`. Symbolic adjugate specialization ($m = 2..5$), exhaustive $\mathbb{Q}$-Gröbner basis counts ($`N(A_{21}^{1,0}) = 2`$, $N(I_2) = 1$, $N(A_2) = 3$), and 6 Red-Beam controls run outside Lean 4 in `verify/verify_conj5.py`.

### Quick Replay

```bash
bash verify/replay.sh
```

Individual commands:

```bash
python3 -B verify/verify_conj5.py
lean lean/KaygorodovConj5.lean
```

---

## License

MIT License, Copyright (c) 2026 Pranav Bijwe. See [`LICENSE`](LICENSE).
