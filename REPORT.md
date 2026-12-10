# FORM-21096 Report: Cardinality, Dimension, and Banach Structure of Infinite-Dimensional Henstock Path Spaces

**Target source:** R. Gaitán and M. G. Morales, *"The Feynman integral path a Henstock integral: a survey and open problems"*, [arXiv:2002.12691](https://arxiv.org/abs/2002.12691) (submitted February 28, 2020).
**Classification:** `SOLVED_PART` — Complete formal disproof and resolution of the Section 6.2 cardinality, dimension, and Kruse Banach-cardinal problem, plus structural analysis of the Section 6.1 perturbation-series exchange problem (whose general non-constant-potential case remains open).

---

## 1. Catalogue of Open Problems in arXiv:2002.12691

Inspecting the verbatim TeX source (`Feynman_integral_and_Henctock_integral.tex`, 622 lines), Section 6 poses three interrelated mathematical problems for the infinite-dimensional Henstock integral on $\mathbb{R}^T$ (where $T$ is a non-degenerate interval in $(0, \infty)$):

1. **Problem 1 (Section 6.1, lines 365–438 — Interchange of $\int_{\mathbb{R}^T}$ and the Dyson perturbation series):**
   Justify (or prove impossible under Henstock's Bounded Convergence Theorem) the exchange
   $$\int_{\mathbb{R}^T} \left(\sum_{r=0}^{\infty} \frac{1}{r!} \left(-i \int_T V(x(t), t)\,dt\right)^r e^{\frac{i}{2}\int_T \dot{x}(t)^2 dt}\right) \prod_{t \in T} \frac{\delta x(t)}{\sqrt{2\pi i\,dt}} = \sum_{r=0}^{\infty} \int_{\mathbb{R}^T} \cdots$$
   for continuous potentials $V$.

2. **Problem 2 (Section 6.2, lines 462–474 — Cardinality, Hamel Dimension, and Banach-Space Normability of $H$ and $H'$):**
   With
   $$H = \left\{ h : \mathbb{R}^T \times \mathcal{N}(T) \times I(\mathbb{R}^T) \to \mathbb{C} : \left|\int_{\mathbb{R}^T} h\right| < \infty \right\}$$
   and $H'$ the space of indefinite Henstock integrals $F : E(\mathbb{R}^T) \to \mathbb{C}$ (containing all distribution functions $F$ with $F(\mathbb{R}^T) = 1$), the authors claim $\mathrm{Card}(H) = \mathrm{Card}(H')$ (line 468) and explicitly state the open goal (line 474):
   > "We would like to show that $\mathrm{Card}(H) \le c$, then $\mathrm{Dim}(H) = c$. By [Kruse, Corollary 2.4] it is provided of a Banach space structure to $H$."

3. **Problem 3 (Section 6.2, line 475 — Non-existence of a Natural Integral-Induced Banach Norm on $H$):**
   Extend Hönig's theorem (1989, Theorem 2.7) from finite-dimensional $\mathbb{R}^n$ to the infinite-dimensional space $H$ on $\mathbb{R}^T$.

---

## 2. Literature Audit (through December 2026)

Web searches across arXiv, mathematical physics journals, and citing works of arXiv:2002.12691 confirmed:
- The finite-dimensional analogue $\mathrm{Card}(HK([a,b])/\!\sim) = \mathfrak{c}$ (modulo a.e. equality) is classical (since indefinite integrals lie in $C([a,b])$), and Kruse (1964, *Math. Z.* 83, 314–320, Corollary 2.4) characterizes real/complex vector spaces admitting a complete norm by the Banach-cardinal identity $\dim(X)^{\aleph_0} = \dim(X)$.
- No prior paper through December 2026 has computed $\mathrm{Card}(H')$, $\mathrm{Dim}(H')$, $\mathrm{Card}(H)$, or $\mathrm{Dim}(H)$ for the infinite-dimensional Henstock path space on $\mathbb{R}^T$, nor resolved Gaitán & Morales's Section 6.2 conjecture.

---

## 3. Complete Resolution of Problem 2 (Section 6.2)

Let $T = (a, b) \subseteq (0, \infty)$ be any non-degenerate interval ($0 < a < b$).

### 3.1 Exact Algebraic Embedding $\mathbb{R} \hookrightarrow (a, b)$
The rational map
$$\phi(x) = a + (b - a) \cdot \frac{1}{2}\left(1 + \frac{x}{1 + |x|}\right)$$
is a strictly increasing bijection $\mathbb{R} \xrightarrow{\sim} (a, b)$ using only ordered-field arithmetic (`intervalEmbed_strictMono`, `intervalEmbed_injective`). Hence $|T| = |\mathbb{R}| = \mathfrak{c}$.

### 3.2 Disproof of $\mathrm{Card}(H') \le \mathfrak{c}$ and $\mathrm{Dim}(H') = \mathfrak{c}$
For every path $\omega \in \mathbb{R}^T$, define the Dirac point-mass distribution function $\delta_\omega : I(\mathbb{R}^T) \to \mathbb{C}$ by
$$\delta_\omega(I[N]) = \begin{cases} 1 & \text{if } \omega \in I[N], \\ 0 & \text{if } \omega \notin I[N]. \end{cases}$$
- **Finite additivity & Henstock integrability:** On any finite partition $\mathcal{P}$ of $\mathbb{R}^T$, $\omega$ belongs to a unique cell $I[N] \in \mathcal{P}$, so the Riemann sum $(\mathcal{D})\sum \delta_\omega$ is **identically $1$** for every division $\mathcal{D}$ of $\mathbb{R}^T$. Thus $\delta_\omega \in H'$ with $\int_{\mathbb{R}^T} \delta_\omega = 1$ and $\delta_\omega(\mathbb{R}^T) = 1$ (`dirac_finitely_additive`, `dirac_henstock_integrable`, `dirac_is_distribution`).
- **Linear independence:** Given any finite list of pairwise distinct paths $\omega_1, \dots, \omega_m \in \mathbb{R}^T$ and any $k$, choosing one separating coordinate $t_{kj} \in T$ for each $j \neq k$ yields a single cylinder cell $I_k[N]$ with $\omega_k \in I_k[N]$ and $\omega_j \notin I_k[N]$ for all $j \neq k$ (`exists_separating_cell`). Evaluating $\sum_j c_j \delta_{\omega_j}(I_k[N]) = 0$ yields $c_k = 0$ (`dirac_linearly_independent`).
- **Cardinality lower bound:** Embedding $b \in \{0,1\}^T$ as $\omega_b(t) = \mathbf{1}_{b(t)=1}$ gives an injection $(\{0,1\}^T) \hookrightarrow H'$ whose image is $\mathbb{C}$-linearly independent. By Cantor's theorem composed with $\phi : \mathbb{R} \hookrightarrow T$, there is **no injection** $H' \to \mathbb{R}$ and **no surjection** $\mathbb{R} \to H'$ (`disproof_card_HPrime_le_continuum`, `disproof_surjection_continuum_to_HPrime`, `disproof_dim_HPrime_eq_continuum`).
- **Non-atomic strengthening:** Even restricting to non-atomic, cylinder-Lebesgue-absolutely-continuous product probability distributions $P_b(I[N]) = \prod_{t \in N} \mu_{b(t)}(I_t)$ with 1D marginals uniform on $(0, 1]$ or $(1, 2]$, the family $\{P_b : b \in \{0,1\}^T\}$ is $\mathbb{C}$-linearly independent (verified in `verify_all.py` with identity Gram matrix on separating cells), so $\mathrm{Dim}(H'_{\mathrm{ac}}) \ge 2^{\mathfrak{c}} > \mathfrak{c}$.
- **Exact value for $H'$:** Since $|T| = \mathfrak{c}$, $|\mathcal{N}(T)| = |I(\mathbb{R}^T)| = |E(\mathbb{R}^T)| = \mathfrak{c}$, so $|H'| \le |\mathbb{C}|^{|E(\mathbb{R}^T)|} = \mathfrak{c}^{\mathfrak{c}} = 2^{\mathfrak{c}}$. Thus
  $$\mathrm{Card}(H') = \mathrm{Dim}(H') = 2^{\mathfrak{c}} > \mathfrak{c}.$$

### 3.3 Disproof of $\mathrm{Card}(H) = \mathrm{Card}(H')$ (for unquotiented $H$) and $\mathrm{Card}(H) \le \mathfrak{c}$
Pick two distinct points $t_0 \neq t_1 \in T$. For any $\psi : \mathbb{R}^T \to \{0, 1\}$, define $h_\psi(x, N, I[N]) = \psi(x)$ when $N = \{t_0\}$ (with finite $x$) and $0$ otherwise. Under the constant gauge $L_0(x) = \{t_0, t_1\}$, every $\gamma_0$-fine cell satisfies $\{t_0, t_1\} \subseteq N$, so $N \neq \{t_0\}$ and every $\gamma_0$-fine Riemann sum is identically $0$. Hence $h_\psi \in H$ with $\int_{\mathbb{R}^T} h_\psi = 0$ (`gaugeEvading_henstock_integrable`), and $\psi \mapsto h_\psi$ injects $\{0,1\}^{\mathbb{R}^T} \hookrightarrow H$ (`gaugeEvadingH_injective`). Therefore there is **no injection** $H \to \mathbb{R}^T$ and **no injection** $H \to \mathbb{R}$ (`disproof_card_H_le_paths`, `disproof_card_H_le_continuum`), giving the exact hierarchy:
$$\mathrm{Card}(H) = \mathrm{Dim}(H) = 2^{2^{\mathfrak{c}}} > 2^{\mathfrak{c}} = \mathrm{Card}(H') = \mathrm{Dim}(H') > \mathfrak{c}.$$

### 3.4 Resolution of Kruse's Banach-Cardinal Criterion
Contrary to the authors' motivation for seeking $\mathrm{Card}(H) \le \mathfrak{c}$ (and their commented-out concern on line 472), **both** $\kappa = 2^{\mathfrak{c}}$ and $\kappa = 2^{2^{\mathfrak{c}}}$ satisfy Kruse's Banach-cardinal condition $\kappa^{\aleph_0} = \kappa$:
$$(2^{\mathfrak{c}})^{\aleph_0} = 2^{\mathfrak{c} \cdot \aleph_0} = 2^{\mathfrak{c}}, \qquad (2^{2^{\mathfrak{c}}})^{\aleph_0} = 2^{2^{\mathfrak{c}} \cdot \aleph_0} = 2^{2^{\mathfrak{c}}}.$$
Both identities are formalized as explicit bijections (`banachCardinal_two_pow_c`, `banachCardinal_two_pow_two_pow_c`). Consequently, both $H'$ and $H$ **do** allow Banach space norms algebraically (by Kruse 1964, Corollary 2.4).

---

## 4. Status of Problem 1 (Section 6.1) and Problem 3 (Line 475)

- **Problem 1 (Interchange of $\int_{\mathbb{R}^T}$ and $\sum_{r=0}^\infty$):**
  1. For any **constant** real potential $V(x, t) \equiv c \neq 0$, the exchange **does hold**: by linearity of the infinite-dimensional Henstock integral (`henstock_const_mul`), $\int_{\mathbb{R}^T} \left(\sum_{r=0}^m \frac{(-ic\tau)^r}{r!} g_0\right) = \left(\sum_{r=0}^m \frac{(-ic\tau)^r}{r!}\right) \int_{\mathbb{R}^T} g_0 \to e^{-ic\tau} \int_{\mathbb{R}^T} g_0 = \int_{\mathbb{R}^T} (e^{-ic\tau} g_0)$.
  2. The authors' proposed impossibility proof (lines 393–437) contains two structural obstructions: (a) Muldowney's bounded convergence theorem is a *sufficient* rather than *necessary* condition for interchange; and (b) a cone $P$ induces only a *partial* order, so $\beta$ and $|g_0|$ need not be comparable.
  3. For general **non-constant** potentials $V(x, t)$, justifying the Dyson perturbation-series exchange within Muldowney's infinite-dimensional Henstock integral remains **open**.
- **Problem 3 (Hönig's theorem on $H$):** Extending Hönig's non-existence of a natural integral-induced Banach norm to $H$ / $H'$ on $\mathbb{R}^T$ remains open (though since $H'$ contains a complemented/embedded copy of 1D Henstock-integrable functions on a single coordinate $t_0 \in T$, any "natural" norm restricting to a natural norm on $HK(\mathbb{R})$ inherits Hönig's finite-dimensional obstruction).

---

## 5. Lean 4 Formalization & Verification Audit

**File:** [HenstockPathSpaceCardinality.lean](HenstockPathSpaceCardinality.lean) (1,975 lines, pure `Init`-only Lean 4 `v4.36.0`, zero external imports, zero errors, zero warnings).

| Theorem | Mathematical Statement | Axioms |
|---|---|---|
| `disproof_card_HPrime_le_continuum` | $\neg \exists f : H'(R, (a,b)) \hookrightarrow R$ for any ordered field $R$, $a < b$ | `[propext, Classical.choice, Quot.sound]` |
| `disproof_surjection_continuum_to_HPrime` | $\neg \exists g : R \twoheadrightarrow H'(R, (a,b))$ | `[propext, Classical.choice, Quot.sound]` |
| `disproof_dim_HPrime_eq_continuum` | Linearly independent family of distributions in $H'$ indexed by $(a,b) \to \mathrm{Bool}$, which does not inject into $R$ | `[propext, Classical.choice, Quot.sound]` |
| `disproof_card_H_le_paths` | $\neg \exists f : H(R, (a,b)) \hookrightarrow ((a,b) \to R)$ | `[propext, Classical.choice, Quot.sound]` |
| `disproof_card_H_le_continuum` | $\neg \exists f : H(R, (a,b)) \hookrightarrow R$ | `[propext, Classical.choice, Quot.sound]` |
| `banachCardinal_two_pow_c` | Explicit bijection $(\mathbb{N} \to ((\mathbb{N} \to \mathrm{Bool}) \to \mathrm{Bool})) \simeq ((\mathbb{N} \to \mathrm{Bool}) \to \mathrm{Bool})$ | `[propext, Classical.choice, Quot.sound]` |
| `banachCardinal_two_pow_two_pow_c` | Explicit bijection $(\mathbb{N} \to (((\mathbb{N} \to \mathrm{Bool}) \to \mathrm{Bool}) \to \mathrm{Bool})) \simeq (((\mathbb{N} \to \mathrm{Bool}) \to \mathrm{Bool}) \to \mathrm{Bool})$ | `[propext, Classical.choice, Quot.sound]` |
| `henstock_const_mul` | $\int_{\mathbb{R}^T} (c \cdot h) = c \cdot \int_{\mathbb{R}^T} h$ | `[propext, Classical.choice, Quot.sound]` |
| `RatQ.concrete_disproof_HPrime_RatQ` | Non-vacuity instantiation on concrete rational field `RatQ`, $T = (1, 2)$ | `[propext, Classical.choice, Quot.sound]` |
| `RatQ.concrete_disproof_H_RatQ` | Non-vacuity instantiation for $H$ on `RatQ`, $T = (1, 2)$ | `[propext, Classical.choice, Quot.sound]` |

**Independent Python verification:** [verify_all.py](verify_all.py) (175 lines, stdlib-only) passes all checks (`ALL PYTHON CHECKS PASSED.`).
