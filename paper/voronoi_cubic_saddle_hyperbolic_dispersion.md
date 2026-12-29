# Adelic Skew-Toric Monodromy, Symmetric Cubic Saddle Multipliers, Envelope Gradients, and Two-Dimensional Interior Plaquette Dispersion on Closed Voronoi Kloosterman Polygons

**MSC 2020:** Primary 11L05, 11F72; Secondary 11N36, 41A60, 11T23  
**Formal Verification:** 64 verified ZFC theorems (`16` per module across `4` modules) in `Lean 4 v4.15.0` + `Mathlib4 v4.15.0` (`autoImplicit = false`)

---

## Abstract

When closed polygons of twisted $\mathrm{GL}_2$ Voronoi--Kloosterman kernels over pairwise coprime moduli $q_1, \dots, q_m$ are opened via six-fraction Bezout reciprocity across a shared anchor modulus $y$, both the finite-ring arithmetic phases and the Archimedean Bessel integrals collapse onto the Hermitian skew-toric map $z \mapsto z - z^{-1}$ subject to closed-loop unit monodromy $\prod_{j=1}^m z_{j,j+1} = 1$. In this paper we establish seven self-contained theorems governing the adelic monodromy, cyclic Loomis--Whitney operator bounds, two-dimensional hyperbolic saddle geometry, symmetric cubic multiplier algebra, envelope gradient homogeneity, and two-dimensional $(k, h_{\mathrm{trans}})$-plaquette dispersion of closed Voronoi polygons, accompanied by a standalone machine-checked formalization of all `64` constituent theorem declarations (`16` per module across `4` modules) in `Lean 4 v4.15.0` (`Mathlib4 v4.15.0`).

1. **Theorem 1.1 (Adelic Skew-Toric Monodromy, Fiber Rigidity & Odd-Character Vanishing):** Proves six-fraction Voronoi Bezout reciprocity, universal commutative-ring all-$m$-gon skew-toric unit monodromy $\prod_{j < m}(q_{j+1} w_j) = 1$ and abelian zero-sum frequency conservation $\sum_{j < m}(s_{j+1} - s_j) = 0$, exact $2$-to-$1$ quadratic skew-toric fiber equivalence $z_1 - z_1^{-1} = z_2 - z_2^{-1} \iff (z_1 - z_2)(z_1 z_2 + 1) = 0$, dyadic $\bmod\,4$ and $p \equiv 3 \pmod 4$ zero-ramification ($t^2 + 1 \not\equiv 0$ and $u^2 + 4 \not\equiv 0$), universal real-valuedness of finite-ring skew-Bessel transforms $\mathcal{J}_p(a; \chi) \in \mathbb{R}$, exact odd Dirichlet character conjugate-pair and odd-polygon vanishing, and $O(p^{-1/2})$ monodromy-diagonal contraction.
2. **Theorem 1.2 (Asymmetric $2\mathrm{D}$ Anchor Contraction, Loomis--Whitney Cycles & $m = 3$ Triangle Optimality):** Establishes a square-root-free $2\mathrm{D}$ asymmetric anchor contraction inequality with unit-Parseval specialization, complex unit-character weight norm invariance saving $1 - \eta_3 \ge +0.358750 > 0$ on $\mathcal{F}_{\mathrm{Row3}}$ and $1 - \sigma' - x_r \ge +0.309708 > 0$ on `shared-r`, universal finite-matrix Frobenius submultiplicativity, inductive all-$m$-cycle Frobenius-trace Loomis--Whitney contraction $(\operatorname{Tr}(A_0 \cdots A_{m-1}))^2 \le \prod_{j < m} \|A_j\|_F^2$, Row 3 $9$-gon and $13$-gon principal/pure-twist clearances, and unique active-twist optimality of the $m = 3$ Voronoi triangle via the $+0.160724 > 0$ polygon step.
3. **Theorem 1.3 ($[4/5, 5/4]$ Stationary Cone, Minimal Coprime Triple $(9, 10, 11)$ & $2\mathrm{D}$ Hyperbolic Saddle Hessian):** Proves same-sign twist locking and the $[4/5, 5/4]$ stationary cone on closed Voronoi triangles, unit-twist umbilic collapse, uniqueness of $(9, 10, 11)$ as the minimal pairwise-coprime distinct positive stationary triple, elimination of $1\mathrm{D}$ Airy unit-edge caustics on distinct twists, universal $2\mathrm{D}$ closed-triangle logarithmic Hessian determinant identity $(g_1'' + g_3'')(g_2'' + g_3'') - (g_3'')^2 = g_1'' g_2'' + g_2'' g_3'' + g_3'' g_1''$, and universal strict negativity $\det\operatorname{Hess}(\Phi_\triangle) = 4(\lambda^*)^2(t_1 t_2 + t_2 t_3 + t_3 t_1) < 0$ across $(-1, 1)^2 \setminus \{(0, 0)\}$.
4. **Theorem 1.4 (Symmetric Cubic Saddle-Multiplier Equation & Cone-Wide Uniqueness):** Derives via exact degree-$4$ algebraic cancellation the symmetric cubic saddle-multiplier equation $P(\lambda) := 2 h_1 h_2 h_3 \lambda^3 - (h_1^2 + h_2^2 + h_3^2)\lambda^2 + 1 = 0$, equal-twist double-root factorization $(h\lambda - 1)^2(2h\lambda + 1)$, distinct-twist lower boundary negativity $h_1^2 P(1/h_1) = -(h_3 - h_2)^2 < 0$, tight and universal upper brackets $h_1^2 h_2^2 P(h_3/(h_1 h_2)) = (h_3^2 - h_1^2)(h_3^2 - h_2^2) > 0$ and $P(\lambda_{\mathrm{hi}}) = 1 > 0$, and strict monotonicity on $[1/h_1, \infty)$ across the entire $[4/5, 5/4]$ cone.
5. **Theorem 1.5 (Zero-Sum Hyperbolic Tangent Triple-Product Critical Phase):** Proves $t_1 + t_2 + t_3 = -t_1 t_2 t_3$ for $t_3 = -(t_1 + t_2)/(1 + t_1 t_2)$, non-vanishing critical saddle phase $\Psi(h_1, h_2, h_3) = -2\lambda^* t_1 t_2 t_3 \neq 0$ on distinct twists, antipodal skew-symmetry and unit Maslov index pairing $e^{i\pi/4} e^{-i\pi/4} = 1$, strict positivity $\Psi > 0$, and tangent ordering $0 < t_1 < t_2 < -t_3 < 1$ on $0 < h_1 < h_2 < h_3$.
6. **Theorem 1.6 (Envelope-Theorem Saddle Gradient, Euler Degree-$(-1)$ Homogeneity & $B$-Process Window):** Proves $g_j := \partial_{h_j}\Psi = -2\lambda^* t_j / h_j$, Euler degree-$(-1)$ homogeneity $\sum_{j=1}^3 h_j g_j = -\Psi$, opposite-sign transverse monotonicity $g_1 - g_3 < 0$, transverse shear $g_3 - g_1 > 0$, projective non-radiality, and the dual-frontier van der Corput $B$-process sweet-spot window $Y \ll \Lambda_{\mathrm{anc}} \ll Y^2$ with smooth-anchor savings $\le -0.103250 < 0$ ($\mathcal{F}_{\mathrm{Row3}}$) and $\le -0.140801 < 0$ (`shared-r`).
7. **Theorem 1.7 (Double-Conjugate $(k, h_{\mathrm{trans}})$-Plaquette Dispersion, Semi-Diagonal Annihilation & Interior Kuzmin--Landau Separation):** Establishes the remainder-free double-conjugate plaquette second-difference factorization, sub-fifth and sub-half $B$-process thresholds ($22/111 < 1/5$, $55/207 < 1/2$, $10287/27890 < 37/100 < 1/2$), umbilic/pinned-ray/hyperplane clearances, exact parameter-canceling full-diagonal clearances ($-0.061500$ and $-0.180003$), complete $1\mathrm{D}$ semi-diagonal simultaneous clearances ($-0.019750, -0.030750, -0.165952, -0.003764 < 0$), $4$-way boundary-to-interior dichotomy, and quantitative $4$-corner interior Kuzmin--Landau phase separation floor.

---

## 1. Key Algebraic and Analytic Identities

### 1.1 Adelic Skew-Toric Monodromy and Loomis--Whitney Contraction (Theorems 1.1--1.2)

Over any commutative ring $R$, whenever $m_1 u_1 + q_1 v_1 = 1$ and $m_2 u_2 + q_2 v_2 = 1$, two-fraction Voronoi reciprocity eliminates $(q_1, q_2)$ from modular denominators:

$$(q_2 u_1)(q_2 m_1 m_2) - (q_1 u_2)(q_1 m_1 m_2) = (q_2^2 m_2 - q_1^2 m_1) - (q_1 q_2)(q_2 m_2 v_1 - q_1 m_1 v_2).$$

Around any closed $m$-gon ($q_m = q_0$, $q_j w_j = 1$ in $R$, $s_m = s_0$ in $A$),

$$\prod_{j=0}^{m-1} (q_{j+1} w_j) = 1, \qquad \sum_{j=0}^{m-1} (s_{j+1} - s_j) = 0.$$

Over any field $F$, $z_1 - z_1^{-1} = z_2 - z_2^{-1} \iff (z_1 - z_2)(z_1 z_2 + 1) = 0 \iff (z_1 = z_2 \lor z_1 = -z_2^{-1})$, $(z - z^{-1})^2 + 4 = (z + z^{-1})^2$, and for every prime $p \equiv 3 \pmod 4$, Fermat's Little Theorem in $\mathbb{F}_p$ proves $p \nmid (t^2 + 1)$ and $p \nmid (u^2 + 4)$. Throughout the quantitative benchmarks, the Row 3 frontier denotes $\mathcal{F}_{\mathrm{Row3}} = \{(\sigma, u, \eta_3) : \sigma \in [0.5103, 0.5110],\ u \in [0.0840, 0.0845],\ \eta_3 \in [0.5725, 0.64125]\}$ (with five-equal-share benchmark $(.20)^5$ at $\eta_3 = 0.6000$) and `shared-r` denotes $\mathcal{F}_{\mathrm{shr}} = \{(\sigma', x_r, h_{\mathrm{exp}}) : \sigma' \in [0.570182, 0.570288],\ x_r \in [0.120002, 0.120004],\ h_{\mathrm{exp}} \in [0.352478, 0.364314]\}$. For $\mathcal{J}_p(a; \chi) := \sum_{x \in \mathbb{F}_p^\times} \chi(x) e(a(x - x^{-1})/p)$, pairing $x \leftrightarrow x^{-1}$ forces $\mathcal{J}_p(a; \chi) \in \mathbb{R}$, while $\iota(x) = -x^{-1}$ yields $\mathcal{J}_p(a; \bar{\chi}) = \chi(-1)\mathcal{J}_p(a; \chi)$, forcing $\mathcal{J}_p(a; \chi) + \mathcal{J}_p(a; \bar{\chi}) = 0$ and $\sum_{\chi(-1)=-1} \prod_{j=1}^{2r+1} \mathcal{J}_p(a_j; \chi) = 0$. Cyclic Frobenius contraction gives for every $m \ge 2$:

$$\big(\operatorname{Tr}(A_0 A_1 \cdots A_{m-1})\big)^2 \le \prod_{j=0}^{m-1} \|A_j\|_F^2.$$

### 1.2 Stationary Cone, Hyperbolic Hessian, and Symmetric Cubic Saddle Equation (Theorems 1.3--1.4)

For $\Phi_\triangle(\xi_1, \xi_2; h) = \sum_{j=1}^3 \frac{2\sinh\xi_j}{h_j}$ with $\xi_3 = -(\xi_1 + \xi_2)$ and $u_j = e^{\xi_j} \in [1/2, 2]$, stationary points satisfy $\cosh\xi_j = \lambda h_j$ with $\frac{4}{5} \le \frac{h_i}{h_j} \le \frac{5}{4}$, selecting $(9, 10, 11)$ as the unique minimal pairwise-coprime distinct positive stationary triple. Setting $t_j = \tanh\xi_j \in (-1, 1)$, so $t_3 = -\frac{t_1 + t_2}{1 + t_1 t_2}$, every non-umbilic point $(t_1, t_2) \in (-1, 1)^2 \setminus \{(0, 0)\}$ is a non-degenerate $2\mathrm{D}$ hyperbolic saddle:

$$\det\operatorname{Hess}(\Phi_\triangle) = 4\lambda^2(t_1 t_2 + t_2 t_3 + t_3 t_1) = -4\lambda^2\,\frac{(t_1 + t_2)^2 - t_1 t_2(1 + t_1 t_2)}{1 + t_1 t_2} < 0.$$

Substituting $c_j = \lambda h_j$ into $(c_3 - c_1 c_2)^2 - (c_1^2 - 1)(c_2^2 - 1) = 0$ cancels $\lambda^4 h_1^2 h_2^2$ identically:

$$(\lambda h_3 - \lambda^2 h_1 h_2)^2 - (\lambda^2 h_1^2 - 1)(\lambda^2 h_2^2 - 1) = -\big(2 h_1 h_2 h_3 \lambda^3 - (h_1^2 + h_2^2 + h_3^2)\lambda^2 + 1\big) = 0,$$

pinching a unique super-threshold root $\lambda^* \in \big(\frac{1}{h_1}, \frac{h_3}{h_1 h_2}\big)$ via $h_1^2 P(1/h_1) = -(h_3 - h_2)^2 < 0$, $h_1^2 h_2^2 P\big(\frac{h_3}{h_1 h_2}\big) = (h_3^2 - h_1^2)(h_3^2 - h_2^2) > 0$, and $3 h_2 h_3 - (h_1^2 + h_2^2 + h_3^2) = (h_2^2 - h_1^2) + (h_3 - h_2)(2 h_2 - h_3) \ge 0$.

### 1.3 Triple-Product Critical Phase, Envelope Gradient, and $2\mathrm{D}$ Plaquette Dispersion (Theorems 1.5--1.7)

Under $t_3 = -\frac{t_1 + t_2}{1 + t_1 t_2}$, one has $t_1 + t_2 + t_3 = -t_1 t_2 t_3$, so on the positive branch $0 < h_1 < h_2 < h_3$ ($0 < t_1 < t_2 < -t_3 < 1$):

$$\Psi(h_1, h_2, h_3) = 2\lambda^*(t_1 + t_2 + t_3) = -2\lambda^* t_1 t_2 t_3 > 0, \qquad g_j := \frac{\partial\Psi}{\partial h_j} = -\frac{2\lambda^* t_j}{h_j},$$

$$h_1 g_1 + h_2 g_2 + h_3 g_3 = -\Psi(h_1, h_2, h_3), \qquad g_3 - g_1 = 2\lambda^*\left(\frac{t_1}{h_1} + \frac{-t_3}{h_3}\right) > 0.$$

After van der Corput $B$-process inversion in $y \sim Y$ ($Y \ll \Lambda_{\mathrm{anc}} \ll Y^2$), $2\mathrm{D}$ $(k, h_{\mathrm{trans}})$-plaquette differencing of $2\sqrt{k X \Psi(h)}$ obeys the exact remainder-free double-conjugate identity

$$(\sqrt{k_1}\sqrt{\Psi'} - \sqrt{k_1}\sqrt{\Psi}) - (\sqrt{k_2}\sqrt{\Psi'} - \sqrt{k_2}\sqrt{\Psi}) = \frac{(k_1 - k_2)(\Psi' - \Psi)}{(\sqrt{k_1} + \sqrt{k_2})(\sqrt{\Psi'} + \sqrt{\Psi})} > 0,$$

with full-diagonal clearances $\sigma - \eta_3 \le -0.061500 < 0$ (Row 3) and $-\frac{3}{2} x_r \le -0.180003 < 0$ (`shared-r`), complete $1\mathrm{D}$ semi-diagonal clearances $-0.019750, -0.030750, -0.165952, -0.003764 < 0$, and $4$-corner interior Kuzmin--Landau floor $d_2 \ge \frac{(k_1 - k_2)(\Psi_2 - \Psi_1)}{2\sqrt{K}\sqrt{\Psi_{\max}}} > 0$.

---

## 2. Numerical Benchmark Tables

### Table 1: Skew-Toric Fiber Rigidity and Odd-Character Skew-Bessel Vanishing ($p = 7 \dots 43$)

| $p$ | $p \bmod 4$ | Ram. Roots | $\lvert\operatorname{Im}(\tau_p)\rvert$ | $\max\lvert\operatorname{Im}\mathcal{J}_p\rvert$ | Odd-Char. Van. | $\lvert\mathcal{M}_p\rvert/(p-1)^2$ | Weil $2\sqrt{p}/(p-1)$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 3 | 0 | 3 | 3.7e-15 | 7.8e-15 | 0.02778 | 0.88192 |
| 11 | 3 | 0 | 5 | 1.1e-14 | 1.4e-14 | 0.00801 | 0.66332 |
| 13 | 1 | 2 | 7 | 1.4e-14 | 9.1e-14 | 0.00359 | 0.60093 |
| 17 | 1 | 2 | 9 | 3.8e-14 | 8.0e-13 | 0.09765 | 0.51539 |
| 19 | 3 | 0 | 9 | 4.8e-14 | 1.1e-12 | 0.08490 | 0.48432 |
| 23 | 3 | 0 | 11 | 5.5e-14 | 7.2e-14 | 0.01871 | 0.43598 |
| 29 | 1 | 2 | 15 | 9.9e-14 | 3.6e-12 | 0.01257 | 0.38465 |
| 31 | 3 | 0 | 15 | 1.1e-13 | 4.2e-12 | 0.00421 | 0.37118 |
| 37 | 1 | 2 | 19 | 1.4e-13 | 2.9e-12 | 0.04053 | 0.33793 |
| 41 | 1 | 2 | 21 | 1.8e-13 | 2.6e-12 | 0.02119 | 0.32016 |
| 43 | 3 | 0 | 21 | 1.5e-13 | 2.6e-13 | 0.02587 | 0.31226 |

### Table 2: Cubic Saddle Multiplier, Hyperbolic Hessian, Critical Phase, and Envelope Gradient

| Triple $(h_1, h_2, h_3)$ | Cubic Root $\lambda^*$ | $\det\operatorname{Hess}(\Phi_\triangle)$ | Phase $\Psi(h)$ | $\lvert\sum h_j g_j + \Psi\rvert$ | Shear $g_3 - g_1$ |
| :--- | ---: | ---: | ---: | ---: | ---: |
| $(9, 10, 11)$ | 0.11290769 | -0.015208 | 0.01104804 | 9.5e-17 | +0.01663273 |
| $(11, 12, 13)$ | 0.09212494 | -0.008645 | 0.00699934 | 3.5e-17 | +0.01051136 |
| $(13, 14, 15)$ | 0.07780025 | -0.005379 | 0.00476039 | 1.1e-16 | +0.00713965 |
| $(13, 15, 16)$ | 0.07745193 | -0.007442 | 0.00543291 | 9.1e-17 | +0.00710813 |
| $(14, 15, 17)$ | 0.07354836 | -0.006403 | 0.00888889 | 2.9e-17 | +0.00769839 |
| $(15, 16, 17)$ | 0.06732922 | -0.003572 | 0.00340963 | 9.7e-16 | +0.00511006 |
| $(16, 17, 19)$ | 0.06413018 | -0.004382 | 0.00653952 | 3.1e-16 | +0.00565296 |
| $(17, 18, 19)$ | 0.05934158 | -0.002492 | 0.00254044 | 2.8e-16 | +0.00380580 |
| $(17, 19, 20)$ | 0.05913875 | -0.003519 | 0.00296998 | 7.9e-16 | +0.00387554 |
| $(17, 19, 21)$ | 0.05982708 | -0.004460 | 0.00628180 | 2.5e-17 | +0.00473305 |

### Table 3A: Dual-Frontier $B$-Process Plaquette Diagonal and Semi-Diagonal Clearances

| Frontier Benchmark Corner | $\log_X K^*$ | Smooth Save | Full Diag | Semi ($h' = h$) | Semi ($k_1 = k_2$) |
| :--- | ---: | ---: | ---: | ---: | ---: |
| $\mathcal{F}_{\mathrm{Row3}}$ Worst $(.5110, .5725)$ | +0.083500 | -0.172000 | -0.061500 | -0.019750 | -0.030750 |
| $\mathcal{F}_{\mathrm{Row3}}$ $(.20)^5$ $(.5110, .6000)$ | +0.111000 | -0.144500 | -0.089000 | -0.033500 | -0.044500 |
| $\mathcal{F}_{\mathrm{Row3}}$ Top-$\eta_3$ $(.5110, .64125)$ | +0.152250 | -0.103250 | -0.130250 | -0.054125 | -0.065125 |
| `shared-r` Min-$x_r$ $(.570288, .120002)$ | +0.028102 | -0.140804 | -0.180003 | -0.165952 | -0.003764 |
| `shared-r` Low-$\sigma'$ $(.570182, .120002)$ | +0.027890 | -0.140963 | -0.180003 | -0.166058 | -0.003764 |
| `shared-r` Max-$x_r$ $(.570288, .120004)$ | +0.028106 | -0.140801 | -0.180006 | -0.165953 | -0.003767 |

### Table 3B: $2\mathrm{D}$ Interior Double-Conjugate Plaquette Kuzmin--Landau Separation Benchmarks

| Interior Plaquette $(h \to h')$, $(k_1, k_2)$ | $\Psi(h)$ | $\Psi(h')$ | Increment $d_2$ | KL Floor | Identity Err |
| :--- | ---: | ---: | ---: | ---: | ---: |
| Rational Witness $(25, 9) \times (16, 4)$ | 4.000000 | 16.000000 | 8.000000 | 4.800000 | 0.0e+00 |
| $(22, 23, 25) \to (21, 23, 26)$, $(25, 16)$ | 0.003110 | 0.006137 | 0.045145 | 0.034777 | 6.9e-18 |
| $(28, 29, 31) \to (27, 29, 32)$, $(36, 25)$ | 0.001756 | 0.003460 | 0.033838 | 0.026558 | 1.0e-16 |
| $(32, 35, 37) \to (31, 35, 38)$, $(49, 36)$ | 0.001603 | 0.002825 | 0.026239 | 0.021358 | 3.8e-17 |
| $(35, 37, 39) \to (33, 37, 41)$, $(64, 49)$ | 0.001186 | 0.003358 | 0.047016 | 0.035137 | 5.6e-17 |
| $(40, 41, 43) \to (39, 41, 44)$, $(81, 64)$ | 0.000746 | 0.001468 | 0.022018 | 0.017807 | 3.5e-17 |

---

## 3. Foundational Transparency & Standalone Lean 4.15.0 Verification

All `64` theorems across `Paper9AdelicSkewToricAndLoomisWhitney.lean` (`16` theorems), `Paper9StationaryConeAndHyperbolicHessian.lean` (`16` theorems), `Paper9TanhTriplePhaseAndEnvelopeGradient.lean` (`16` theorems), and `Paper9PlaquetteDoubleConjugateAndInteriorDispersion.lean` (`16` theorems) compile cleanly under `leanprover/lean4:v4.15.0` (`autoImplicit = false`) and depend solely on standard ZFC kernel axioms `{propext, Classical.choice, Quot.sound}` as audited by `VerifyPaper9Axioms.lean`.
