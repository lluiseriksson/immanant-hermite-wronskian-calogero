# Exact Immanant–Hermite Wronskian Duality, Weighted Calogero–Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials

**Author:** Lluis Eriksson (`editor@airr.science`)  
**Licenses:** `MIT` (code, Lean 4 formalization, certificates) · `CC-BY-4.0` (manuscript, figures)  
**Companion AIRR Records:** [`ARR-2026-485BEJN7S29HAAW5`](https://airr.science/papers/ARR-2026-485BEJN7S29HAAW5/) (Open Problem 1) · [`ARR-2026-7ZD86H248892ZVHX`](https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/) · [`ARR-2026-53120VGD659Z9V4G`](https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/) (Open Problem 8.1)  
**Verification:** Lean 4.36.0 (`30` audited constructive theorems, `-DwarningAsError=true`, `0 sorry`, `0 Classical.choice`, `0 grind`) · AST-pure zero-float exact-$\mathbb{Q}$ Python (`16/16` certificates `C01–C16` + SHA-256 `MANIFEST.json`) · `79` adversarial `pytest` checks · 3 publication figures (300 DPI) · `pdflatex` manuscript.

---

## Core Results

1. **Exact Immanant–Hermite Wronskian Duality & Universal Reciprocal Root-Sum Law (Theorem 1):**
   - For every partition $\mu \vdash w$ with conjugate $\mu' = (\mu'_1, \dots, \mu'_m)$ ($m = \mu_1$, $k_j = \mu'_{m+1-j} + j - 1$):
     $$\frac{f^\mu}{w!}\,\mu_{K_w}^\mu(u) = \det_{1\le i,j\le m}\!\left(\frac{\mathrm{He}_{\mu'_i-i+j}(u)}{(\mu'_i-i+j)!}\right) = \frac{1}{\prod_{j=1}^m k_j!}\,\mathrm{Wr}(\mathrm{He}_{k_1},\dots,\mathrm{He}_{k_m})(u).$$
   - Conjugation duality $\mu_{K_w}^{\mu'}(u) = i^{-w}\mu_{K_w}^\mu(i u)$ maps purely imaginary roots of $\mu_{K_w}^\mu$ bijectively to non-zero real roots of $H_\mu$.
   - Universal $2$-quotient reciprocal root-sum law for ALL $r \ge 0$: $\frac{e_{v-1}}{e_v} = \sum_{j=1}^v t_j^{-1} = \frac{|\alpha| - |\beta|}{2r + 1}$, plus exact $r = 0$ second tail ratio $6\frac{e_{v-2}}{e_v} = -(a_0-b_0)^2 + v - 4 C_1(\alpha) + 4 C_1(\beta)$.

2. **Zero-Cancellation Frobenius Trivial Monodromy, Calogero–Moser Convexity, & Real Veselov Equivalence (Theorem 2):**
   - Self-contained zero-cancellation Frobenius positivity induction at $E^{d-1}$ proves $c_1(u_i) = 0$ for every triangular multiplicity $m_i = \binom{d_i+1}{2}$: $\frac{u_i}{2} = \sum_{j\neq i}\frac{4 m_j}{(u_i - u_j)^3}$.
   - Strict convexity of $\mathcal{F}_m(u) = \frac{1}{4}\sum m_i u_i^2 + \sum_{i<j}\frac{2 m_i m_j}{(u_i-u_j)^2}$ on $\mathcal{W}_L$ + strict content-minimum uniqueness of $C_1(\lambda_{r,v}) = -v(2r+2v-1)$ proves that **Real Veselov Simplicity implies the entire all-$w$ large-$s$ asymptotic converse of Open Problem 8.1 for every $w \ge 1$**.

3. **Unconditional All-Weight Resolution of Three Infinite Families (Theorem 3 — Zero Conjectures):**
   - **(a) All $2$-column partitions $\mu = (2^a, 1^b)$ ($w \ge 2$):** Proves Veselov's conjecture for all $m = 2$ via Schur's irreducibility theorem for Hermite polynomials, classifying all $2$-column partitions unconditionally.
   - **(b) All non-double empty-$2$-core partitions ($r(\mu) = 0$, $w = 2v \ge 2$):** Conjugation duality + Krein–Adler theorem proves every non-double $r = 0$ partition has a purely imaginary root ($1 - O(e^{-c\sqrt{w}})$ density).
   - **(c) All balanced/wide ($b_0 \ge a_0$ or $C_1(\mu) \ge 0$) & even-part double partitions:** Eliminated in one line ($e_{v-1}/e_v \le 0$; $e_{v-1} = 0$ for every even-part double partition).

4. **Complete Exact-$\mathbb{Q}$ Real-Rootedness, Simplicity, & Large-$s$ Classification for All $w \le 16$ (Theorem 4):**
   - Exact zero-float census across all `914` partitions of $1 \le w \le 16$ certifies `34/914` staircase-tails (`0` exceptions), `0` Veselov multiple non-zero root exceptions, `666/666` exact $Z_{\mathbb{R}}(\mu) = \Lambda(\mu) \le w - 2$, and `17,328/17,328` non-staircase oriented $2$-quotients resolved (`99.52%` by all-$w$ theorems alone; `0` unresolved).

## Reproducing All Artifacts

```bash
lean -DwarningAsError=true lean/ImmanantHermiteWronskian.lean
python3 verify_immanant_hermite_wronskian.py
pytest -v tests/test_adversarial.py
python3 scripts/generate_figures.py
```
