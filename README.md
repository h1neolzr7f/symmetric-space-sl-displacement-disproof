# The Identity Does Not Minimize $\mathrm{SL}_n(\mathbb{R})$ Symmetric-Space Displacement: A Formally Verified Disproof in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24774524.svg)](https://doi.org/10.5281/zenodo.24774524)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)
[![Kernel Axioms](https://img.shields.io/badge/Axioms-Standard%20Only-brightgreen.svg)](reports/verification_report.json)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X)), `Jasm1ne` ([ORCID 0009-0002-4589-3749](https://orcid.org/0009-0002-4589-3749))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)  
**Problem Reference:** [MathOverflow Question 460923](https://mathoverflow.net/questions/460923) (posed by Sumanta on 2023-12-23, edited 2023-12-26; formalized in Lean 4 as `OMA.S_mo_460923.main` in `lefttosolve2/open-math-agents`)

## Main Result

We formally **disprove** `OMA.S_mo_460923.main` (`OMA.disproof`) inside the Lean 4 kernel, establishing that the identity matrix $I \in X_n = \mathrm{SL}_n(\mathbb{R})/\mathrm{SO}(n)$ does **not** globally minimize the symmetric-space Riemannian displacement $M \mapsto d(M, A M A^\top)$:

- **Explicit Counterexample ($n = 2$):** Taking the parabolic unipotent shear $A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$ and the diagonal positive-definite witness $M = \operatorname{diag}(6/5, 5/6) \in X_2$:
  - $B_1 = I^{-1}(A I A^\top) = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ has $\operatorname{tr}(B_1) = 3$, $\det(B_1) = 1$, and eigenvalues $r_{1,2} = \frac{3 \pm \sqrt{5}}{2} = \varphi^{\pm 2}$, giving
    $$d(I, A I A^\top) = \sqrt{2}\ln\varphi \approx 0.680536289374.$$
  - $B_2 = M^{-1}(A M A^\top) = \begin{pmatrix} 61/36 & 25/36 \\ 1 & 1 \end{pmatrix}$ has $\operatorname{tr}(B_2) = 97/36$, $\det(B_2) = 1$, and exact rational eigenvalues $9/4 = (3/2)^2$ and $4/9 = (2/3)^2$, giving
    $$d(M, A M A^\top) = \sqrt{2}\ln\tfrac{3}{2} \approx 0.573414254956.$$
  - Thus $d(M, A M A^\top) < d(I, A I A^\top)$ with strict gap $\Delta \approx 0.107122034418$ ($15.740826\%$ reduction).
- **Hyperbolic Geometry & Minimal-Denominator Uniqueness:** Under the isometry $X_2 \cong (\mathbb{H}^2, \frac{1}{\sqrt{2}}d_{\mathbb{H}^2})$, $M_y = \operatorname{diag}(y, y^{-1})$ corresponds to $iy \in \mathbb{H}^2$, $A$ acts as $z \mapsto z + 1$, and $d(M_y, A M_y A^\top) = \sqrt{2}\operatorname{arsinh}(1/(2y)) \to 0 = \ell(A)$ as $y \to \infty$. The Lean witness $y = 6/5$ ($p/q = 3/2$) is the unique minimal-denominator rational-eigenvalue counterexample along this vertical geodesic.
- **Complete Characterization:** For any $A \in \mathrm{SL}_n(\mathbb{R})$, $I$ globally minimizes $M \mapsto d(M, A M A^\top)$ on $X_n$ **if and only if $A$ is a normal matrix** ($A A^\top = A^\top A$), with translation length $\ell(A) = \inf_{M \in X_n} d(M, A M A^\top) = \|\lambda(A)\|_2 \le \|\mu(A)\|_2 = d(I, A I A^\top)$.
- **Kernel Hygiene:** `lean/mo-460923.lean` ($105$ lines, $5{,}284$ bytes, $1$ theorem, $0$ auxiliary definitions, $31$ internal `have` steps; SHA-256 `f3c2c7c70efa01be021ec84f9f292a06abb7d343dbd545d3147b1f7a057ed895`), zero `sorry`, zero `axiom`, zero `native_decide`.

## Independent Reproduction (< 1 second)

```bash
# 1. Independently verify Lean hygiene, exact rational matrix algebra, 60-digit Decimal
#    geodesic distances, hyperbolic plane correspondence, rational-eigenvalue scan (48 pairs),
#    higher-dimensional embeddings (n=2,3,4), and SL_2(R) isometry classes (~0.02s)
python3 scripts/01_verify_artifact.py lean/mo-460923.lean lean/OMAStatements/S_mo_460923.lean reports/verification_report.json

# 2. Run automated Claim-Evidence, Lean-Traceability, and Zenodo 100-point Readiness Audit
python3 scripts/03_review_harness.py .

# 3. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_460923
lake env lean mo-460923.lean
```

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-460923.lean`, `lean/OMAStatements/S_mo_460923.lean` | Self-contained Lean 4.33.1 disproof & verbatim statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only exact-arithmetic Python verifier (0.02s) |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / MathOverflow / Crossref / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
