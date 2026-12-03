# Non-Expansion and Sharp Equatorial Cut Asymptotics for Random Gaussian Halfspace Polytopes (MathOverflow 503252)

**Authors:** Shubham Milind Phal and Gemini (Google DeepMind)
**License:** Apache-2.0
**Lean Toolchain:** `leanprover/lean4:v4.35.0-rc2` (Mathlib `v4.35.0-rc2`)

## Overview

This repository contains a complete, self-contained Lean 4 formalization and companion AMS LaTeX paper resolving [MathOverflow Question 503252](https://mathoverflow.net/questions/503252) (*"Are random polytopes expanders?"*, posed by Brayden on October 29, 2025) in the negative and establishing the complete expansion phase diagram for the $1$-skeleton $G(P(X))$ of the random Gaussian halfspace polyhedron $P(X) = \{x \in \mathbb{R}^n : \langle x, X_i \rangle \le 1 \;\forall i < N\}$ with $X_0, \dots, X_{N-1}$ i.i.d. $\mathcal{N}(0, I_n)$:

1. **Universal spherical-shell obstruction and negative resolution** (`Mathoverflow503252.shell_nonexpander_prob_bound`, `Mathoverflow503252.fixed_dim_nonexpander_tendsto`, `Mathoverflow503252.joint_high_dim_nonexpander_tendsto`, `Mathoverflow503252.mathoverflow_503252`): non-asymptotic high-probability bound ($\ge 1 - 3(\log N)^{-1/8}$ for $n \ge 2$ and $\log N \ge 400 n$) proving simultaneous failure of outer-vertex, open-neighborhood, and edge expansion, giving probability $\to 1$ failure in every fixed dimension $n \ge 2$ as $N \to \infty$ and along every joint regime $n_k \to \infty$ with $n_k^{5/4}\log(40\log N_k) / (\log N_k)^{1/4} \to 0$, and refuting uniform vertex expansion across high-dimensional superlinear regimes $n_k \to \infty$, $N_k / n_k \to \infty$.
2. **Exact expected vertex count and integration-by-parts recurrence** (`Mathoverflow503252.expected_vertex_count_eq`, `Mathoverflow503252.equatorial_neg_count_eq`, `Mathoverflow503252.equatorial_vertex_recurrence`): exact finite-$(n, N)$ Gaussian integral for $\mathbb{E}[|V(P(X))|]$, equatorial symmetry $\mathbb{E}[|S_-|] = \frac{1}{2}\mathbb{E}[|V|]$, and exact recurrence linking $n$ to the $(n - 1)$-dimensional equatorial slice.
3. **Sharp universal $1/\sqrt{\pi}$ equatorial limit, small-set wedges, and linear-regime conductance** (`Mathoverflow503252.equatorial_cut_ratio_tendsto`, `Mathoverflow503252.wedge_cut_ratio_bound`, `Mathoverflow503252.linear_regime_conductance_bound`): proves $\sqrt{\frac{n-1}{n}\log(N/n)}\,\mathbb{E}[|\partial_E S_-|]/\mathbb{E}[|S_-|] \to 1/\sqrt{\pi}$ uniformly over all $n \ge 2$ as $N / n \to \infty$ (including $N = n^2$ and $N = \lfloor n \log n \rfloor$), proves uniform $1/m$-wedge boundary collapse $\le 2 m / \sqrt{\frac{n-1}{n}\log(N/n)}$ for all $m \ge 3$, and bounds normalized conductance by $3 / n$ for all $N \ge 12 n$.
4. **Exact Wendel threshold and minimal-facet simplex expansion** (`Mathoverflow503252.prob_bounded_eq_wendel`, `Mathoverflow503252.simplex_conditional_expander`): proves $\mathbb{P}(P(X) \text{ bounded}) = 1 - 2^{-(N-1)}\sum_{k < n}\binom{N-1}{k}$ for all $n, N \ge 1$, and optimal $K_{n+1}$ vertex and edge expansion almost surely given boundedness at $N = n + 1$.

## Repository Structure

- `Mathoverflow503252.lean` (8,698 lines): complete, self-contained Lean 4 proof over 5 selective Mathlib modules (zero `sorry`, zero custom axioms, zero `decide` or `native_decide`, zero `set_option` or heartbeat overrides; strictly standard axioms `propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` (244 lines) and `Solution.lean` (3 lines): pure-Mathlib comparator harness and `comparator.json` covering all 12 exported theorems.
- `paper/mathoverflow_503252.tex` and `paper/mathoverflow_503252.pdf`: self-contained AMS `amsart` manuscript with full proofs, phase-portrait and exact numerical tables, and declaration-level Lean 4 alignment.
- `formalization.yaml`: schema-v0.4 Palomar metadata record.

## Building and Verification

```bash
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
python3 scripts/check-lean-sources.py
```
