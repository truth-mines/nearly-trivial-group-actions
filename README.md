# Bounded Groups of Finite-Rank Perturbations: Near Triviality, Uniform Rank Bounds, and Spaces Without $c_0$

Standalone Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization under the MIT license resolving
Problem 8.10 of V. Ferenczi and C. Rosendal (*Duke Math. J.* 162, 2013), eliminating the
unresolved branch in their Theorem 5.8 (published Theorem 5.11), and characterizing real or
complex Banach spaces containing no copy of $c_0$ via bounded SOT-closed and SOT-discrete groups
of finite-rank perturbations (resolving Question 8.4 of L. Antunes, V. Ferenczi, S. Grivaux, and
C. Rosendal, *Pacific J. Math.* 301, 2019; Problems 5.6–5.7 of F. Cabello Sánchez, V. Ferenczi,
and B. Randrianantoanina, *São Paulo J. Math. Sci.* 16, 2022; and Question 5.1 of L. Antunes and
K. Beanland, *Concrete Operators* 9, 2022).

## Mathematical Problems and Results

Let $X$ be a real or complex normed space (complete where stated), let $\mathrm{GL}(X)$ be the
group of continuous linear automorphisms of $X$, and let $\mathrm{GL}_f(X) \le \mathrm{GL}(X)$ be
the subgroup of finite-rank perturbations of the identity ($g - \mathrm{id}_X$ of finite rank).

1. **Uniform rank bound (Ferenczi–Rosendal Problem 8.10)**: If $G \le \mathrm{GL}(X)$ is bounded
   and $\mathrm{rank}(g - \mathrm{id}_X) \le R$ for all $g \in G$, then $X = F \oplus H$ with
   $F$ $G$-invariant of dimension at most $2R$, $H$ closed, and $g|_H = \mathrm{id}_H$ for all
   $g \in G$. Completeness and separability are not assumed.
2. **Characterization of Banach spaces without $c_0$**: For any real or complex Banach space $X$,
   the following four conditions are equivalent:
   - $X$ contains no subspace isomorphic to $c_0$;
   - every bounded SOT-closed subgroup of $\mathrm{GL}(X)$ consisting of scalar-plus-finite-rank
     automorphisms acts nearly trivially on $X$;
   - every bounded SOT-closed subgroup of $\mathrm{GL}_f(X)$ acts nearly trivially on $X$;
   - every bounded SOT-discrete subgroup of $\mathrm{GL}_f(X)$ is finite.
3. **Reflexive spaces and isometry groups**: On any reflexive Banach space, every bounded
   SOT-closed subgroup of $\mathrm{GL}_f(X)$ acts nearly trivially and every bounded SOT-discrete
   subgroup of $\mathrm{GL}_f(X)$ is finite. On any Banach space containing no copy of $c_0$ whose
   surjective linear isometries are all scalar-plus-finite-rank, the full isometry group acts
   nearly trivially.

## Formal Specification (`Challenge.lean`)

[Challenge.lean](Challenge.lean) declares 8 audited definitions and 6 audited theorems verified
against [Solution.lean](Solution.lean) via [comparator.json](comparator.json):

| Declaration | Role | Summary |
| :--- | :--- | :--- |
| `IsBoundedGroup`, `IsFiniteRankPerturbation`, `IsScalarPlusFiniteRank`, `IsSOTClosed`, `IsSOTDiscrete`, `ActsNearlyTrivially`, `ContainsC0`, `isometryGroup` | Audited definitions (8) | Standard Banach-space operator-group predicates on Mathlib's `X ≃L[𝕜] X`, `Subgroup`, `Submodule`, `IsDiscrete`, and `C₀(ℕ, 𝕜)`. |
| `NearlyTrivialGroupActions.exists_isCompl_of_finrank_range_le` | Audited theorem | Uniform rank bound $\dim F \le 2R$ with pointwise-fixed closed complement $H$ (Ferenczi–Rosendal Problem 8.10). |
| `NearlyTrivialGroupActions.tfae_not_containsC0` | Audited theorem | 3-way equivalence between $\neg\text{ContainsC0}$, near triviality of bounded SOT-closed scalar-plus-finite-rank groups, and near triviality of bounded SOT-closed subgroups of $\mathrm{GL}_f(X)$. |
| `NearlyTrivialGroupActions.containsC0_iff_exists_infinite_isSOTDiscrete` | Audited theorem | Equivalence between $\text{ContainsC0}$ and existence of an infinite bounded SOT-discrete subgroup of $\mathrm{GL}_f(X)$ (AFGR Question 8.4). |
| `NearlyTrivialGroupActions.actsNearlyTrivially_of_reflexive` | Audited theorem | Every bounded SOT-closed subgroup of $\mathrm{GL}_f(X)$ on a reflexive Banach space acts nearly trivially. |
| `NearlyTrivialGroupActions.finite_of_isSOTDiscrete_of_reflexive` | Audited theorem | Every bounded SOT-discrete subgroup of $\mathrm{GL}_f(X)$ on a reflexive Banach space is finite. |
| `NearlyTrivialGroupActions.isometryGroup_actsNearlyTrivially` | Audited theorem | Near triviality of `isometryGroup 𝕜 X` when $X$ contains no copy of $c_0$ and every surjective linear isometry is scalar-plus-finite-rank. |

## Scope Boundaries

- Sharpness counterexamples discussed in the companion manuscript (unboundedness, non-SOT-closed
  subgroups, and the $2R - 1$ lower bound) are not formalized in this repository.
- External literature consequences quoting Ferenczi–Rosendal Theorem 6.6 or Proposition 7.5 are
  not formalized here.

## Repository Layout

- [Challenge.lean](Challenge.lean) — Audited definitions and headline theorem specifications
  (`sorry` only in the specification statements).
- [Solution.lean](Solution.lean) — Exact bridge connecting `Challenge.lean` to the internal proof.
- `NearlyTrivialGroupActionsImpl/` — Complete 34-module transitive proof closure across
  `NearlyTrivialGroupActions/`, `DiscreteGroupsOfFiniteRankPerturbations/`,
  `HereditarilyIndecomposableIsometries/`, and `MazurRotationFiniteRankIsometry/`.
- [comparator.json](comparator.json) — Palomar Comparator specification (`permitted_axioms`:
  `propext`, `Quot.sound`, `Classical.choice`).
- [formalization.yaml](formalization.yaml) — Formalization metadata and provenance disclosure.

## Provenance and Verification

- Adapted from the pinned upstream Lean 4.35.0 development in `tomato414941/truth-mines` at
  commit `3fe9670e3bb4f0e222c67e001332a152655789fc`, with companion manuscript at commit
  `24e2086f846640b11d0d1b518abb9c5a6302aad1`.
- Machine-checked in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) using only the three standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` outside `Challenge.lean`
  and zero `native_decide`.
- Full mechanical verification is run via GitHub Actions using Palomar's pinned reusable workflow
  [palomar-preflight.yml](.github/workflows/palomar-preflight.yml).
