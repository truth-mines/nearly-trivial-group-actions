module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.DiscreteSubset

/-!
# Bounded Groups of Finite-Rank Perturbations: Near Triviality, Uniform Rank Bounds, and Spaces Without `c₀`

Specification of the audited predicates and six main theorems resolving:

1. **Ferenczi–Rosendal Problem 8.10** (*Duke Math. J.* 162 (2013), 1771–1831): any bounded
   subgroup `G ≤ GL(X)` of a real or complex normed space with `rank(g - 1) ≤ R` for all `g ∈ G`
   admits a topological direct-sum decomposition `X = F ⊕ H` with `F` `G`-invariant of dimension
   at most `2 * R`, `H` closed, and `g x = x` for all `g ∈ G` and `x ∈ H`.
2. **Characterization of Banach spaces containing no copy of `c₀`** (eliminating the unresolved
   branch in Ferenczi–Rosendal Theorem 5.8 / 5.11, and resolving Antunes–Ferenczi–Grivaux–Rosendal
   Question 8.4, Cabello Sánchez–Ferenczi–Randrianantoanina Problems 5.6–5.7, and Antunes–Beanland
   Question 5.1): equivalence between `¬ ContainsC0 𝕜 X`, near triviality of all bounded
   SOT-closed subgroups of scalar-plus-finite-rank (or finite-rank-perturbation) automorphisms, and
   finiteness of all bounded SOT-discrete subgroups of finite-rank perturbations.
3. **Reflexive spaces and isometry groups**: corollaries for reflexive Banach spaces and for the
   full surjective linear isometry group of a space containing no copy of `c₀`.

All underlying structures (`RCLike`, `NormedAddCommGroup`, `NormedSpace`, `CompleteSpace`,
`ContinuousLinearEquiv` `X ≃L[𝕜] X`, `Subgroup`, `Submodule`, `FiniteDimensional`,
`Module.finrank`, `IsDiscrete`, `C₀(ℕ, 𝕜)`, `NormedSpace.inclusionInDoubleDual`) come directly
from Mathlib.
-/

@[expose] public section

open Module
open scoped ZeroAtInfty

namespace NearlyTrivialGroupActions

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The group `G` is uniformly bounded in the operator norm. -/
def IsBoundedGroup (G : Subgroup (X ≃L[𝕜] X)) : Prop :=
  ∃ C : ℝ, ∀ g ∈ G, ‖(g : X →L[𝕜] X)‖ ≤ C

/-- The automorphism `g` is a finite-rank perturbation of the identity: `g - 1` has finite rank. -/
def IsFiniteRankPerturbation (g : X ≃L[𝕜] X) : Prop :=
  FiniteDimensional 𝕜 ((g : X →ₗ[𝕜] X) - LinearMap.id).range

/-- The automorphism `g` is the sum of a scalar multiple of the identity and a finite-rank
operator. -/
def IsScalarPlusFiniteRank (g : X ≃L[𝕜] X) : Prop :=
  ∃ c : 𝕜, FiniteDimensional 𝕜 ((g : X →ₗ[𝕜] X) - c • LinearMap.id).range

/-- The group `G` is closed in `GL(X)` for the strong operator topology (pointwise convergence on
`X`). -/
def IsSOTClosed (G : Subgroup (X ≃L[𝕜] X)) : Prop :=
  ∀ T : X ≃L[𝕜] X, (T : X → X) ∈ closure ((fun g : X ≃L[𝕜] X => (g : X → X)) '' G) → T ∈ G

/-- The group `G` is discrete in the strong operator topology (pointwise convergence on `X`). -/
def IsSOTDiscrete (G : Subgroup (X ≃L[𝕜] X)) : Prop :=
  IsDiscrete ((fun g : X ≃L[𝕜] X => (g : X → X)) '' G)

/-- The group `G` acts nearly trivially on `X` (Ferenczi–Rosendal, Definition 3.6): there is a
decomposition `X = F ⊕ H` into `G`-invariant subspaces, with `F` finite-dimensional and `H` closed,
such that every element of `G` acts on `H` as a scalar multiple of the identity. -/
def ActsNearlyTrivially (G : Subgroup (X ≃L[𝕜] X)) : Prop :=
  ∃ F H : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧ IsClosed (H : Set X) ∧ IsCompl F H ∧
    ∀ g ∈ G, (∀ x ∈ F, g x ∈ F) ∧ ∃ c : 𝕜, ∀ x ∈ H, g x = c • x

/-- The normed space `X` contains a subspace linearly homeomorphic to `c₀(ℕ, 𝕜)`. -/
def ContainsC0 (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ Y : Submodule 𝕜 X, Nonempty (C₀(ℕ, 𝕜) ≃L[𝕜] Y)

/-- The group of all surjective linear isometries of `X`, as a subgroup of `X ≃L[𝕜] X`. -/
def isometryGroup (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Subgroup (X ≃L[𝕜] X) where
  carrier := {T | ∀ x, ‖T x‖ = ‖x‖}
  one_mem' := fun _ => rfl
  mul_mem' := fun hS hT x => (hS _).trans (hT x)
  inv_mem' := fun {T} hT x => by
    have h := hT (T.symm x)
    rw [T.apply_symm_apply] at h
    exact h.symm

/-- **Uniform rank bound (Ferenczi–Rosendal Problem 8.10).** Let `G` be a bounded subgroup of
`GL(X)` on a real or complex normed space `X` such that `g - 1` has rank at most `R` for every
`g ∈ G`. Then `X = F ⊕ H` with `F` `G`-invariant of dimension at most `2 * R` and `H` closed such
that every `g ∈ G` is the identity on `H`. -/
theorem exists_isCompl_of_finrank_range_le {G : Subgroup (X ≃L[𝕜] X)} (hb : IsBoundedGroup G)
    (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) {R : ℕ}
    (hR : ∀ g ∈ G, finrank 𝕜 ((g : X →ₗ[𝕜] X) - LinearMap.id).range ≤ R) :
    ∃ F H : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧ finrank 𝕜 F ≤ 2 * R ∧ IsClosed (H : Set X) ∧
      IsCompl F H ∧ ∀ g ∈ G, (∀ x ∈ F, g x ∈ F) ∧ ∀ x ∈ H, g x = x := by
  sorry

/-- **Closed groups characterization of Banach spaces without `c₀`.** For a real or complex Banach
space `X`, the following are equivalent:
1. `X` contains no subspace isomorphic to `c₀`;
2. every bounded SOT-closed subgroup of `GL(X)` whose elements are scalar-plus-finite-rank acts
   nearly trivially on `X`;
3. every bounded SOT-closed subgroup of `GL_f(X)` acts nearly trivially on `X`. -/
theorem tfae_not_containsC0 [CompleteSpace X] : List.TFAE [
    ¬ ContainsC0 𝕜 X,
    ∀ G : Subgroup (X ≃L[𝕜] X), IsBoundedGroup G → IsSOTClosed G →
      (∀ g ∈ G, IsScalarPlusFiniteRank g) → ActsNearlyTrivially G,
    ∀ G : Subgroup (X ≃L[𝕜] X), IsBoundedGroup G → IsSOTClosed G →
      (∀ g ∈ G, IsFiniteRankPerturbation g) → ActsNearlyTrivially G] := by
  sorry

/-- **Discrete groups characterization (Antunes–Ferenczi–Grivaux–Rosendal Question 8.4).** A real
or complex Banach space `X` contains a subspace isomorphic to `c₀` if and only if `GL_f(X)` has an
infinite bounded SOT-discrete subgroup. -/
theorem containsC0_iff_exists_infinite_isSOTDiscrete [CompleteSpace X] :
    ContainsC0 𝕜 X ↔ ∃ G : Subgroup (X ≃L[𝕜] X), IsBoundedGroup G ∧
      (∀ g ∈ G, IsFiniteRankPerturbation g) ∧ IsSOTDiscrete G ∧
      (G : Set (X ≃L[𝕜] X)).Infinite := by
  sorry

/-- **Reflexive spaces (closed groups).** In a reflexive Banach space, every bounded SOT-closed
subgroup of `GL_f(X)` acts nearly trivially. -/
theorem actsNearlyTrivially_of_reflexive [CompleteSpace X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {G : Subgroup (X ≃L[𝕜] X)} (hb : IsBoundedGroup G) (hcl : IsSOTClosed G)
    (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) : ActsNearlyTrivially G := by
  sorry

/-- **Reflexive spaces (discrete groups).** In a reflexive Banach space, every bounded SOT-discrete
subgroup of `GL_f(X)` is finite. -/
theorem finite_of_isSOTDiscrete_of_reflexive [CompleteSpace X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {G : Subgroup (X ≃L[𝕜] X)} (hb : IsBoundedGroup G)
    (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) (hd : IsSOTDiscrete G) :
    (G : Set (X ≃L[𝕜] X)).Finite := by
  sorry

/-- **Isometry groups.** If a Banach space `X` contains no subspace isomorphic to `c₀` and every
surjective linear isometry of `X` is a scalar plus a finite-rank operator, then `isometryGroup 𝕜 X`
acts nearly trivially on `X`. -/
theorem isometryGroup_actsNearlyTrivially [CompleteSpace X] (hX : ¬ ContainsC0 𝕜 X)
    (h : ∀ T ∈ isometryGroup 𝕜 X, IsScalarPlusFiniteRank T) :
    ActsNearlyTrivially (isometryGroup 𝕜 X) := by
  sorry

end NearlyTrivialGroupActions
