module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.DiscreteSubset
import NearlyTrivialGroupActionsImpl.NearlyTrivialGroupActions.Main
import NearlyTrivialGroupActionsImpl.DiscreteGroupsOfFiniteRankPerturbations.Main

/-!
# Solution: Bounded Groups of Finite-Rank Perturbations

Bridges the internal proofs in `NearlyTrivialGroupActionsImpl.NearlyTrivialGroupActions.Main` and
`NearlyTrivialGroupActionsImpl.DiscreteGroupsOfFiniteRankPerturbations.Main` to the exact
specification declared in `Challenge.lean`.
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

/-- The group `G` acts nearly trivially on `X` (Ferenczi–Rosendal, Definition 3.6). -/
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

/-- **Uniform rank bound (Ferenczi–Rosendal Problem 8.10).** -/
theorem exists_isCompl_of_finrank_range_le {G : Subgroup (X ≃L[𝕜] X)} (hb : IsBoundedGroup G)
    (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) {R : ℕ}
    (hR : ∀ g ∈ G, finrank 𝕜 ((g : X →ₗ[𝕜] X) - LinearMap.id).range ≤ R) :
    ∃ F H : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧ finrank 𝕜 F ≤ 2 * R ∧ IsClosed (H : Set X) ∧
      IsCompl F H ∧ ∀ g ∈ G, (∀ x ∈ F, g x ∈ F) ∧ ∀ x ∈ H, g x = x :=
  NearlyTrivialGroupActionsImpl.NearlyTrivialGroupActions.exists_isCompl_of_finrank_range_le
    hb hf hR

/-- **Closed groups characterization of Banach spaces without `c₀`.** -/
theorem tfae_not_containsC0 [CompleteSpace X] : List.TFAE [
    ¬ ContainsC0 𝕜 X,
    ∀ G : Subgroup (X ≃L[𝕜] X), IsBoundedGroup G → IsSOTClosed G →
      (∀ g ∈ G, IsScalarPlusFiniteRank g) → ActsNearlyTrivially G,
    ∀ G : Subgroup (X ≃L[𝕜] X), IsBoundedGroup G → IsSOTClosed G →
      (∀ g ∈ G, IsFiniteRankPerturbation g) → ActsNearlyTrivially G] :=
  NearlyTrivialGroupActionsImpl.NearlyTrivialGroupActions.tfae_not_containsC0

/-- **Discrete groups characterization (Antunes–Ferenczi–Grivaux–Rosendal Question 8.4).** -/
theorem containsC0_iff_exists_infinite_isSOTDiscrete [CompleteSpace X] :
    ContainsC0 𝕜 X ↔ ∃ G : Subgroup (X ≃L[𝕜] X), IsBoundedGroup G ∧
      (∀ g ∈ G, IsFiniteRankPerturbation g) ∧ IsSOTDiscrete G ∧
      (G : Set (X ≃L[𝕜] X)).Infinite :=
  NearlyTrivialGroupActionsImpl.DiscreteGroupsOfFiniteRankPerturbations.containsC0_iff_exists_infinite_isSOTDiscrete

/-- **Reflexive spaces (closed groups).** -/
theorem actsNearlyTrivially_of_reflexive [CompleteSpace X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {G : Subgroup (X ≃L[𝕜] X)} (hb : IsBoundedGroup G) (hcl : IsSOTClosed G)
    (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) : ActsNearlyTrivially G :=
  NearlyTrivialGroupActionsImpl.NearlyTrivialGroupActions.actsNearlyTrivially_of_reflexive
    hX hb hcl hf

/-- **Reflexive spaces (discrete groups).** -/
theorem finite_of_isSOTDiscrete_of_reflexive [CompleteSpace X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {G : Subgroup (X ≃L[𝕜] X)} (hb : IsBoundedGroup G)
    (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) (hd : IsSOTDiscrete G) :
    (G : Set (X ≃L[𝕜] X)).Finite :=
  NearlyTrivialGroupActionsImpl.DiscreteGroupsOfFiniteRankPerturbations.finite_of_isSOTDiscrete_of_reflexive
    hX hb hf hd

/-- **Isometry groups.** -/
theorem isometryGroup_actsNearlyTrivially [CompleteSpace X] (hX : ¬ ContainsC0 𝕜 X)
    (h : ∀ T ∈ isometryGroup 𝕜 X, IsScalarPlusFiniteRank T) :
    ActsNearlyTrivially (isometryGroup 𝕜 X) :=
  NearlyTrivialGroupActionsImpl.NearlyTrivialGroupActions.isometryGroup_actsNearlyTrivially hX h

end NearlyTrivialGroupActions
