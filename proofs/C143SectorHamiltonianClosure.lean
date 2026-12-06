/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C143OccupationSectorSum

@[expose] public section

/-! The literal number blocks define a finite-sector Hamiltonian with a unique
self-adjoint closure on the explicitly maximal square-summability domain. -/
noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal LinearPMap
namespace AbPhLean.C143SectorHamiltonianClosure
open C143UncappedLadderCore C143OccupationHilbert C143LiteralNumberSectors
open C143OccupationSectorSum Physicslib4.Spectral.Unbounded
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev SectorSum (V : Type u) [Fintype V] := lp (SectorHilbert V) 2

/-- Algebraic finite direct sum of the literal exact particle-number sectors. -/
def finiteDomain : Submodule ℂ (SectorSum V) where
  carrier := {f | {m | f m ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' {f g} hf hg := (hf.union hg).subset (by
    intro m hm
    simp only [Set.mem_union, Set.mem_setOf_eq] at *
    by_contra h
    push_neg at h
    exact hm (by simpa only [lp.coeFn_add, Pi.add_apply, h.1, h.2, add_zero]))
  smul_mem' c f hf := hf.subset (by
    intro m hm
    simp only [Set.mem_setOf_eq] at *
    intro h
    exact hm (by simp [h]))

/-- Literal componentwise action on finite sector support. -/
def finiteAction (G : SimpleGraph (Option V)) (J U : ℝ) :
    finiteDomain (V := V) →ₗ[ℂ] SectorSum V where
  toFun f := ⟨fun m => blockOperator m G J U (f.val m), by
    apply memℓp_gen
    apply summable_of_hasFiniteSupport
    apply f.property.subset
    intro m hm hzero
    exact hm (by simp [hzero])⟩
  map_add' f g := by
    apply Subtype.ext
    funext m
    exact (blockOperator m G J U).map_add _ _
  map_smul' c f := by
    apply Subtype.ext
    funext m
    exact (blockOperator m G J U).map_smul c _

/-- The actual finite-sector Hamiltonian as a partially defined linear map. -/
def finiteHamiltonian (G : SimpleGraph (Option V)) (J U : ℝ) :
    SectorSum V →ₗ.[ℂ] SectorSum V :=
  ⟨finiteDomain, finiteAction G J U⟩

@[simp] theorem finiteHamiltonian_apply (G : SimpleGraph (Option V)) (J U : ℝ)
    (f : (finiteHamiltonian G J U).domain) (m : ℕ) :
    finiteHamiltonian G J U f m = blockOperator m G J U (f.val m) := rfl

/-- Symmetry is derived from the already proved literal block matrices. -/
theorem finiteHamiltonian_symmetric (G : SimpleGraph (Option V)) (J U : ℝ) :
    IsSymmetric (finiteHamiltonian G J U) := by
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro m
  rw [finiteHamiltonian_apply, finiteHamiltonian_apply,
    ← ContinuousLinearMap.adjoint_inner_left,
    (blockOperator_selfAdjoint m G J U).adjoint_eq]

/-- All direct-sum requirements are proved for the constructed literal operator. -/
theorem finiteHamiltonian_isDirectSum (G : SimpleGraph (Option V)) (J U : ℝ) :
    IsDirectSumOperator (fun m => blockOperator m G J U) (finiteHamiltonian G J U) where
  isSymmetric := finiteHamiltonian_symmetric G J U
  memDomain f hf := hf
  apply_eq f hf m := rfl

/-- No extra self-adjointness or domain premise is needed: the literal operator is
essentially self-adjoint. -/
theorem finiteHamiltonian_essentiallySelfAdjoint (G : SimpleGraph (Option V)) (J U : ℝ) :
    IsEssentiallySelfAdjoint (finiteHamiltonian G J U) :=
  isEssentiallySelfAdjoint_of_isDirectSumOperator
    (fun m => blockOperator_selfAdjoint m G J U) (finiteHamiltonian_isDirectSum G J U)

/-- The distinguished self-adjoint sector Hamiltonian. -/
def sectorHamiltonian (G : SimpleGraph (Option V)) (J U : ℝ) :
    SectorSum V →ₗ.[ℂ] SectorSum V := (finiteHamiltonian G J U).closure

theorem sectorHamiltonian_selfAdjoint (G : SimpleGraph (Option V)) (J U : ℝ) :
    IsSelfAdjoint (sectorHamiltonian G J U) :=
  (finiteHamiltonian_essentiallySelfAdjoint G J U).isSelfAdjoint_closure

/-- The closure domain is exactly the maximal graph-norm square-summability domain. -/
theorem sectorHamiltonian_domain (G : SimpleGraph (Option V)) (J U : ℝ) :
    ((sectorHamiltonian G J U).domain : Set (SectorSum V)) =
      {ψ | Summable fun m => ‖ψ m‖^2 + ‖blockOperator m G J U (ψ m)‖^2} :=
  domain_closure_eq_directSumDomain
    (fun m => blockOperator_selfAdjoint m G J U) (finiteHamiltonian_isDirectSum G J U)

/-- The closed operator acts by the unchanged literal matrix on every sector. -/
theorem sectorHamiltonian_apply (G : SimpleGraph (Option V)) (J U : ℝ)
    (ψ : (sectorHamiltonian G J U).domain) (m : ℕ) :
    sectorHamiltonian G J U ψ m = blockOperator m G J U (ψ.val m) :=
  closure_apply_eq_of_isDirectSumOperator
    (fun m => blockOperator_selfAdjoint m G J U) (finiteHamiltonian_isDirectSum G J U) ψ m

end AbPhLean.C143SectorHamiltonianClosure
