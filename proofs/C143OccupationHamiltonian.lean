/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C143SectorHamiltonianClosure

@[expose] public section

/-! A self-adjoint realization on the literal occupation Hilbert completion,
transported through the proved coefficient-preserving number-sector unitary. -/
noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal LinearPMap
namespace AbPhLean.C143OccupationHamiltonian
open C143UncappedLadderCore C143OccupationHilbert C143LiteralNumberSectors
open C143OccupationSectorSum C143SectorHamiltonianClosure Physicslib4.Spectral.Unbounded

section Pullback
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

/-- Concrete unitary pullback of a partially defined operator, including its domain. -/
def pullPMap (e : E ≃ₗᵢ[ℂ] F) (A : F →ₗ.[ℂ] F) : E →ₗ.[ℂ] E where
  domain := A.domain.comap e.toLinearMap
  toFun := {
    toFun := fun x => e.symm (A ⟨e x.val, x.property⟩)
    map_add' := by
      intro x y
      rw [← map_add e.symm, ← A.map_add]
      congr 2
      apply Subtype.ext
      exact e.map_add x.val y.val
    map_smul' := by
      intro c x
      simp only [RingHom.id_apply]
      rw [← map_smul e.symm, ← A.map_smul]
      congr 2
      apply Subtype.ext
      exact e.map_smul c x.val }

@[simp] theorem pullPMap_mem_domain (e : E ≃ₗᵢ[ℂ] F) (A : F →ₗ.[ℂ] F) (x : E) :
    x ∈ (pullPMap e A).domain ↔ e x ∈ A.domain := Iff.rfl

@[simp] theorem pullPMap_apply (e : E ≃ₗᵢ[ℂ] F) (A : F →ₗ.[ℂ] F)
    (x : (pullPMap e A).domain) :
    pullPMap e A x = e.symm (A ⟨e x.val, x.property⟩) := rfl

/-- Self-adjointness survives this literal unitary domain transport. -/
theorem pullPMap_selfAdjoint (e : E ≃ₗᵢ[ℂ] F) (A : F →ₗ.[ℂ] F)
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (pullPMap e A) := by
  let R := pullPMap e A
  have hR : HasDenseDomain R :=
    hA.dense_domain.preimage e.toHomeomorph.isOpenMap
  have hAeq : A† = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hsymA : IsSymmetric A :=
    (isSymmetric_iff_le_adjoint hA.dense_domain).mpr (by rw [hAeq])
  have hsymR : IsSymmetric R := by
    intro x y
    rw [← e.inner_map_map (x : E) (R y), ← e.inner_map_map (R x) (y : E)]
    simp only [R, pullPMap_apply, e.apply_symm_apply]
    exact hsymA ⟨e x.val, x.property⟩ ⟨e y.val, y.property⟩
  have hle : R ≤ R† := (isSymmetric_iff_le_adjoint hR).mp hsymR
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply (LinearPMap.eq_of_le_of_domain_eq hle ?_).symm
  apply Submodule.ext
  intro x
  constructor
  · intro hx; exact hle.1 hx
  · intro hx
    let ψ : R†.domain := ⟨x, hx⟩
    have he : e x ∈ A†.domain := by
      apply LinearPMap.mem_adjoint_domain_of_exists
      refine ⟨e (R† ψ), ?_⟩
      intro χ
      let ξ : R.domain := ⟨e.symm χ.val, by
        change e (e.symm χ.val) ∈ A.domain
        simpa only [e.apply_symm_apply] using χ.property⟩
      have hid := LinearPMap.adjoint_isFormalAdjoint hR ψ ξ
      simpa only [R, pullPMap_apply, ξ, ψ, e.apply_symm_apply,
        ← e.inner_map_eq_flip] using hid
    change e x ∈ A.domain
    rwa [hAeq] at he
/-- Symmetry is preserved by the same explicit unitary pullback. -/
theorem pullPMap_symmetric (e : E ≃ₗᵢ[ℂ] F) (A : F →ₗ.[ℂ] F)
    (hA : IsSymmetric A) : IsSymmetric (pullPMap e A) := by
  intro x y
  rw [← e.inner_map_map (x : E) (pullPMap e A y),
    ← e.inner_map_map (pullPMap e A x) (y : E)]
  simp only [pullPMap_apply, e.apply_symm_apply]
  exact hA ⟨e x.val, x.property⟩ ⟨e y.val, y.property⟩

 theorem pullPMap_mono (e : E ≃ₗᵢ[ℂ] F) {A B : F →ₗ.[ℂ] F} (hAB : A ≤ B) :
    pullPMap e A ≤ pullPMap e B := by
  refine ⟨fun x hx => hAB.1 hx, ?_⟩
  intro x y hxy
  exact congrArg e.symm (hAB.2 (congrArg e hxy))

/-- The ranges at non-real spectral parameters retain their concrete density under transport. -/
theorem dense_range_pullPMap (e : E ≃ₗᵢ[ℂ] F) (A : F →ₗ.[ℂ] F) (c : ℂ)
    (hA : Dense (range (subSmul A c) : Set F)) :
    Dense (range (subSmul (pullPMap e A) c) : Set E) := by
  apply (hA.preimage e.toHomeomorph.isOpenMap).mono
  intro x hx
  obtain ⟨y, hy⟩ := mem_range.mp hx
  let z : (pullPMap e A).domain := ⟨e.symm y.val, by
    change e (e.symm y.val) ∈ A.domain
    simpa only [e.apply_symm_apply, subSmul_domain] using y.property⟩
  apply mem_range.mpr
  refine ⟨z, ?_⟩
  apply e.injective
  erw [subSmul_apply]
  rw [map_sub, map_smul]
  simp only [pullPMap_apply, e.apply_symm_apply]
  dsimp only [z]
  simp only [e.apply_symm_apply]
  erw [subSmul_apply] at hy
  exact hy

/-- Essential self-adjointness includes the actual transported finite-domain operator. -/
theorem pullPMap_essentiallySelfAdjoint (e : E ≃ₗᵢ[ℂ] F) (A : F →ₗ.[ℂ] F)
    (hdA : HasDenseDomain A) (hA : IsEssentiallySelfAdjoint A) :
    IsEssentiallySelfAdjoint (pullPMap e A) := by
  have hdR : HasDenseDomain (pullPMap e A) := hdA.preimage e.toHomeomorph.isOpenMap
  apply (isEssentiallySelfAdjoint_iff_dense_range hdR (pullPMap_symmetric e A hA.isSymmetric)).mpr
  have hranges := (isEssentiallySelfAdjoint_iff_dense_range hdA hA.isSymmetric).mp hA
  exact ⟨dense_range_pullPMap e A Complex.I hranges.1,
    dense_range_pullPMap e A (-Complex.I) hranges.2⟩

end Pullback

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The concrete closed Hamiltonian on the completed unrestricted occupation space. -/
def occupationHamiltonian (G : SimpleGraph (Option V)) (J U : ℝ) :
    Hilbert V →ₗ.[ℂ] Hilbert V := pullPMap sectorRepr (sectorHamiltonian G J U)

theorem occupationHamiltonian_selfAdjoint (G : SimpleGraph (Option V)) (J U : ℝ) :
    IsSelfAdjoint (occupationHamiltonian G J U) :=
  pullPMap_selfAdjoint sectorRepr _ (sectorHamiltonian_selfAdjoint G J U)

/-- The exact maximal domain is stated using the actual occupation-to-sector coordinates. -/
theorem occupationHamiltonian_domain (G : SimpleGraph (Option V)) (J U : ℝ) (ψ : Hilbert V) :
    ψ ∈ (occupationHamiltonian G J U).domain ↔
      Summable (fun m => ‖sectorRepr ψ m‖^2 +
        ‖blockOperator m G J U (sectorRepr ψ m)‖^2) := by
  change sectorRepr ψ ∈ (sectorHamiltonian G J U).domain ↔ _
  rw [← SetLike.mem_coe, sectorHamiltonian_domain]
  rfl

/-- The self-adjoint occupation Hamiltonian has exactly the proved block action. -/
theorem occupationHamiltonian_sector_action (G : SimpleGraph (Option V)) (J U : ℝ)
    (ψ : (occupationHamiltonian G J U).domain) (m : ℕ) :
    sectorRepr (occupationHamiltonian G J U ψ) m =
      blockOperator m G J U (sectorRepr ψ.val m) := by
  change sectorRepr (sectorRepr.symm (sectorHamiltonian G J U
    ⟨sectorRepr ψ.val, ψ.property⟩)) m = _
  rw [LinearIsometryEquiv.apply_symm_apply, sectorHamiltonian_apply]

/-- The finite-sector Hamiltonian carried to the actual occupation space. -/
def finiteOccupationHamiltonian (G : SimpleGraph (Option V)) (J U : ℝ) :
    Hilbert V →ₗ.[ℂ] Hilbert V := pullPMap sectorRepr (finiteHamiltonian G J U)

theorem finiteOccupationHamiltonian_essentiallySelfAdjoint
    (G : SimpleGraph (Option V)) (J U : ℝ) :
    IsEssentiallySelfAdjoint (finiteOccupationHamiltonian G J U) :=
  pullPMap_essentiallySelfAdjoint sectorRepr _ dense_setOf_finite_support
    (finiteHamiltonian_essentiallySelfAdjoint G J U)

/-- The constructed occupation realization is the closure of the actual finite-sector operator. -/
theorem occupationHamiltonian_eq_closure (G : SimpleGraph (Option V)) (J U : ℝ) :
    occupationHamiltonian G J U = (finiteOccupationHamiltonian G J U).closure :=
  eq_closure_of_isSelfAdjoint_of_le
    (finiteOccupationHamiltonian_essentiallySelfAdjoint G J U)
    (occupationHamiltonian_selfAdjoint G J U)
    (pullPMap_mono sectorRepr (finiteHamiltonian G J U).le_closure)

end AbPhLean.C143OccupationHamiltonian
