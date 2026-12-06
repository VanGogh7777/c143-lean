/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C143DrivenDomainBounds
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! The common-domain driven Bose–Hubbard Hamiltonian of Appendix B.1. -/
noncomputable section
open scoped ENNReal InnerProductSpace LinearPMap ComplexConjugate
namespace AbPhLean.C143DrivenDomain
open C143UncappedLadderCore C143OccupationHilbert C143OccupationSectorSum
  C143OccupationHamiltonian C143HamiltonianQuadraticDomain C143SectorHamiltonianClosure
  Physicslib4.Spectral.Unbounded
universe u
variable {V : Type u} [Fintype V]

theorem inner_driveOnHalf (β : ℂ) (x y : Hilbert V)
    (hx : HalfNumberDomain x) (hy : HalfNumberDomain y) :
    ⟪driveOnHalf β x hx, y⟫_ℂ = ⟪x, driveOnHalf β y hy⟫_ℂ := by
  have h := congrArg (starRingEnd ℂ) (inner_creationOnHalf none y x hy hx)
  rw [inner_conj_symm, inner_conj_symm] at h
  unfold driveOnHalf
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, starRingEnd_apply, starRingEnd_apply, star_star, inner_creationOnHalf, ← h, add_comm]

def driveMap (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U)
    (β : ℂ) : (occupationHamiltonian G J U).domain →ₗ[ℂ] Hilbert V := by
  let D := (occupationHamiltonian G J U).domain
  let hs (x : D) : HalfNumberDomain (x : Hilbert V) := halfNumberDomain_of_quadratic
    ((occupationHamiltonian_domain_iff_quadraticNumberDomain G J U hJ hU x).mp x.property)
  refine { toFun := fun x : D => driveOnHalf β x (hs x), map_add' := ?_, map_smul' := ?_ }
  · intro ψ φ
    unfold driveOnHalf creationOnHalf annihilationOnHalf
    have h : halfWeight ((ψ + φ : D) : Hilbert V) (hs (ψ + φ)) =
        halfWeight (ψ : Hilbert V) (hs ψ) + halfWeight (φ : Hilbert V) (hs φ) := by
      ext n
      change _ * (ψ.val n + φ.val n) = _ * ψ.val n + _ * φ.val n
      exact mul_add _ _ _
    simp only [h, map_add, smul_add]
    abel
  · intro a ψ
    simp only [RingHom.id_apply]
    unfold driveOnHalf creationOnHalf annihilationOnHalf
    have h : halfWeight ((a • ψ : D) : Hilbert V) (hs (a • ψ)) =
        a • halfWeight (ψ : Hilbert V) (hs ψ) := by
      ext n
      change (Real.sqrt (W n) : ℂ) * (a * ψ.val n) = a * ((Real.sqrt (W n) : ℂ) * ψ.val n)
      exact mul_left_comm _ _ _
    simp only [h, map_smul, smul_comm β a, smul_comm (star β) a, smul_add]

/-- The setting A(β), with its physical occupation drive and the actual drift domain. -/
def drivenHamiltonian (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) : Hilbert V →ₗ.[ℂ] Hilbert V where
  domain := (occupationHamiltonian G J U).domain
  toFun := (occupationHamiltonian G J U).toFun + driveMap G J U hJ hU β

theorem drivenHamiltonian_domain (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) (ψ : Hilbert V) :
    ψ ∈ (drivenHamiltonian G J U hJ hU β).domain ↔ QuadraticNumberDomain ψ :=
  occupationHamiltonian_domain_iff_quadraticNumberDomain G J U hJ hU ψ

private theorem perturbation_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →ₗ.[ℂ] E) (hH : IsSymmetric H) (D : H.domain →ₗ[ℂ] E)
    (hD : ∀ x y : H.domain, ⟪(x : E), D y⟫_ℂ = ⟪D x, (y : E)⟫_ℂ) :
    IsSymmetric (⟨H.domain, H.toFun + D⟩ : E →ₗ.[ℂ] E) := by
  intro x y
  change ⟪(x : E), H y + D y⟫_ℂ = ⟪H x + D x, (y : E)⟫_ℂ
  rw [inner_add_right, inner_add_left, hH x y, hD x y]

theorem drivenHamiltonian_symmetric (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) :
    IsSymmetric (drivenHamiltonian G J U hJ hU β) := by
  let H := occupationHamiltonian G J U
  let D := driveMap G J U hJ hU β
  have hH : IsSelfAdjoint H := occupationHamiltonian_selfAdjoint G J U
  have hle : H ≤ H† := (LinearPMap.isSelfAdjoint_def.mp hH).ge
  have hsym : IsSymmetric H :=
    (isSymmetric_iff_le_adjoint (T := H) hH.dense_domain).mpr hle
  change IsSymmetric (⟨H.domain, H.toFun + D⟩ : Hilbert V →ₗ.[ℂ] Hilbert V)
  apply perturbation_symmetric H hsym D
  intro x y
  let hx : HalfNumberDomain (x : Hilbert V) := halfNumberDomain_of_quadratic
    ((occupationHamiltonian_domain_iff_quadraticNumberDomain G J U hJ hU x).mp x.property)
  let hy : HalfNumberDomain (y : Hilbert V) := halfNumberDomain_of_quadratic
    ((occupationHamiltonian_domain_iff_quadraticNumberDomain G J U hJ hU y).mp y.property)
  exact (inner_driveOnHalf β (x : Hilbert V) (y : Hilbert V) hx hy).symm

section Perturbation
open LinearPMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A fixed relative bound with coefficient 1/4 gives surjectivity at sufficiently
large imaginary parameters. The factor of two uses only the resolvent triangle bound. -/
private theorem shifted_perturbation_onto (H : E →ₗ.[ℂ] E) (hH : IsSelfAdjoint H)
    (D : H.domain →ₗ[ℂ] E) (C : ℝ) (hC : 0 ≤ C)
    (hD : ∀ x : H.domain, ‖D x‖ ≤ (1 / 4 : ℝ) * ‖H x‖ + C * ‖(x : E)‖)
    (ρ : ℝ) (hρ : 4 * C < |ρ|) :
    let A : E →ₗ.[ℂ] E := ⟨H.domain, H.toFun + D⟩
    range (subSmul A ((ρ : ℂ) * Complex.I)) = ⊤ := by
  dsimp only
  let μ : ℂ := (ρ : ℂ) * Complex.I
  have hμim : μ.im = ρ := by simp [μ, Complex.mul_im]
  have hρpos : 0 < |ρ| := lt_of_le_of_lt (by positivity) hρ
  have hμ : μ.im ≠ 0 := by rw [hμim]; exact abs_pos.mp hρpos
  have hμnorm : ‖μ‖ = |ρ| := by
    rw [show μ = (ρ : ℂ) * Complex.I from rfl, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨R, hR⟩ := mem_pmapResolventSet_of_im_ne_zero hH hμ
  let r : E →ₗ[ℂ] H.domain := R.toLinearMap.codRestrict H.domain hR.mem_domain
  have hsym : IsSymmetric H :=
    (isSymmetric_iff_le_adjoint hH.dense_domain).mpr (LinearPMap.isSelfAdjoint_def.mp hH).ge
  have hr (y : E) : H (r y) - μ • R y = y := hR.rightInverse y
  have hbase (y : E) : |ρ| * ‖R y‖ ≤ ‖y‖ := by
    have h := abs_im_mul_norm_le_of_isSymmetric hsym μ (r y)
    change |μ.im| * ‖R y‖ ≤ ‖H (r y) - μ • R y‖ at h
    simpa only [hμim, hr y] using h
  have hHR (y : E) : ‖H (r y)‖ ≤ 2 * ‖y‖ := by
    have he : H (r y) = y + μ • R y := sub_eq_iff_eq_add.mp (hr y)
    rw [he]
    calc
      _ ≤ ‖y‖ + ‖μ • R y‖ := norm_add_le _ _
      _ ≤ ‖y‖ + ‖y‖ := by rw [norm_smul, hμnorm]; exact add_le_add_right (hbase y) _
      _ = _ := by ring
  have hDR (y : E) : ‖D (r y)‖ ≤ (3 / 4 : ℝ) * ‖y‖ := by
    have hratio : C * ‖R y‖ ≤ (1 / 4 : ℝ) * ‖y‖ := by
      have h := mul_le_mul_of_nonneg_right hρ.le (norm_nonneg (R y))
      linarith [hbase y]
    calc
      _ ≤ (1 / 4 : ℝ) * ‖H (r y)‖ + C * ‖R y‖ := hD (r y)
      _ ≤ (1 / 4 : ℝ) * (2 * ‖y‖) + (1 / 4 : ℝ) * ‖y‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hHR y) (by norm_num)) hratio
      _ = _ := by ring
  let L : E →L[ℂ] E := (D.comp r).mkContinuous (3 / 4) hDR
  have hsmall : ‖-L‖ < 1 := by
    rw [norm_neg]
    exact lt_of_le_of_lt (LinearMap.mkContinuous_norm_le _ (by norm_num) hDR) (by norm_num)
  have hunit : IsUnit (1 + L) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hsmall
  obtain ⟨unit, hunit⟩ := hunit
  apply Submodule.eq_top_iff'.mpr
  intro z
  let y : E := (↑unit⁻¹ : E →L[ℂ] E) z
  have hsolve : (1 + L) y = z := by
    rw [← hunit]
    change (↑unit * (↑unit⁻¹ : E →L[ℂ] E)) z = z
    simp
  refine mem_range.mpr ⟨r y, ?_⟩
  change (H (r y) + D (r y)) - μ • R y = z
  calc
    _ = (H (r y) - μ • R y) + D (r y) := by abel
    _ = y + D (r y) := by rw [hr y]
    _ = _ := hsolve

theorem commonDomain_selfAdjoint (H : E →ₗ.[ℂ] E) (hH : IsSelfAdjoint H)
    (D : H.domain →ₗ[ℂ] E) (C : ℝ) (hC : 0 ≤ C)
    (hD : ∀ x : H.domain, ‖D x‖ ≤ (1 / 4 : ℝ) * ‖H x‖ + C * ‖(x : E)‖)
    (hA : IsSymmetric (⟨H.domain, H.toFun + D⟩ : E →ₗ.[ℂ] E)) :
    IsSelfAdjoint (⟨H.domain, H.toFun + D⟩ : E →ₗ.[ℂ] E) := by
  let A : E →ₗ.[ℂ] E := ⟨H.domain, H.toFun + D⟩
  have hd : HasDenseDomain A := hH.dense_domain
  have hle : A ≤ A† := (isSymmetric_iff_le_adjoint hd).mp hA
  let ρ : ℝ := 4 * C + 1
  have hρpos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ : 4 * C < |ρ| := by rw [abs_of_pos hρpos]; dsimp [ρ]; linarith
  have hnρ : 4 * C < |-ρ| := by rw [abs_neg]; exact hρ
  have hp := shifted_perturbation_onto H hH D C hC hD ρ hρ
  have hn := shifted_perturbation_onto H hH D C hC hD (-ρ) hnρ
  dsimp only at hp hn
  have hconj : star ((ρ : ℂ) * Complex.I) = ((-ρ : ℝ) : ℂ) * Complex.I := by
    simp [mul_comm]
  have horth := orthogonal_range_subSmul hd ((ρ : ℂ) * Complex.I)
  change (range (subSmul A ((ρ : ℂ) * Complex.I)))ᗮ =
    Physicslib4.Spectral.Unbounded.ker (subSmul (A†) (star ((ρ : ℂ) * Complex.I))) at horth
  rw [hconj] at horth
  change range (subSmul A ((ρ : ℂ) * Complex.I)) = ⊤ at hp
  rw [hp] at horth
  have hk : Physicslib4.Spectral.Unbounded.ker (subSmul (A†) (((-ρ : ℝ) : ℂ) * Complex.I)) = ⊥ := by
    simpa using horth.symm
  exact LinearPMap.isSelfAdjoint_def.mpr (adjoint_eq_of_range_eq_top hle hn hk)

end Perturbation

/-- The driven operator is self-adjoint on the exact common quadratic-number domain. -/
theorem drivenHamiltonian_selfAdjoint (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) :
    IsSelfAdjoint (drivenHamiltonian G J U hJ hU β) := by
  obtain ⟨C, hC, hB9⟩ := drive_relative_bound G J U hJ hU β (1 / 4) (by norm_num)
  exact commonDomain_selfAdjoint (occupationHamiltonian G J U) (occupationHamiltonian_selfAdjoint G J U)
    (driveMap G J U hJ hU β) C hC hB9 (drivenHamiltonian_symmetric G J U hJ hU β)

end AbPhLean.C143DrivenDomain
