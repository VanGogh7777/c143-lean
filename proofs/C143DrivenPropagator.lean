/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C143DrivenRealization
public import Physicslib4.Spectral.Stone.Exponential

@[expose] public section

/-! Exact constant-setting Schrödinger propagators for the completed C143 occupation space. -/
noncomputable section
open scoped LinearPMap
namespace AbPhLean.C143DrivenDomain
open C143OccupationHilbert Physicslib4.Spectral.Stone
universe u
variable {V : Type u} [Fintype V]

/-- Schrödinger evolution e^(-it A(β)) with the manuscript's sign. -/
def settingPropagator (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U)
    (β : ℂ) (t : ℝ) : Hilbert V ≃ₗᵢ[ℂ] Hilbert V :=
  expUnitary (drivenHamiltonian_selfAdjoint G J U hJ hU β) (-t)

/-- Literal group law and strong continuity of the physical setting propagator. -/
theorem settingPropagator_group (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) :
    IsOneParameterUnitaryGroup (settingPropagator G J U hJ hU β) ∧
      IsStronglyContinuous (settingPropagator G J U hJ hU β) := by
  let hA := drivenHamiltonian_selfAdjoint G J U hJ hU β
  have hg := isOneParameterUnitaryGroup_expUnitary hA
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro ψ
    simpa only [settingPropagator, neg_zero] using hg.map_zero ψ
  · intro s t ψ
    simpa only [settingPropagator, neg_add] using hg.map_add (-s) (-t) ψ
  · intro ψ
    exact (isStronglyContinuous_expUnitary hA ψ).comp continuous_neg

/-- The physical unitary group has exactly the given infinitesimal Hamiltonian and domain.
Physicslib4's generator convention uses e^(itA), so the input time is reversed. -/
theorem settingPropagator_generator (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) :
    generator (fun t => settingPropagator G J U hJ hU β (-t)) =
      drivenHamiltonian G J U hJ hU β := by
  simpa only [settingPropagator, neg_neg] using
    (generator_expUnitary (drivenHamiltonian_selfAdjoint G J U hJ hU β)).2.2

end AbPhLean.C143DrivenDomain
