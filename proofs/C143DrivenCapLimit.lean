/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C143UnitaryLimit
public import C143DrivenCapResolvent
public import C143DrivenPropagator

@[expose] public section

/-! # Propagator limits of the literal occupation cap -/

noncomputable section

open Filter Topology
open Physicslib4.Spectral.Stone

namespace AbPhLean.C143DrivenDomain
open C143OccupationHilbert C143.ResolventLimit

variable {V : Type*} [Fintype V]

/-- Schrödinger evolution for the lifted cap (B10) on the common Hilbert space. -/
def cappedSettingPropagator (G : SimpleGraph (Option V)) (J U : ℝ) (Q : ℕ) (β : ℂ) (t : ℝ) :
    Hilbert V ≃ₗᵢ[ℂ] Hilbert V :=
  expUnitary (cappedHamiltonian_selfAdjoint G J U Q β) (-t)

/-- The lifted cap dynamics converge strongly to the actual Schrödinger dynamics,
uniformly in every bounded time interval. -/
theorem cappedSettingPropagator_tendsto (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) (y : Hilbert V) {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun q t => cappedSettingPropagator G J U q β t y)
      (fun t => settingPropagator G J U hJ hU β t y) atTop (Set.Icc (-T) T) := by
  have h := expUnitary_tendsto_uniformly (drivenHamiltonian_selfAdjoint G J U hJ hU β)
    (fun q => cappedHamiltonian_selfAdjoint G J U q β)
    (isResolvent_resolventI _) (fun _ => isResolvent_resolventI _)
    (cappedHamiltonian_strong_resolvent G J U hJ hU β) y hT
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with q hq t ht
  exact hq (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

end AbPhLean.C143DrivenDomain

