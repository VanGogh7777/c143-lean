/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C143ResolventLimit
public import C143DrivenCap
public import C143DrivenFiniteCore

@[expose] public section

/-! # Strong resolvent limit of the literal occupation cap -/

noncomputable section

open Filter Topology
open scoped LinearPMap
open Physicslib4.Spectral.Unbounded

namespace AbPhLean.C143DrivenDomain
open C143UncappedLadderCore C143OccupationHilbert C143OccupationHamiltonian
  C143FiniteCoreHamiltonianFidelity C143.ResolventLimit

variable {V : Type*} [Fintype V]

/-- The bounded inverse of the actual shifted self-adjoint Hamiltonian at (i). -/
def resolventI {A : Hilbert V →ₗ.[ℂ] Hilbert V} (hA : IsSelfAdjoint A) :
    Hilbert V →L[ℂ] Hilbert V :=
  Classical.choose (mem_pmapResolventSet_of_im_ne_zero hA (lam := Complex.I) (by simp))

omit [Fintype V] in
theorem isResolvent_resolventI {A : Hilbert V →ₗ.[ℂ] Hilbert V} (hA : IsSelfAdjoint A) :
    IsResolvent A Complex.I (resolventI hA) :=
  Classical.choose_spec (mem_pmapResolventSet_of_im_ne_zero hA (lam := Complex.I) (by simp))

private theorem driven_graph_core_approximation (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ)
    (x : (drivenHamiltonian G J U hJ hU β).domain) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : Core V, dist (x : Hilbert V) (embedCore c) +
      dist (drivenHamiltonian G J U hJ hU β x)
        (drivenHamiltonian G J U hJ hU β
          ⟨embedCore c, embedCore_mem_occupationHamiltonian G J U c⟩) < ε := by
  let A := drivenHamiltonian G J U hJ hU β
  let S := finiteDrivenHamiltonian G J U hJ hU β
  have hclosed := (drivenHamiltonian_selfAdjoint G J U hJ hU β).isClosed
  have hclosure : A = S.closure := drivenHamiltonian_eq_closure G J U hJ hU β
  have hle : S ≤ A := S.le_closure.trans hclosure.ge
  have hsc := (LinearPMap.IsClosed.isClosable hclosed).leIsClosable hle
  have hx : ((x : Hilbert V), A x) ∈ closure (S.graph : Set (Hilbert V × Hilbert V)) := by
    rw [← Submodule.topologicalClosure_coe, hsc.graph_closure_eq_closure_graph, ← hclosure]
    exact A.mem_graph x
  obtain ⟨z, hz, hclose⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (by positivity)
  obtain ⟨y, rfl⟩ := S.mem_graph_iff'.mp hz
  have hy : (y : Hilbert V) ∈ Set.range (embedCore (V := V)) := by
    rw [← finiteDrivenHamiltonian_domain G J U hJ hU β]
    exact y.property
  obtain ⟨c, hc⟩ := hy
  let cA : A.domain := ⟨embedCore c, embedCore_mem_occupationHamiltonian G J U c⟩
  have heq : S y = A cA := hle.2 (x := y) (y := cA) hc.symm
  rw [Prod.dist_eq, max_lt_iff, ← hc, heq] at hclose
  refine ⟨c, ?_⟩
  change dist (x : Hilbert V) (embedCore c) + dist (A x) (A cA) < ε
  linarith [hclose.1, hclose.2]

/-- The manuscript's cutoff resolvents converge strongly on the common occupation space. -/
theorem cappedHamiltonian_strong_resolvent (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) (y : Hilbert V) :
    Tendsto (fun q => resolventI (cappedHamiltonian_selfAdjoint G J U q β) y) atTop
      (𝓝 (resolventI (drivenHamiltonian_selfAdjoint G J U hJ hU β) y)) := by
  let core : Core V → (drivenHamiltonian G J U hJ hU β).domain :=
    fun c => ⟨embedCore c, embedCore_mem_occupationHamiltonian G J U c⟩
  let capCore (q : ℕ) : Core V → (cappedHamiltonian G J U q β).domain :=
    fun c => ⟨embedCore c, (cappedHamiltonian_domain G J U q β).symm ▸
      embedCore_mem_occupationHamiltonian G J U c⟩
  exact tendsto_resolvent_of_core (drivenHamiltonian_selfAdjoint G J U hJ hU β)
    (fun q => cappedHamiltonian_selfAdjoint G J U q β) core capCore
    (driven_graph_core_approximation G J U hJ hU β) (fun _ _ => rfl)
    (fun c => eventually_atTop.2 (cappedHamiltonian_eventual_embedCore G J U hJ hU β c))
    (isResolvent_resolventI _) (fun _ => isResolvent_resolventI _) y

end AbPhLean.C143DrivenDomain

