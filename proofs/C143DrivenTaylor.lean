/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C143DrivenFiniteCore
public import C143DrivenPropagator
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/-! # Finite-order Taylor jets of the actual driven setting propagator

The physical generator acts on a finite occupation core, on which every finite
iterate is defined. Its Stone evolution therefore has the corresponding
finite-order Taylor expansions at the origin.
-/

noncomputable section

open scoped LinearPMap Topology Nat
open Physicslib4.Spectral.Stone

namespace AbPhLean.C143DrivenDomain

open C143UncappedLadderCore C143OccupationHilbert
  C143FiniteCoreHamiltonianFidelity

variable {V : Type*} [Fintype V]

/-- The physical Hamiltonian on the literal finite occupation core. -/
def drivenCoreHamiltonian (G : SimpleGraph (Option V)) (J U : ℝ) (β : ℂ) :
    Module.End ℂ (Core V) :=
  coreHamiltonian G J U + (β • creationLinear none + (star β) • annihilationLinear none)

/-- The time derivative on the finite core uses the Schrödinger sign `-i`. -/
def schrodingerCoreGenerator (G : SimpleGraph (Option V)) (J U : ℝ) (β : ℂ) :
    Module.End ℂ (Core V) :=
  (-Complex.I) • drivenCoreHamiltonian G J U β

/-- The exact Stone orbit is strongly differentiable on every finite input. -/
theorem hasDerivAt_settingPropagator_embedCore
    (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ)
    (ψ : Core V) (t : ℝ) :
    HasDerivAt (fun s => settingPropagator G J U hJ hU β s (embedCore ψ))
      (settingPropagator G J U hJ hU β t
        (embedCore (schrodingerCoreGenerator G J U β ψ))) t := by
  let A := drivenHamiltonian G J U hJ hU β
  let W := expUnitary (drivenHamiltonian_selfAdjoint G J U hJ hU β)
  let x : A.domain := ⟨embedCore ψ, embedCore_mem_occupationHamiltonian G J U ψ⟩
  obtain ⟨hgroup, -, hgen⟩ := generator_expUnitary
    (drivenHamiltonian_selfAdjoint G J U hJ hU β)
  have hgen' : generator W = A := hgen
  let y : (generator W).domain := ⟨embedCore ψ, by rw [hgen']; exact x.property⟩
  have hy : generator W y = A x := hgen'.le.2 (x := y) (y := x) rfl
  have hAx : A x = embedCore (drivenCoreHamiltonian G J U β ψ) :=
    drivenHamiltonian_embedCore G J U hJ hU β ψ
  have hgroup' : IsOneParameterUnitaryGroup W := hgroup
  have hplus := hgroup'.hasDerivAt_orbit y (0 - t)
  rw [hy, hAx] at hplus
  change HasDerivAt (fun s => W (-s) (embedCore ψ))
    (W (-t) (embedCore ((-Complex.I) • drivenCoreHamiltonian G J U β ψ))) t
  rw [map_smul, map_smul, neg_smul]
  simpa only [zero_sub, y] using hplus.comp_const_sub 0 t

/-- Every finite iterated derivative of the physical Stone orbit is given by the
same number of applications of the literal core generator. -/
theorem iteratedDeriv_settingPropagator_embedCore
    (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ)
    (ψ : Core V) (n : ℕ) :
    iteratedDeriv n (fun t => settingPropagator G J U hJ hU β t (embedCore ψ)) =
      fun t => settingPropagator G J U hJ hU β t
        (embedCore ((schrodingerCoreGenerator G J U β ^ n) ψ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [pow_succ', Module.End.mul_apply]
    exact (hasDerivAt_settingPropagator_embedCore G J U hJ hU β _ t).deriv

/-- Every finite order of smoothness is available on the finite occupation core. -/
theorem contDiff_settingPropagator_embedCore
    (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ)
    (ψ : Core V) (n : ℕ) :
    ContDiff ℝ n (fun t => settingPropagator G J U hJ hU β t (embedCore ψ)) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  constructor
  · intro m _
    rw [iteratedDeriv_settingPropagator_embedCore]
    exact (settingPropagator_group G J U hJ hU β).2 _
  · intro m _
    rw [iteratedDeriv_settingPropagator_embedCore]
    exact fun t => (hasDerivAt_settingPropagator_embedCore G J U hJ hU β _ t).differentiableAt

/-- The coefficient of `t^k / k!` is the embedded `k`th power of the physical
finite-core Schrödinger generator. The remainder is little-o of `t^n`. -/
theorem settingPropagator_taylor_jet
    (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ)
    (ψ : Core V) (n : ℕ) :
    (fun t : ℝ => settingPropagator G J U hJ hU β t (embedCore ψ) -
      ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * t ^ k) •
        embedCore ((schrodingerCoreGenerator G J U β ^ k) ψ)) =o[𝓝 0] (fun t : ℝ => t ^ n) := by
  have h := taylor_isLittleO_univ (x₀ := (0 : ℝ))
    (contDiff_settingPropagator_embedCore G J U hJ hU β ψ n)
  simpa only [taylor_within_apply, iteratedDerivWithin_univ,
    iteratedDeriv_settingPropagator_embedCore, sub_zero,
    (settingPropagator_group G J U hJ hU β).1.map_zero] using h

end AbPhLean.C143DrivenDomain

