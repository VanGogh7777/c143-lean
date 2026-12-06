/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import Physicslib4.Spectral.Unbounded.Spectrum
public import Mathlib.Tactic

@[expose] public section

/-! # Strong resolvent convergence from agreement on a common core

The density argument in C143 v0.3, Appendix B.1, equations (B10)–(B11).
-/

noncomputable section

open Filter Topology
open scoped LinearPMap

namespace C143
namespace ResolventLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Physicslib4.Spectral.Unbounded

omit [CompleteSpace H] in
/-- Contractions agreeing eventually with the limiting contraction on a dense set
converge strongly on the whole space. -/
theorem tendsto_of_eventually_eq_on_dense {s : Set H} (hs : Dense s)
    (R : H →L[ℂ] H) (Rq : ℕ → H →L[ℂ] H) (hR : ‖R‖ ≤ 1)
    (hRq : ∀ q, ‖Rq q‖ ≤ 1) (heq : ∀ y ∈ s, ∀ᶠ q in atTop, Rq q y = R y) (x : H) :
    Tendsto (fun q => Rq q x) atTop (𝓝 (R x)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨y, hys, hxy⟩ := Metric.mem_closure_iff.mp (hs x) (ε / 2) (by positivity)
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 (heq y hys)
  refine ⟨Q, fun q hq => ?_⟩
  have dist_contract (B : H →L[ℂ] H) (hB : ‖B‖ ≤ 1) (a b : H) :
      dist (B a) (B b) ≤ dist a b := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    calc
      ‖B (a - b)‖ ≤ ‖B‖ * ‖a - b‖ := B.le_opNorm _
      _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
      _ = ‖a - b‖ := one_mul _
  calc
    dist (Rq q x) (R x) ≤ dist (Rq q x) (Rq q y) + dist (Rq q y) (R x) :=
      dist_triangle _ _ _
    _ = dist (Rq q x) (Rq q y) + dist (R y) (R x) := by rw [hQ q hq]
    _ ≤ dist x y + dist y x :=
      add_le_add (dist_contract (Rq q) (hRq q) x y) (dist_contract R hR y x)
    _ < ε := by rw [dist_comm y x]; linarith

/-- The non-real resolvent of a self-adjoint partial map is a contraction at (i). -/
theorem resolvent_norm_le_one {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {R : H →L[ℂ] H} (hR : IsResolvent A Complex.I R) : ‖R‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  have hsym : IsSymmetric A :=
    (isSymmetric_iff_le_adjoint hA.dense_domain).2 (LinearPMap.isSelfAdjoint_def.mp hA).ge
  have h := abs_im_mul_norm_le_of_isSymmetric hsym Complex.I ⟨R y, hR.mem_domain y⟩
  rw [hR.rightInverse y] at h
  simpa using h

/-- Onto-ness of (A-i) and graph density of the core give density of its shifted image. -/
theorem dense_shifted_core {C : Type*} {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (core : C → A.domain)
    (hcore : ∀ ψ : A.domain, ∀ ε > 0, ∃ c,
      dist (ψ : H) (core c : H) + dist (A ψ) (A (core c)) < ε) :
    Dense (Set.range (fun c => A (core c) - Complex.I • (core c : H))) := by
  intro y
  obtain ⟨R, hR⟩ := mem_pmapResolventSet_of_im_ne_zero hA (lam := Complex.I) (by simp)
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨c, hc⟩ := hcore ⟨R y, hR.mem_domain y⟩ ε hε
  refine ⟨_, ⟨c, rfl⟩, ?_⟩
  rw [← hR.rightInverse y, dist_eq_norm]
  have heq :
      (A ⟨R y, hR.mem_domain y⟩ - Complex.I • R y) -
          (A (core c) - Complex.I • (core c : H)) =
        (A ⟨R y, hR.mem_domain y⟩ - A (core c)) -
          Complex.I • (R y - (core c : H)) := by rw [smul_sub]; abel
  rw [heq]
  refine (norm_sub_le _ _).trans_lt ?_
  simpa [norm_smul, dist_eq_norm, add_comm] using hc

/-- The exact eventual resolvent identity on the shifted common core, followed by the
density argument. The cap maps act in the same Hilbert space as the limiting map. -/
theorem tendsto_resolvent_of_core {C : Type*}
    {A : H →ₗ.[ℂ] H} {Aq : ℕ → H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hAq : ∀ q, IsSelfAdjoint (Aq q))
    (core : C → A.domain) (capCore : ∀ q, C → (Aq q).domain)
    (hcore : ∀ ψ : A.domain, ∀ ε > 0, ∃ c,
      dist (ψ : H) (core c : H) + dist (A ψ) (A (core c)) < ε)
    (hvec : ∀ q c, (capCore q c : H) = core c)
    (hstage : ∀ c, ∀ᶠ q in atTop, Aq q (capCore q c) = A (core c))
    {R : H →L[ℂ] H} {Rq : ℕ → H →L[ℂ] H}
    (hR : IsResolvent A Complex.I R) (hRq : ∀ q, IsResolvent (Aq q) Complex.I (Rq q))
    (x : H) : Tendsto (fun q => Rq q x) atTop (𝓝 (R x)) := by
  refine tendsto_of_eventually_eq_on_dense (dense_shifted_core hA core hcore) R Rq
    (resolvent_norm_le_one hA hR) (fun q => resolvent_norm_le_one (hAq q) (hRq q)) ?_ x
  rintro _ ⟨c, rfl⟩
  filter_upwards [hstage c] with q hq
  rw [hR.leftInverse, ← hq, ← hvec q c, (hRq q).leftInverse, hvec q c]

end ResolventLimit
end C143

