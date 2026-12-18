import TFIMWeakResolvent
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

namespace SignedTFIM
open scoped InnerProductSpace

variable {V H K : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

noncomputable def wittenBilin (U : V →L[ℝ] H) (D : V →L[ℝ] K)
    (A : H →L[ℝ] H) (mass : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp D D +
  (innerSL ℝ).bilinearComp (A.comp U) U +
  mass • (innerSL ℝ).bilinearComp U U

omit [CompleteSpace V] in
theorem wittenBilin_apply (U : V →L[ℝ] H) (D : V →L[ℝ] K)
    (A : H →L[ℝ] H) (mass : ℝ) (v w : V) :
    wittenBilin U D A mass v w = ⟪D v,D w⟫_ℝ + ⟪A (U v),U w⟫_ℝ + mass * ⟪U v,U w⟫_ℝ := by
  simp [wittenBilin, ContinuousLinearMap.bilinearComp_apply, innerSL_apply]

omit [CompleteSpace V] in
theorem wittenBilin_coercive (U : V →L[ℝ] H) (D : V →L[ℝ] K)
    (normGraph : ∀ v, ‖v‖^2 = ‖U v‖^2 + ‖D v‖^2)
    (A : H →L[ℝ] H) (c mass : ℝ) (hc : 0 < c) (hmass : 0 ≤ mass)
    (hA : ∀ u, c*‖u‖^2 ≤ ⟪A u,u⟫_ℝ) :
    IsCoercive (wittenBilin U D A mass) := by
  refine ⟨min c 1, lt_min hc zero_lt_one, fun v => ?_⟩
  rw [mul_assoc, ← pow_two, normGraph, mul_add, wittenBilin_apply,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h1 := mul_le_mul_of_nonneg_right (min_le_left c (1:ℝ)) (sq_nonneg ‖U v‖)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right c (1:ℝ)) (sq_nonneg ‖D v‖)
  nlinarith [hA (U v), mul_nonneg hmass (sq_nonneg ‖U v‖)]

theorem wittenBilin_solve (U : V →L[ℝ] H) (D : V →L[ℝ] K)
    (normGraph : ∀ v, ‖v‖^2 = ‖U v‖^2 + ‖D v‖^2)
    (A : H →L[ℝ] H) (c mass : ℝ) (hc : 0 < c) (hmass : 0 ≤ mass)
    (hA : ∀ u, c*‖u‖^2 ≤ ⟪A u,u⟫_ℝ) (f : H) :
    (∃! v : V, ∀ w : V, wittenBilin U D A mass v w = ⟪f,U w⟫_ℝ) ∧
    ∀ v : V, (∀ w : V, wittenBilin U D A mass v w = ⟪f,U w⟫_ℝ) →
      c * ‖U v‖ ≤ ‖f‖ := by
  let B := wittenBilin U D A mass
  let hB := wittenBilin_coercive U D normGraph A c mass hc hmass hA
  let ℓ : V →L[ℝ] ℝ := (innerSL ℝ f).comp U
  let F : V := (InnerProductSpace.toDual ℝ V).symm ℓ
  let v := hB.continuousLinearEquivOfBilin.symm F
  have hF (w : V) : ⟪F,w⟫_ℝ = ⟪f,U w⟫_ℝ := by
    rw [InnerProductSpace.toDual_symm_apply]
    simp [ℓ]
  constructor
  · refine ⟨v, ?_, ?_⟩
    · intro w
      change B v w = _
      rw [← hB.continuousLinearEquivOfBilin_apply]
      simp only [v, ContinuousLinearEquiv.apply_symm_apply, hF]
    · intro w hw
      apply hB.continuousLinearEquivOfBilin.injective
      have he := hB.unique_continuousLinearEquivOfBilin (v := w) (f := F)
        (fun z => (hF z).trans (hw z).symm)
      simpa [v] using he.symm
  · intro v hv
    by_cases hz : 0 < ‖U v‖
    · apply (mul_le_mul_iff_right₀ hz).mp
      have hForm := hv v
      rw [wittenBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hForm
      have hF' := real_inner_le_norm f (U v)
      nlinarith [hA (U v), sq_nonneg ‖D v‖, mul_nonneg hmass (sq_nonneg ‖U v‖)]
    · have hz' : ‖U v‖=0 := le_antisymm (le_of_not_gt hz) (norm_nonneg _)
      simp [hz',norm_nonneg]

noncomputable def energyGraphFst (G : Submodule ℝ (WithLp 2 (H × K))) : G →L[ℝ] H :=
  (ContinuousLinearMap.fst ℝ H K).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ H K).toContinuousLinearMap.comp G.subtypeL)

noncomputable def energyGraphSnd (G : Submodule ℝ (WithLp 2 (H × K))) : G →L[ℝ] K :=
  (ContinuousLinearMap.snd ℝ H K).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ H K).toContinuousLinearMap.comp G.subtypeL)

/-- Vector elliptic weak solve on an actual closed energy graph, with a non-self-adjoint
bounded multiplication term allowed as long as its pointwise tilt is coercive. -/
theorem closedEnergyGraph_wittenSolve [CompleteSpace H] [CompleteSpace K]
    (G : Submodule ℝ (WithLp 2 (H × K))) (hg : IsClosed (G : Set (WithLp 2 (H × K))))
    (A : H →L[ℝ] H) (c mass : ℝ) (hc : 0 < c) (hMass : 0 ≤ mass)
    (hA : ∀ u, c*‖u‖^2 ≤ ⟪A u,u⟫_ℝ) (f : H) :
    (∃! v : G, ∀ w : G,
      ⟪v.val.snd,w.val.snd⟫_ℝ + ⟪A (v.val.fst),w.val.fst⟫_ℝ +
        mass * ⟪v.val.fst,w.val.fst⟫_ℝ = ⟪f,w.val.fst⟫_ℝ) ∧
    ∀ v : G, (∀ w : G,
      ⟪v.val.snd,w.val.snd⟫_ℝ + ⟪A (v.val.fst),w.val.fst⟫_ℝ +
        mass * ⟪v.val.fst,w.val.fst⟫_ℝ = ⟪f,w.val.fst⟫_ℝ) → c * ‖v.val.fst‖ ≤ ‖f‖ := by
  letI : CompleteSpace G := hg.completeSpace_coe
  have h := wittenBilin_solve (energyGraphFst G) (energyGraphSnd G)
    (fun v => WithLp.prod_norm_sq_eq_of_L2 v.val) A c mass hc hMass hA f
  exact (show _ from (by simpa only [wittenBilin_apply] using h))

#print axioms closedEnergyGraph_wittenSolve
#print axioms wittenBilin_solve
end SignedTFIM
