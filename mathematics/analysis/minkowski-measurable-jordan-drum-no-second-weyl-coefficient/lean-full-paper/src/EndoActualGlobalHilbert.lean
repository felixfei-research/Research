import EndoGlobalUpperCount
open Set Filter MeasureTheory EndoJordan
open scoped Topology InnerProductSpace BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

abbrev EndoGlobalAmbient := WithLp 2 GradGraph

def endoGlobalHilbertGraph (B : Submodule ℝ GradGraph) : Submodule ℝ EndoGlobalAmbient :=
  B.comap (WithLp.prodContinuousLinearEquiv 2 ℝ PlaneMass PlaneGrad).toLinearMap

theorem endo_global_hilbert_closed {B : Submodule ℝ GradGraph} (hB : IsClosed (B:Set GradGraph)) :
    IsClosed (endoGlobalHilbertGraph B : Set EndoGlobalAmbient) :=
  hB.preimage (WithLp.prodContinuousLinearEquiv 2 ℝ PlaneMass PlaneGrad).continuous

def endoGlobalMass (B : Submodule ℝ GradGraph) : endoGlobalHilbertGraph B→L[ℝ] PlaneMass :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
    (endoGlobalHilbertGraph B).subtypeL)

def endoGlobalGradient (B : Submodule ℝ GradGraph) : endoGlobalHilbertGraph B→L[ℝ] PlaneGrad :=
  (ContinuousLinearMap.snd ℝ _ _).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
    (endoGlobalHilbertGraph B).subtypeL)

theorem endo_global_hilbert_norm (B : Submodule ℝ GradGraph) (u : endoGlobalHilbertGraph B) :
    ‖u‖^2=‖endoGlobalMass B u‖^2+‖endoGlobalGradient B u‖^2 := by
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq (endoGlobalMass B u),
    ←real_inner_self_eq_norm_sq (endoGlobalGradient B u)]
  rfl

theorem endo_global_mixed_mass_zero (D : ℝ) (q : ℕ) (A : ℕ→Bool) (u : GradGraph)
    (hu : u∈endoMixedGlobalForm D q A) (h0 : u.1=0) : u=0 := by
  have H (k : TileId q) : (endoTilePullback D q A k u).snd=0 := by
    have hU : endoTilePullback D q A k u∈endoPhysicalWindowForm (endoTileWidth A k) 1 (endoTileWindow D q A k) :=
      (Submodule.mem_iInf _).mp hu.2 k
    let v : endoPhysicalWindowForm (endoTileWidth A k) 1 (endoTileWindow D q A k) :=
      ⟨endoTilePullback D q A k u,hU⟩
    have hMass : endoWindowMass _ _ _ v=0 := by
      change endoAffinePullback (endo_tile_scale_pos D q k) _ _ _ _ u.1=0
      rw [h0,map_zero]
    have hz := (endo_window_form_mass_injective (endo_tile_width_pos A k) (by norm_num) _)
      (hMass.trans (map_zero _).symm)
    exact congrArg (fun v : endoPhysicalWindowForm (endoTileWidth A k) 1 (endoTileWindow D q A k)=>v.val.snd) hz
  have hg := endo_tile_grad_sq_sum D q A u hu.1
  simp_rw [H,norm_zero,zero_pow (by decide : (2:ℕ)≠0),tsum_zero] at hg
  exact Prod.ext h0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hg))

theorem endo_global_mass_injective (D : ℝ) (q : ℕ) (A : ℕ→Bool) {B : Submodule ℝ GradGraph}
    (hB : B≤endoMixedGlobalForm D q A) : Function.Injective (endoGlobalMass B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  let v : GradGraph := (WithLp.prodContinuousLinearEquiv 2 ℝ PlaneMass PlaneGrad) u.val
  have hV : v∈endoMixedGlobalForm D q A := hB u.property
  have H : v=0 := endo_global_mixed_mass_zero D q A v hV hu
  apply Subtype.ext
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ PlaneMass PlaneGrad).injective (H.trans (map_zero _).symm)

#print axioms endo_global_hilbert_closed
#print axioms endo_global_mixed_mass_zero
#print axioms endo_global_mass_injective
end EndoConnected
