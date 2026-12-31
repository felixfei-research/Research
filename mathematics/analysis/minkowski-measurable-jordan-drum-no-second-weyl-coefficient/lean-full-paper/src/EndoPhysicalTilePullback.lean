import EndoAffinePullback
import EndoDirichletGraph
open Set Filter MeasureTheory EndoJordan
open scoped Topology InnerProductSpace BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

def endoGradComponent (i : Fin 2) : PlaneGrad →L[ℝ] PlaneMass :=
  (EuclideanSpace.proj (𝕜:=ℝ) i).compLpL 2 volume

def endoAffineGradPullback {r : ℝ} (hr : 0<r) (x y a b : ℝ) :
    PlaneGrad →L[ℝ] EndoRectGrad a b :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((r • (endoAffinePullback hr x y a b).comp (endoGradComponent 0)).prod
     (r • (endoAffinePullback hr x y a b).comp (endoGradComponent 1)))

def endoAffineGraphPullback {r : ℝ} (hr : 0<r) (x y a b : ℝ) :
    GradGraph →L[ℝ] EndoRectPhysical a b :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (((endoAffinePullback hr x y a b).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((endoAffineGradPullback hr x y a b).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem endo_affine_contDiff (x y r : ℝ) : ContDiff ℝ 1 (endoAffinePlacement x y r) := by
  have H : endoAffinePlacement x y r = fun z : Plane => (x,y)+r • z := by ext <;> rfl
  rw [H]
  fun_prop

theorem endo_affine_fderiv (x y r : ℝ) (z v : Plane) :
    fderiv ℝ (endoAffinePlacement x y r) z v=r • v := by
  have H : endoAffinePlacement x y r = fun z : Plane => (x,y)+r • z := by ext <;> rfl
  rw [H,fderiv_const_add]
  change fderiv ℝ (r • (id : Plane→Plane)) z v=_
  rw [fderiv_const_smul differentiableAt_id,fderiv_id]
  rfl

theorem endo_affine_smooth_chain (x y r : ℝ) (f : Plane→ℝ) (hf : ContDiff ℝ 1 f) (z v : Plane) :
    fderiv ℝ (f ∘ endoAffinePlacement x y r) z v=r*fderiv ℝ f (endoAffinePlacement x y r z) v := by
  rw [fderiv_comp z (hf.differentiable (by norm_num)).differentiableAt
      ((endo_affine_contDiff x y r).differentiable (by norm_num)).differentiableAt,
    ContinuousLinearMap.comp_apply,endo_affine_fderiv,map_smul,smul_eq_mul]

theorem endo_affine_graph_pullback_core {r : ℝ} (hr : 0<r) (x y a b : ℝ)
    (u : GradGraph) (f : Plane→ℝ) (hf : ContDiff ℝ 1 f)
    (h0 : (u.1 : Plane→ℝ) =ᵐ[(volume : Measure Plane)] f)
    (h1 : (u.2 : Plane→EuclideanSpace ℝ (Fin 2)) =ᵐ[(volume : Measure Plane)] actualGradient f) :
    endoAffineGraphPullback hr x y a b u =
    endoRectPhysicalMap a b (endoSmoothRectJet a b (f ∘ endoAffinePlacement x y r)
      (hf.comp (endo_affine_contDiff x y r))) := by
  let g:=f ∘ endoAffinePlacement x y r
  let hg : ContDiff ℝ 1 g := hf.comp (endo_affine_contDiff x y r)
  have hP := endo_affine_quasiPreserving hr x y a b
  have HM : endoAffinePullback hr x y a b u.1=(endo_rect_cont_memLp hg.continuous).toLp g := by
    apply Lp.ext
    exact (endo_affine_pullback_coe hr x y a b u.1).trans
      ((hP.ae_eq_comp h0).trans (endo_rect_cont_memLp hg.continuous).coeFn_toLp.symm)
  have HG (i : Fin 2) (v : Plane) (hv : v=if i=0 then (1,0) else (0,1)) :
      r • endoAffinePullback hr x y a b (endoGradComponent i u.2)=
        (endo_rect_cont_memLp (endo_rect_actual_partial_cont hg v)).toLp (fun z=>fderiv ℝ g z v) := by
    have hG : (endoGradComponent i u.2 : Plane→ℝ)=ᵐ[(volume : Measure Plane)]
        (fun z=>fderiv ℝ f z v) := by
      filter_upwards [(EuclideanSpace.proj (𝕜:=ℝ) i).coeFn_compLpL u.2,h1] with z h1 h2
      unfold endoGradComponent
      rw [h1,h2,hv]
      fin_cases i <;> rfl
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul r (endoAffinePullback hr x y a b (endoGradComponent i u.2)),
      endo_affine_pullback_coe hr x y a b (endoGradComponent i u.2),hP.ae_eq_comp hG,
      (endo_rect_cont_memLp (endo_rect_actual_partial_cont hg v)).coeFn_toLp] with z hA hB hC hD
    rw [hA,hD]
    change r * (endoAffinePullback hr x y a b (endoGradComponent i u.2)) z=fderiv ℝ g z v
    rw [hB,hC]
    exact (endo_affine_smooth_chain x y r f hf z v).symm
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  apply Prod.ext
  · exact HM
  · apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    apply Prod.ext
    · exact HG 0 (1,0) (by simp)
    · exact HG 1 (0,1) (by simp)

#print axioms endo_affine_smooth_chain
#print axioms endo_affine_graph_pullback_core
end EndoConnected
