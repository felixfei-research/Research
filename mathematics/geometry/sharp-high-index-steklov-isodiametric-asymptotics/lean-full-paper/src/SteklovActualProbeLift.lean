import SteklovLipGraphLift
import SteklovActualClassicalCap
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal InnerProductSpace
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 3000000
theorem steklov_actual_probe_lift (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier)
    {f : Plane→ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L f K.carrier)
    (hf : EuclideanWeakH1 (interior K.carrier) f) :
    ∃ u : steklovH1 K,
      ((steklovMassMap K u.val : SteklovBulkL2 K) : Plane→ℝ)=ᵐ[steklovInteriorVolume K] f ∧
      ((steklovTraceMap K u.val : SteklovTraceL2 K) : Plane→ℝ)=ᵐ[steklovBoundaryVolume K] f ∧
      ‖steklovDxMap K u.val‖^2+‖steklovDyMap K u.val‖^2=actualEuclideanWeakEnergy (interior K.carrier) f ∧
      ‖steklovTraceMap K u.val‖^2=K.actualBodyBoundaryMass f := by
  obtain ⟨F,hLip,hEq⟩:=hL.extend_real
  let g:=fun z=>lineDeriv ℝ f z (EuclideanSpace.single (0:Fin 2) (1:ℝ))
  let h:=fun z=>lineDeriv ℝ f z (EuclideanSpace.single (1:Fin 2) (1:ℝ))
  have hF:=steklov_bulk_cont_memLp K hLip.continuous
  have hFt:=steklov_trace_cont_memLp K hLip.continuous
  have hg:MemLp g 2 (steklovInteriorVolume K):=(hf.2 0).1
  have hh:MemLp h 2 (steklovInteriorVolume K):=(hf.2 1).1
  have hAE : F=ᵐ[steklovInteriorVolume K] f := by
    filter_upwards [ae_restrict_mem (μ:=volume) isOpen_interior.measurableSet] with z hz
    exact (hEq (interior_subset hz)).symm
  have hAEt : F=ᵐ[steklovBoundaryVolume K] f := by
    filter_upwards [ae_restrict_mem (μ:=Measure.hausdorffMeasure (X:=Plane) 1) isClosed_frontier.measurableSet] with z hz
    exact (hEq (steklov_frontier_subset K hz)).symm
  have hWeak (i : Fin 2) : SteklovWeakPartial (interior K.carrier) F
      (fun z=>lineDeriv ℝ f z (EuclideanSpace.single i (1:ℝ))) i := by
    intro φ hφ hφC hφD
    have H:=(hf.2 i).2 φ hφ hφC hφD
    have HE : (∫ z in interior K.carrier,F z*steklovPartial i φ z)=
        ∫ z in interior K.carrier,f z*lineDeriv ℝ φ z (EuclideanSpace.single i (1:ℝ)) := by
      apply integral_congr_ae
      filter_upwards [hAE] with z hz
      rw [hz,steklovPartial, (hφ.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv]
    rwa [HE]
  let u : steklovH1 K := ⟨WithLp.toLp 2 (steklovTriple K (hF.toLp F) (hg.toLp g) (hh.toLp h),hFt.toLp F),
    steklov_lip_weak_graph_lift K hc F g h hF hLip.continuous hLip.lipschitzOnWith hg hh (hWeak 0) (hWeak 1)⟩
  refine ⟨u,hF.coeFn_toLp.trans hAE,hFt.coeFn_toLp.trans hAEt,?_,?_⟩
  · change ‖hg.toLp g‖^2+‖hh.toLp h‖^2=_
    rw [endo_memLp_norm_sq,endo_memLp_norm_sq,actualEuclideanWeakEnergy,integral_add hg.integrable_sq hh.integrable_sq]
  · change ‖hFt.toLp F‖^2=_
    rw [endo_memLp_norm_sq,DiameterAlignedBody.actualBodyBoundaryMass]
    exact integral_congr_ae (hAEt.mono fun z hz=>by change F z^2=f z^2; rw [hz])
#print axioms steklov_actual_probe_lift
end SharpSteklov
