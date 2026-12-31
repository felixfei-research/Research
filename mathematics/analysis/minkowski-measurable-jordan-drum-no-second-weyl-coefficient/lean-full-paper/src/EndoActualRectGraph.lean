import EndoBoundaryGraphEstimate
import Mathlib.Analysis.InnerProductSpace.ProdL2
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1500000

abbrev EndoRectL2 (a b : ℝ) := Lp ℝ 2 (endoRectVolume a b)
abbrev EndoBoundaryL2 (a b : ℝ) := Lp ℝ 2 (endoBoundaryVolume a b)
abbrev EndoRectGrad (a b : ℝ) := WithLp 2 (EndoRectL2 a b × EndoRectL2 a b)
abbrev EndoRectPhysical (a b : ℝ) := WithLp 2 (EndoRectL2 a b × EndoRectGrad a b)
abbrev EndoRectGraph (a b : ℝ) := WithLp 2 (EndoRectPhysical a b × EndoBoundaryL2 a b)

def endoRectPhysicalMap (a b : ℝ) : EndoRectGraph a b →L[ℝ] EndoRectPhysical a b :=
  (ContinuousLinearMap.fst ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

def endoRectTraceMap (a b : ℝ) : EndoRectGraph a b →L[ℝ] EndoBoundaryL2 a b :=
  (ContinuousLinearMap.snd ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

def endoRectMassMap (a b : ℝ) : EndoRectGraph a b →L[ℝ] EndoRectL2 a b :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
    (endoRectPhysicalMap a b))

def endoRectGradMap (a b : ℝ) : EndoRectGraph a b →L[ℝ] EndoRectGrad a b :=
  (ContinuousLinearMap.snd ℝ _ _).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
    (endoRectPhysicalMap a b))

def endoRectDxMap (a b : ℝ) : EndoRectGraph a b →L[ℝ] EndoRectL2 a b :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
    (endoRectGradMap a b))

def endoRectDyMap (a b : ℝ) : EndoRectGraph a b →L[ℝ] EndoRectL2 a b :=
  (ContinuousLinearMap.snd ℝ _ _).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
    (endoRectGradMap a b))

def endoSmoothRectJet (a b : ℝ) (f : ℝ×ℝ→ℝ) (hf : ContDiff ℝ 1 f) : EndoRectGraph a b :=
  WithLp.toLp 2 (WithLp.toLp 2
     ((endo_rect_cont_memLp hf.continuous).toLp f,
      WithLp.toLp 2 ((endo_rect_cont_memLp (endo_rect_actual_partial_cont hf (1,0))).toLp
                    (fun z => fderiv ℝ f z (1,0)),
         (endo_rect_cont_memLp (endo_rect_actual_partial_cont hf (0,1))).toLp
                    (fun z => fderiv ℝ f z (0,1)))),
    (endo_boundary_cont_memLp hf.continuous).toLp f)

theorem endo_smooth_graph_trace_norm {a b ε : ℝ} (ha : 0<a) (hb : 0<b) (hε : 0<ε)
    (f : ℝ×ℝ→ℝ) (hf : ContDiff ℝ 1 f) :
    ‖endoRectTraceMap a b (endoSmoothRectJet a b f hf)‖^2 ≤
      (2*a⁻¹+2*b⁻¹+4*ε⁻¹)*‖endoRectMassMap a b (endoSmoothRectJet a b f hf)‖^2+
      2*ε*(‖endoRectDxMap a b (endoSmoothRectJet a b f hf)‖^2+
        ‖endoRectDyMap a b (endoSmoothRectJet a b f hf)‖^2) := by
  change ‖(endo_boundary_cont_memLp hf.continuous).toLp f‖^2 ≤
    (2*a⁻¹+2*b⁻¹+4*ε⁻¹)*‖(endo_rect_cont_memLp hf.continuous).toLp f‖^2+
    2*ε*(‖(endo_rect_cont_memLp (endo_rect_actual_partial_cont hf (1,0))).toLp
      (fun z => fderiv ℝ f z (1,0))‖^2+
      ‖(endo_rect_cont_memLp (endo_rect_actual_partial_cont hf (0,1))).toLp
      (fun z => fderiv ℝ f z (0,1))‖^2)
  simp only [endo_memLp_norm_sq]
  exact endo_actual_boundary_estimate ha hb hε hf

theorem endo_rect_graph_norm_identity (a b : ℝ) (u : EndoRectGraph a b) :
    ‖u‖^2 = ‖endoRectMassMap a b u‖^2 + ‖endoRectDxMap a b u‖^2 +
      ‖endoRectDyMap a b u‖^2 + ‖endoRectTraceMap a b u‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪u,u⟫_ℝ = ‖endoRectMassMap a b u‖^2 + ‖endoRectDxMap a b u‖^2 +
    ‖endoRectDyMap a b u‖^2 + ‖endoRectTraceMap a b u‖^2
  rw [← real_inner_self_eq_norm_sq (endoRectMassMap a b u), ← real_inner_self_eq_norm_sq (endoRectDxMap a b u),
     ← real_inner_self_eq_norm_sq (endoRectDyMap a b u), ← real_inner_self_eq_norm_sq (endoRectTraceMap a b u)]
  change ⟪endoRectMassMap a b u,endoRectMassMap a b u⟫_ℝ +
     (⟪endoRectDxMap a b u,endoRectDxMap a b u⟫_ℝ + ⟪endoRectDyMap a b u,endoRectDyMap a b u⟫_ℝ) +
     ⟪endoRectTraceMap a b u,endoRectTraceMap a b u⟫_ℝ = _
  ring
#print axioms endo_smooth_graph_trace_norm
#print axioms endo_rect_graph_norm_identity
end EndoConnected
