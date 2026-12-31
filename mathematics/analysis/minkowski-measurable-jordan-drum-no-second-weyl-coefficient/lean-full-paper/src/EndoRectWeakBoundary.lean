import EndoBoundaryPair
import EndoRectWeakGraph
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000

theorem endo_rect_full_weak_x {a b : ℝ} (ha : 0<a)
    (u : endoRectH1 a b) (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ 1 φ) :
    endoRectPair φ hφ.continuous (endoRectDxMap a b u.val) =
      endoEdgePair (endo_va_le a b) φ hφ.continuous (endoRectTraceMap a b u.val) -
      endoEdgePair (endo_v0_le a b) φ hφ.continuous (endoRectTraceMap a b u.val) -
      endoRectPair (fun z => fderiv ℝ φ z (1,0)) (endo_rect_actual_partial_cont hφ _)
        (endoRectMassMap a b u.val) := by
  let S : Set (EndoRectGraph a b) := {v | endoRectPair φ hφ.continuous (endoRectDxMap a b v) =
      endoEdgePair (endo_va_le a b) φ hφ.continuous (endoRectTraceMap a b v) -
      endoEdgePair (endo_v0_le a b) φ hφ.continuous (endoRectTraceMap a b v) -
      endoRectPair (fun z => fderiv ℝ φ z (1,0)) (endo_rect_actual_partial_cont hφ _)
        (endoRectMassMap a b v)}
  have hs : IsClosed S := isClosed_eq
    ((endo_rect_pair_cont _ _).comp (endoRectDxMap a b).continuous)
    ((((endo_edgePair_cont _ _ _).comp (endoRectTraceMap a b).continuous).sub
      ((endo_edgePair_cont _ _ _).comp (endoRectTraceMap a b).continuous)).sub
      ((endo_rect_pair_cont _ _).comp (endoRectMassMap a b).continuous))
  apply closure_minimal (s:=((endoRectCore a b):Set _)) _ hs u.property
  rintro v ⟨f,hf,rfl⟩
  change endoRectPair φ hφ.continuous ((endo_rect_cont_memLp (endo_rect_actual_partial_cont hf (1,0))).toLp
    (fun z=>fderiv ℝ f z (1,0))) =
    endoEdgePair (endo_va_le a b) φ hφ.continuous ((endo_boundary_cont_memLp hf.continuous).toLp f) -
    endoEdgePair (endo_v0_le a b) φ hφ.continuous ((endo_boundary_cont_memLp hf.continuous).toLp f) -
    endoRectPair (fun z=>fderiv ℝ φ z (1,0)) (endo_rect_actual_partial_cont hφ _)
      ((endo_rect_cont_memLp hf.continuous).toLp f)
  rw [endo_rect_pair_actual,endo_edgePair_va_actual _ _ hf.continuous,endo_edgePair_v0_actual _ _ hf.continuous,
      endo_rect_pair_actual]
  exact endo_rect_full_ibp_x ha hf hφ

theorem endo_rect_full_weak_y {a b : ℝ} (hb : 0<b)
    (u : endoRectH1 a b) (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ 1 φ) :
    endoRectPair φ hφ.continuous (endoRectDyMap a b u.val) =
      endoEdgePair (endo_hb_le a b) φ hφ.continuous (endoRectTraceMap a b u.val) -
      endoEdgePair (endo_h0_le a b) φ hφ.continuous (endoRectTraceMap a b u.val) -
      endoRectPair (fun z => fderiv ℝ φ z (0,1)) (endo_rect_actual_partial_cont hφ _)
        (endoRectMassMap a b u.val) := by
  let S : Set (EndoRectGraph a b) := {v | endoRectPair φ hφ.continuous (endoRectDyMap a b v) =
      endoEdgePair (endo_hb_le a b) φ hφ.continuous (endoRectTraceMap a b v) -
      endoEdgePair (endo_h0_le a b) φ hφ.continuous (endoRectTraceMap a b v) -
      endoRectPair (fun z => fderiv ℝ φ z (0,1)) (endo_rect_actual_partial_cont hφ _)
        (endoRectMassMap a b v)}
  have hs : IsClosed S := isClosed_eq
    ((endo_rect_pair_cont _ _).comp (endoRectDyMap a b).continuous)
    ((((endo_edgePair_cont _ _ _).comp (endoRectTraceMap a b).continuous).sub
      ((endo_edgePair_cont _ _ _).comp (endoRectTraceMap a b).continuous)).sub
      ((endo_rect_pair_cont _ _).comp (endoRectMassMap a b).continuous))
  apply closure_minimal (s:=((endoRectCore a b):Set _)) _ hs u.property
  rintro v ⟨f,hf,rfl⟩
  change endoRectPair φ hφ.continuous ((endo_rect_cont_memLp (endo_rect_actual_partial_cont hf (0,1))).toLp
    (fun z=>fderiv ℝ f z (0,1))) =
    endoEdgePair (endo_hb_le a b) φ hφ.continuous ((endo_boundary_cont_memLp hf.continuous).toLp f) -
    endoEdgePair (endo_h0_le a b) φ hφ.continuous ((endo_boundary_cont_memLp hf.continuous).toLp f) -
    endoRectPair (fun z=>fderiv ℝ φ z (0,1)) (endo_rect_actual_partial_cont hφ _)
      ((endo_rect_cont_memLp hf.continuous).toLp f)
  rw [endo_rect_pair_actual,endo_edgePair_hb_actual _ _ hf.continuous,endo_edgePair_h0_actual _ _ hf.continuous,
      endo_rect_pair_actual]
  exact endo_rect_full_ibp_y hb hf hφ

theorem endo_rect_trace_zero_x {a b : ℝ} (ha : 0<a) (u : endoRectH1 a b)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ 1 φ)
    (hL : endoLpRestrict (endo_v0_le a b) (endoRectTraceMap a b u.val)=0)
    (hR : endoLpRestrict (endo_va_le a b) (endoRectTraceMap a b u.val)=0) :
    endoRectPair φ hφ.continuous (endoRectDxMap a b u.val) =
    -endoRectPair (fun z => fderiv ℝ φ z (1,0)) (endo_rect_actual_partial_cont hφ _)
      (endoRectMassMap a b u.val) := by
  have H := endo_rect_full_weak_x ha u φ hφ
  unfold endoEdgePair at H
  simpa [hL,hR] using H
theorem endo_rect_trace_zero_y {a b : ℝ} (hb : 0<b) (u : endoRectH1 a b)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ 1 φ)
    (hB : endoLpRestrict (endo_h0_le a b) (endoRectTraceMap a b u.val)=0)
    (hT : endoLpRestrict (endo_hb_le a b) (endoRectTraceMap a b u.val)=0) :
    endoRectPair φ hφ.continuous (endoRectDyMap a b u.val) =
    -endoRectPair (fun z => fderiv ℝ φ z (0,1)) (endo_rect_actual_partial_cont hφ _)
      (endoRectMassMap a b u.val) := by
  have H := endo_rect_full_weak_y hb u φ hφ
  unfold endoEdgePair at H
  simpa [hB,hT] using H

#print axioms endo_rect_full_weak_x
#print axioms endo_rect_full_weak_y
#print axioms endo_rect_trace_zero_x
#print axioms endo_rect_trace_zero_y
end EndoConnected
