import EndoAffinePullback
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal NNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

def endoH1Physical (a b : ℝ) : endoRectH1 a b→L[ℝ] EndoRectPhysical a b :=
  (endoRectPhysicalMap a b).comp (endoRectH1 a b).subtypeL

def endoWindowH1 (a b : ℝ) (W : Set (ℝ×ℝ)) : Submodule ℝ (endoRectH1 a b) :=
  LinearMap.ker ((endoLpRestrict (Measure.restrict_le_self (s:=Wᶜ))).comp (endoH1Trace a b)).toLinearMap

theorem endo_windowH1_mem {a b : ℝ} {W : Set (ℝ×ℝ)} (hW : MeasurableSet W) (u : endoRectH1 a b) :
    u∈endoWindowH1 a b W ↔ TraceIn (endoH1Trace a b) W u := by
  let ν := (endoBoundaryVolume a b).restrict Wᶜ
  let T := endoH1Trace a b u
  change endoLpRestrict (ν:=ν) Measure.restrict_le_self T=0 ↔ _
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have H := endo_Lp_restrict_coe (ν:=ν) Measure.restrict_le_self T
  constructor
  · intro h
    exact (ae_restrict_iff' hW.compl).mp (H.symm.trans h)
  · intro h
    exact H.trans ((ae_restrict_iff' hW.compl).mpr h)

theorem endo_windowH1_closed (a b : ℝ) (W : Set (ℝ×ℝ)) :
    IsClosed (endoWindowH1 a b W : Set (endoRectH1 a b)) :=
  ContinuousLinearMap.isClosed_ker ((endoLpRestrict (Measure.restrict_le_self (s:=Wᶜ))).comp (endoH1Trace a b))

instance (a b : ℝ) (W : Set (ℝ×ℝ)) : CompleteSpace (endoWindowH1 a b W) :=
  (endo_windowH1_closed a b W).completeSpace_coe

def endoPhysicalGraphConstant (a b : ℝ) : ℝ≥0 := Real.toNNReal (2*a⁻¹+2*b⁻¹+12)

theorem endo_physical_graph_bound {a b : ℝ} (ha : 0<a) (hb : 0<b) (u : endoRectH1 a b) :
    ‖u‖≤(endoPhysicalGraphConstant a b : ℝ)*‖endoH1Physical a b u‖ := by
  let P := endoH1Physical a b u
  have hM : ‖endoRectMassMap a b u.val‖≤‖P‖ := WithLp.norm_fst_le _ P
  have hX : ‖endoRectDxMap a b u.val‖≤‖P‖ :=
    (WithLp.norm_fst_le _ P.snd).trans (WithLp.norm_snd_le _ P)
  have hY : ‖endoRectDyMap a b u.val‖≤‖P‖ :=
    (WithLp.norm_snd_le _ P.snd).trans (WithLp.norm_snd_le _ P)
  have hM2 := pow_le_pow_left₀ (norm_nonneg _) hM 2
  have hX2 := pow_le_pow_left₀ (norm_nonneg _) hX 2
  have hY2 := pow_le_pow_left₀ (norm_nonneg _) hY 2
  let C := 2*a⁻¹+2*b⁻¹+4
  have hC : 4≤C := by dsimp [C]; linarith [inv_pos.mpr ha,inv_pos.mpr hb]
  have hT := endo_rect_H1_trace_estimate ha hb (by norm_num : 0<(1:ℝ)) u
  have hT' : ‖endoRectTraceMap a b u.val‖^2 ≤ C*‖P‖^2+2*(‖P‖^2+‖P‖^2) := by
    apply hT.trans
    norm_num only [inv_one,mul_one]
    have h : 0≤C := by linarith
    change C*‖endoRectMassMap a b u.val‖^2+2*(‖endoRectDxMap a b u.val‖^2+‖endoRectDyMap a b u.val‖^2)≤_
    gcongr
  have hU := endo_rect_graph_norm_identity a b u.val
  change ‖u.val‖≤(endoPhysicalGraphConstant a b : ℝ)*‖P‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hConst : (endoPhysicalGraphConstant a b : ℝ)=C+8 := by
    unfold endoPhysicalGraphConstant
    rw [Real.coe_toNNReal _ (by positivity)]
    dsimp [C];ring
  rw [hConst,mul_pow]
  have hh : ‖u.val‖^2≤(C+7)*‖P‖^2 := by nlinarith
  apply hh.trans
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C]) (sq_nonneg _)

def endoPhysicalWindowForm (a b : ℝ) (W : Set (ℝ×ℝ)) : Submodule ℝ (EndoRectPhysical a b) :=
  LinearMap.range ((endoH1Physical a b).comp (endoWindowH1 a b W).subtypeL).toLinearMap

theorem endo_physical_window_closed {a b : ℝ} (ha : 0<a) (hb : 0<b) (W : Set (ℝ×ℝ)) :
    IsClosed (endoPhysicalWindowForm a b W : Set (EndoRectPhysical a b)) := by
  let L := (endoH1Physical a b).comp (endoWindowH1 a b W).subtypeL
  have H : AntilipschitzWith (endoPhysicalGraphConstant a b) L :=
    L.antilipschitz_of_bound fun u=>endo_physical_graph_bound ha hb u.val
  exact H.isClosed_range L.uniformContinuous

#print axioms endo_windowH1_mem
#print axioms endo_physical_graph_bound
#print axioms endo_physical_window_closed
end EndoConnected
