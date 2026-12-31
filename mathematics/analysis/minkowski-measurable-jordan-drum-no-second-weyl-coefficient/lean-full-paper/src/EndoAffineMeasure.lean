import EndoRoomWindowLocalizationActual
open Set Filter MeasureTheory EndoJordan
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem endo_map_affine_real {r : ℝ} (hr : 0<r) (x : ℝ) :
    Measure.map (fun t:ℝ=>x+r*t) volume=ENNReal.ofReal r⁻¹ • (volume : Measure ℝ) := by
  change Measure.map ((fun t:ℝ=>x+t) ∘ (fun t:ℝ=>r*t)) volume=_
  rw [←Measure.map_map (by fun_prop) (by fun_prop),Real.map_volume_mul_left hr.ne',
    abs_of_pos (inv_pos.mpr hr),Measure.map_smul,(measurePreserving_add_left volume x).map_eq]

theorem endo_affine_volume {r : ℝ} (hr : 0<r) (x y : ℝ) :
    Measure.map (endoAffinePlacement x y r) volume=ENNReal.ofReal (r⁻¹)^2 • (volume : Measure Plane) := by
  change Measure.map (Prod.map (fun t:ℝ=>x+r*t) (fun t:ℝ=>y+r*t)) (volume.prod volume)=
    ENNReal.ofReal (r⁻¹)^2 • (volume.prod volume)
  rw [←Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),endo_map_affine_real hr,
    endo_map_affine_real hr,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,pow_two]

theorem endo_affine_rect_measure {r : ℝ} (hr : 0<r) (x y a b : ℝ) :
    Measure.map (endoAffinePlacement x y r) (endoRectVolume a b)=
      ENNReal.ofReal (r⁻¹)^2 • ((volume : Measure Plane).restrict (rect x y (r*a) (r*b))) := by
  rw [endoRectVolume,Measure.prod_restrict]
  change Measure.map (endoAffinePlacement x y r) ((volume : Measure Plane).restrict (Icc 0 a ×ˢ Icc 0 b))=_
  have hm : Measurable (endoAffinePlacement x y r) := by unfold endoAffinePlacement;fun_prop
  ext S hS
  rw [Measure.map_apply hm hS,Measure.restrict_apply (hm hS),Measure.smul_apply,
    Measure.restrict_apply hS]
  have hRect : (endoAffinePlacement x y r) ⁻¹' rect x y (r*a) (r*b) = Icc 0 a ×ˢ Icc 0 b := by
    ext z; exact endo_affine_closedRect hr z
  rw [←hRect,←preimage_inter]
  have he := congrArg (fun μ : Measure Plane=>μ (S∩rect x y (r*a) (r*b))) (endo_affine_volume hr x y)
  change (Measure.map (endoAffinePlacement x y r) volume) (S∩rect x y (r*a) (r*b))= (ENNReal.ofReal (r⁻¹)^2 • (volume : Measure Plane)) (S∩rect x y (r*a) (r*b)) at he
  have hR : MeasurableSet (rect x y (r*a) (r*b)) := (isClosed_Icc.prod isClosed_Icc).measurableSet
  rw [Measure.map_apply hm (hS.inter hR),Measure.smul_apply] at he
  exact he

#print axioms endo_affine_volume
#print axioms endo_affine_rect_measure
end EndoConnected
