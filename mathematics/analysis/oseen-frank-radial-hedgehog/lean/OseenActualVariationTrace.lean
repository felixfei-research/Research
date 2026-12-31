import OseenActualVariationAdmissibleCore
open MeasureTheory Filter Set Metric Function
noncomputable section
namespace OseenStability

theorem variation_delta_compact (v:V→V) (h:smoothBallCore v) (t:ℝ) (i:Fin 3):
    HasCompactSupport (fun x=>variationDelta v t x i) :=
  (supportK_compact v h.1).of_isClosed_subset (isClosed_tsupport _) (variation_delta_support v h t i)

theorem variation_weak_delta (v:V→V) (h:smoothBallCore v) (t:ℝ) (i j:Fin 3):
    weakPartial (fun x=>variationDelta v t x i) (fun x=>differenceJet (actualVariationJet v t) OseenRecovery.radialGradient x i j) j := by
  intro φ hφ hφs
  have hd:=actual_ibp (fun x=>variationDelta v t x i) φ ((variation_delta_smooth v h t i).of_le (by norm_num)) hφ
    (variation_delta_compact v h t i) hφs j
  change (∫ x,variationDelta v t x i*pd φ j x)=-(∫ x,jet (variationDelta v t) x i j*φ x) at hd
  rw [hd]
  congr 1
  apply integral_congr_ae
  filter_upwards [OseenRecovery.nonzeroAE] with x hx
  rw [variation_delta_gradient v h t x hx]

theorem variation_delta_L2 (v:V→V) (h:smoothBallCore v) (t:ℝ) (i:Fin 3):
    L2mem (fun x=>variationDelta v t x i) :=
  mem_l2_cont_compact _ (variation_delta_smooth v h t i).continuous (variation_delta_compact v h t i)

theorem variation_deltajet_L2 (v:V→V) (h:smoothBallCore v) (t:ℝ) (i j:Fin 3):
    L2mem (fun x=>differenceJet (actualVariationJet v t) OseenRecovery.radialGradient x i j) := by
  have hm:=mem_l2_cont_compact (pd (fun x=>variationDelta v t x i) j)
    (pd_cont _ ((variation_delta_smooth v h t i).of_le (by norm_num)) j)
    (pd_support _ (variation_delta_compact v h t i) j)
  apply hm.ae_eq
  filter_upwards [OseenRecovery.nonzeroAE] with x hx
  exact congr_fun (congr_fun (variation_delta_gradient v h t x hx) i) j

theorem variation_actual_trace (v:V→V) (h:smoothBallCore v) (t:ℝ):
    ordinaryH10 (variationDelta v t) (differenceJet (actualVariationJet v t) OseenRecovery.radialGradient) := by
  apply compact_weak_H10 _ _ (supportK v) (supportK_compact v h.1) h.2.2
    (variation_delta_L2 v h t) (variation_deltajet_L2 v h t)
  · intro i
    exact subset_closure.trans (variation_delta_support v h t i)
  · exact variation_weak_delta v h t
#print axioms variation_actual_trace
end OseenStability
