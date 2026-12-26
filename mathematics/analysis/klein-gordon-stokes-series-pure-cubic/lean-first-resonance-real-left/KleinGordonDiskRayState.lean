import KleinGordonActualDiskStep
import KleinGordonDiskRayStateFromVolterra
import KleinGordonAnalyticRayGlue

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000

/-- Actual nonlinear RayState continuation as a holomorphic family of
continuous histories on an enlarged segment. The old and new histories
match, and for nearby directions the full nonlinear mode equation survives
the joining operation. -/
theorem actual_disk_ray_state_extension (a b : ℝ) (ha : 0<a) (hab : a≤b) (hb2 : b≤2*a)
    (c : ℕ→ℂ) (L : ℝ) (hL : 1≤L) (hc : ∀ n,‖c n‖≤L^(n+1))
    (hodd : ∀ n,¬Odd (n+3)→c n=0)
    (u : ℂ→HistorySpace a) (p0 : ℂ) (hp0 : diskRayGood b p0) (hu : AnalyticAt ℂ u p0)
    (hState : ∀ᶠ p in nhds p0,RayState c p a (segmentCutoff a ha.le (u p)))
    (C : ℝ) (hC : 0≤C)
    (hK : ∀ w∈Icc 0 (b-a),‖rayDerivativeKernel c (segmentCutoff a ha.le (u p0)) w‖≤C*w)
    (hsmall : C*(b-a)^2*diskRayBound p0 a b<1) :
    ∃ U : ℂ→HistorySpace b, AnalyticAt ℂ U p0 ∧
      (∀ᶠ p in nhds p0,RayState c p b (segmentCutoff b (ha.le.trans hab) (U p))) ∧
      ∀ᶠ p in nhds p0, AgreeThrough (segmentCutoff b (ha.le.trans hab) (U p)) (segmentCutoff a ha.le (u p)) a := by
  obtain ⟨G,hG,hGeq⟩ := actual_disk_history_step a b ha hab c L hL hc u p0 hp0 hu C hC hK hsmall
  let R := diskResolventFamily a b ha hab
  let v : ℂ→RayFunctions a b := fun p=>applyRayFamilyCLM a b (R p) (G p)
  let U : ℂ→HistorySpace b := fun p=>analyticHistoryGlueCLM a b ha.le hab (u p,v p)
  have hRa : AnalyticAt ℂ R p0 := actual_diskResolventFamily_analyticAt a b ha hab p0 hp0
  have hv : AnalyticAt ℂ v p0 := by
    have hb : AnalyticAt ℂ (fun x : RayOperatorFamily a b × RayFunctions a b=>applyRayFamilyCLM a b x.1 x.2) (R p0,G p0) :=
      ContinuousLinearMap.analyticAt_bilinear (𝕜:=ℂ) (E:=RayOperatorFamily a b) (F:=RayFunctions a b) (G:=RayFunctions a b) (applyRayFamilyCLM a b) (R p0,G p0)
    exact AnalyticAt.comp (f:=fun p=>(R p,G p)) (x:=p0) hb (hRa.prod hG)
  have hUa : AnalyticAt ℂ U p0 :=
    AnalyticAt.comp (f:=fun p=>(u p,v p)) (x:=p0)
      (ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=HistorySpace a × RayFunctions a b) (F:=HistorySpace b)
        (analyticHistoryGlueCLM a b ha.le hab) _) (hu.prod hv)
  have hNew : ∀ᶠ p in nhds p0,RayState c p b (segmentCutoff b (ha.le.trans hab) (U p)) ∧
      AgreeThrough (segmentCutoff b (ha.le.trans hab) (U p)) (segmentCutoff a ha.le (u p)) a := by
    filter_upwards [hState,hGeq] with p hsp hvp
    obtain ⟨hp,heq⟩ := hvp
    let g := segmentCutoff a ha.le (u p)
    have hphys : v p=physicalDiskRayStep p a b hp ha hab (G p) := by
      apply ContinuousMap.ext
      intro t
      change applyRayFamilyCLM a b (R p) (G p) t=_
      rw [applyRayFamilyCLM_apply]
      change diskResolventFamily a b ha hab p t (G p t)=_
      rw [diskResolventFamily_apply a b ha hab p hp t]
      rfl
    have hnew := rayState_from_disk_volterra c p a b hp ha hab hb2 g hsp L hL hc hodd (G p) heq
    change RayState c p b (extendRay g a b hab (physicalDiskRayStep p a b hp ha hab (G p))) ∧
      AgreeThrough (extendRay g a b hab (physicalDiskRayStep p a b hp ha hab (G p))) g a ∧
      physicalDiskRayStep p a b hp ha hab (G p) ⟨a,le_rfl,hab⟩=g a at hnew
    rw [←hphys] at hnew
    have he : v p ⟨a,le_rfl,hab⟩=u p ⟨a,ha.le,le_rfl⟩ := hnew.2.2.trans (segmentCutoff_val a ha.le (u p) ⟨a,ha.le,le_rfl⟩)
    have hcut : segmentCutoff b (ha.le.trans hab) (U p)=extendRay g a b hab (v p) := by
      change segmentCutoff b (ha.le.trans hab) (analyticHistoryGlueCLM a b ha.le hab (u p,v p))=_
      rw [analyticHistoryGlueCLM_apply]
      exact analyticHistoryGlue_cutoff_eq a b ha.le hab (u p) (v p) he
    rw [hcut]
    exact ⟨hnew.1,hnew.2.1⟩
  exact ⟨U,hUa,hNew.mono fun _ h=>h.1,hNew.mono fun _ h=>h.2⟩

end KGActual
#print axioms KGActual.actual_disk_ray_state_extension
