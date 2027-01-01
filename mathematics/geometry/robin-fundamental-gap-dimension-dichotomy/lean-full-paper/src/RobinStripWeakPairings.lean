import RobinStripProductTest
import RobinGlobalWeakCoordinate
import RobinLimitStripCompactInside
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1800000
theorem strip_weak_pairings (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (J:Set ℝ) (a b:ℝ)
    (hS:∀ l r, l ∈ J → r ∈ J → ∀ᶠ n in atTop,∀ s ∈ Icc l r, localizedAxial (K n) (β n) (hβ n) s∈Ioo (0:ℝ) 1)
    (hR:∀ l r, l ∈ J → r ∈ J → TendstoUniformlyOn (fun n=>localizedRoof (K n) (β n) (hβ n)) (fun x=>a*x+b+1) atTop (Icc l r))
    (hF:∀ l r, l ∈ J → r ∈ J → TendstoUniformlyOn (fun n=>localizedFloor (K n) (β n) (hβ n)) (fun x=>a*x+b) atTop (Icc l r))
    (u:∀ n,H1 (localizedRegion (K n) (β n) (hβ n))) (V:Lp ℝ 2 (volume:Measure (Point 2)))
    (P:Fin 2→Lp ℝ 2 (volume:Measure (Point 2)))
    (hV:Tendsto (fun n=>globalH1Mass (localizedRegion (K n) (β n) (hβ n)) (u n)) atTop (𝓝 V))
    (hP:∀ i (L:Lp ℝ 2 (volume:Measure (Point 2))→L[ℝ]ℝ),
      Tendsto (fun n=>L (globalPartial (localizedRegion (K n) (β n) (hβ n)) (u n) i)) atTop (𝓝 (L (P i))))
    {g η:ℝ→ℝ} (hg:ContDiff ℝ ∞ g) (hgc:HasCompactSupport g) (hgS:tsupport g⊆J)
    (hη:ContDiff ℝ ∞ η) (hηc:HasCompactSupport η) (hηS:tsupport η⊆Ioo (0:ℝ) 1) :
    (∫ p:ℝ×ℝ,g p.1*η p.2*(P 0 (stripCoordinates a b p)+a*P 1 (stripCoordinates a b p)))=
      -(∫ p:ℝ×ℝ,deriv g p.1*η p.2*V (stripCoordinates a b p)) ∧
    (∫ p:ℝ×ℝ,g p.1*η p.2*P 1 (stripCoordinates a b p))=
      -(∫ p:ℝ×ℝ,g p.1*deriv η p.2*V (stripCoordinates a b p)) := by
  let φ:=stripProductTest a b g η
  have hφ:=strip_product_smooth a b hg hη
  have hφc:=strip_product_compact a b hgc hηc
  have hφS:=strip_product_inside J a b hgS hηS
  have hs:=localized_strip_compact_inside K β hβ J a b hS hR hF hφc.isCompact hφS
  have H (i:Fin 2):=global_coordinate_weak_limit (fun n=>localizedRegion (K n) (β n) (hβ n)) u i V (P i) hV (hP i)
    (hφ.of_le (by simp)) hφc hs
  let C:=stripCoordinates a b
  have hMap:=strip_coordinates_preserving a b
  have hE (p:ℝ×ℝ):φ (C p)=g p.1*η p.2:=by
    rcases p with ⟨x,y⟩
    unfold φ C stripProductTest
    rw [strip_coordinates_apply,planeCart_x,planeCart_y,show a*x+b+y-(a*x+b)=y by ring]
  have hD (p:ℝ×ℝ):bulkPartial 0 φ (C p)=deriv g p.1*η p.2-a*g p.1*deriv η p.2 ∧
      bulkPartial 1 φ (C p)=g p.1*deriv η p.2:=by
    rcases p with ⟨x,y⟩
    have HH:=strip_product_partials a b hg hη (C (x,y))
    change bulkPartial 0 φ (C (x,y))=_ ∧ bulkPartial 1 φ (C (x,y))=_
    unfold C at HH ⊢
    rw [strip_coordinates_apply,planeCart_x,planeCart_y,show a*x+b+y-(a*x+b)=y by ring] at HH
    exact HH
  have H' (i:Fin 2):(∫ p:ℝ×ℝ,g p.1*η p.2*P i (C p))=-(∫ p:ℝ×ℝ,bulkPartial i φ (C p)*V (C p)):=by
    have HH:=H i
    change (∫ z,φ z*P i z)=-(∫ z,bulkPartial i φ z*V z) at HH
    rw [←hMap.integral_comp C.measurableEmbedding (fun z=>φ z*P i z),←hMap.integral_comp C.measurableEmbedding (fun z=>bulkPartial i φ z*V z)] at HH
    change (∫ p:ℝ×ℝ,φ (C p)*P i (C p))=-(∫ p:ℝ×ℝ,bulkPartial i φ (C p)*V (C p)) at HH
    simpa only [hE] using HH
  have H1:=H' 1
  simp_rw [(fun p=>(hD p).2)] at H1
  refine ⟨?_,H1⟩
  have H0:=H' 0
  simp_rw [(fun p=>(hD p).1)] at H0
  have hIntP (i:Fin 2):Integrable (fun p:ℝ×ℝ=>g p.1*η p.2*P i (C p)) volume:=by
    have hI:Integrable (fun z=>φ z*P i z) volume:=(show MemLp φ 2 volume from hφ.continuous.memLp_of_hasCompactSupport hφc).integrable_mul (Lp.memLp (P i))
    have HH:Integrable (fun p:ℝ×ℝ=>φ (C p)*P i (C p)) volume:=hMap.integrable_comp_emb C.measurableEmbedding |>.2 hI
    simpa only [hE] using HH
  have hIntV:Integrable (fun p:ℝ×ℝ=>g p.1*deriv η p.2*V (C p)) volume:=by
    have hD1:HasCompactSupport (bulkPartial 1 φ):=HasCompactSupport.of_support_subset_isCompact hφc ((bulk_partial_support 1).trans subset_rfl)
    have hI:Integrable (fun z=>bulkPartial 1 φ z*V z) volume:=(show MemLp (bulkPartial 1 φ) 2 volume from (partial_continuous (hφ.of_le (by simp)) 1).memLp_of_hasCompactSupport hD1).integrable_mul (Lp.memLp V)
    have HH:Integrable (fun p:ℝ×ℝ=>bulkPartial 1 φ (C p)*V (C p)) volume:=hMap.integrable_comp_emb C.measurableEmbedding |>.2 hI
    simpa only [(fun p=>(hD p).2)] using HH
  have hIntD:Integrable (fun p:ℝ×ℝ=>deriv g p.1*η p.2*V (C p)) volume:=by
    have hD0:HasCompactSupport (bulkPartial 0 φ):=HasCompactSupport.of_support_subset_isCompact hφc ((bulk_partial_support 0).trans subset_rfl)
    have hI:Integrable (fun z=>bulkPartial 0 φ z*V z) volume:=(show MemLp (bulkPartial 0 φ) 2 volume from (partial_continuous (hφ.of_le (by simp)) 0).memLp_of_hasCompactSupport hD0).integrable_mul (Lp.memLp V)
    have HH:Integrable (fun p:ℝ×ℝ=>bulkPartial 0 φ (C p)*V (C p)) volume:=hMap.integrable_comp_emb C.measurableEmbedding |>.2 hI
    apply (HH.add (hIntV.const_mul a)).congr
    exact ae_of_all _ fun p=>by change bulkPartial 0 φ (C p)*V (C p)+a*(g p.1*deriv η p.2*V (C p))=_;rw [(hD p).1];ring
  have H0':(∫ p:ℝ×ℝ,g p.1*η p.2*P 0 (C p))=-(∫ p:ℝ×ℝ,deriv g p.1*η p.2*V (C p))+a*(∫ p:ℝ×ℝ,g p.1*deriv η p.2*V (C p)):=by
    have hEq:(∫ p:ℝ×ℝ,(deriv g p.1*η p.2-a*g p.1*deriv η p.2)*V (C p))=
      (∫ p:ℝ×ℝ,deriv g p.1*η p.2*V (C p))-a*(∫ p:ℝ×ℝ,g p.1*deriv η p.2*V (C p)):=by
      rw [←integral_const_mul,←integral_sub hIntD (hIntV.const_mul a)]
      exact integral_congr_ae (ae_of_all _ fun p=>by ring)
    rw [hEq] at H0
    linarith
  change (∫ p:ℝ×ℝ,g p.1*η p.2*(P 0 (C p)+a*P 1 (C p)))=_
  have hEq:(∫ p:ℝ×ℝ,g p.1*η p.2*(P 0 (C p)+a*P 1 (C p)))=
      (∫ p:ℝ×ℝ,g p.1*η p.2*P 0 (C p))+a*(∫ p:ℝ×ℝ,g p.1*η p.2*P 1 (C p)):=by
    rw [←integral_const_mul,←integral_add (hIntP 0) ((hIntP 1).const_mul a)]
    exact integral_congr_ae (ae_of_all _ fun p=>by ring)
  rw [hEq,H0',H1]
  ring
#print axioms strip_weak_pairings
end RobinFull
