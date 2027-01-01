import RobinLocalizedIntervalExtraction
import RobinLocalizedPotentialContinuous
import RobinLocalizedRoofLimit
import RobinAffineRoofLimit
import RobinStripLimitData
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 2900000
theorem strip_geometry_extract (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (hν:Tendsto (fun n=>(alignedLocalizationRadius (K n) (β n))^2*alignedThreshold (K n) (β n)) atTop atTop):
    ∃ (φ:ℕ→ℕ) (J:Set ℝ) (a b:ℝ) (q:ℝ→ℝ),StrictMono φ ∧ IsOpen J ∧ Convex ℝ J ∧ Ioo (-1/4:ℝ) (1/4)⊆J ∧
      Measurable q ∧ ContinuousOn q J ∧
      (∀ l t,l∈J→t∈J→∀ᶠ n in atTop,∀ x∈Icc l t,localizedAxial (K (φ n)) (β (φ n)) (hβ (φ n)) x∈Ioo (0:ℝ) 1) ∧
      (∀ l t,l∈J→t∈J→TendstoUniformlyOn (fun n=>localizedPotential (K (φ n)) (β (φ n)) (hβ (φ n))) q atTop (Icc l t)) ∧
      (∀ l t,l∈J→t∈J→TendstoUniformlyOn (fun n=>localizedRoof (K (φ n)) (β (φ n)) (hβ (φ n))) (fun x=>a*x+b+1) atTop (Icc l t)) ∧
      (∀ l t,l∈J→t∈J→TendstoUniformlyOn (fun n=>localizedFloor (K (φ n)) (β (φ n)) (hβ (φ n))) (fun x=>a*x+b) atTop (Icc l t)) ∧
      (∀ x∉closure J,∀ A:ℝ,∃ δ>0,∀ᶠ n in atTop,Disjoint (ball x δ) (localizedSublevel (K (φ n)) (β (φ n)) (hβ (φ n)) A)) := by
  obtain ⟨ψ,J,hψ,hJ,hConv,hCore,hS,hOut⟩:=localized_interval_extraction K β hβ
  obtain ⟨χ,Q,R,F,hχ,hU⟩:=localized_local_compact (K∘ψ) (β∘ψ) (fun n=>hβ (ψ n)) J hJ hConv hS
  let φ:=ψ∘χ
  have hφ:=hψ.comp hχ
  have hS' (l t:ℝ) (hl:l∈J) (ht:t∈J):∃ A:ℝ,4≤A ∧ ∀ᶠ n in atTop,Icc l t⊆localizedSublevel (K (φ n)) (β (φ n)) (hβ (φ n)) A:=by
    obtain ⟨A,hA,H⟩:=hS l t hl ht
    exact ⟨A,hA,hχ.tendsto_atTop.eventually H⟩
  have hPointR (x:ℝ) (hx:x∈J):Tendsto (fun n=>localizedRoof (K (φ n)) (β (φ n)) (hβ (φ n)) x) atTop (𝓝 (R x)):=(hU x x hx hx).2.1.tendsto_at (by simp)
  have hPointF (x:ℝ) (hx:x∈J):Tendsto (fun n=>localizedFloor (K (φ n)) (β (φ n)) (hβ (φ n)) x) atTop (𝓝 (F x)):=(hU x x hx hx).2.2.tendsto_at (by simp)
  have H:=localized_roof_floor_limit (K∘φ) (β∘φ) (fun n=>hβ (φ n)) J hConv hS' R F hPointR hPointF (hν.comp hφ.tendsto_atTop)
  obtain ⟨a,b,hA⟩:=strip_limit_affine J R F H.1 H.2.1 H.2.2.1 hCore
  have hQc:=localized_limit_potential_continuous (K∘φ) (β∘φ) (fun n=>hβ (φ n)) J hJ hConv Q hS' (fun l t hl ht=>(hU l t hl ht).1)
  let q:=J.indicator Q
  have hq:ContinuousOn q J:=hQc.congr (fun x hx=>indicator_of_mem hx _)
  have hqm:Measurable q:=by
    intro U hU'
    let Qs:=J.restrict Q
    have hQs:Measurable Qs:=(continuousOn_iff_continuous_restrict.mp hQc).measurable
    have H:MeasurableSet ((Subtype.val : J→ℝ) '' (Qs ⁻¹' U)):=hJ.measurableSet.subtype_image (hQs hU')
    have HE:(Subtype.val : J→ℝ) '' (Qs ⁻¹' U)=J∩Q ⁻¹' U:=by ext x;simp [Qs,Set.restrict,and_comm]
    rw [HE] at H
    by_cases h0:(0:ℝ)∈U
    · have HE:q ⁻¹' U=(J∩Q ⁻¹' U)∪Jᶜ:=by ext x;by_cases hx:x∈J <;> simp [q,hx,h0]
      rw [HE];exact H.union hJ.measurableSet.compl
    · have HE:q ⁻¹' U=J∩Q ⁻¹' U:=by ext x;by_cases hx:x∈J <;> simp [q,hx,h0]
      rwa [HE]
  refine ⟨φ,J,a,b,q,hφ,hJ,hConv,hCore,hqm,hq,?_,?_,?_,?_,?_⟩
  · intro l t hl ht
    obtain ⟨A,hA,H⟩:=hS' l t hl ht
    exact H.mono fun n hn x hx=>(hn hx).1
  · intro l t hl ht
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hU l t hl ht).1 ε hε] with n hn x hx
    have hxJ:=hConv.ordConnected.out hl ht hx
    simpa [q,hxJ] using hn x hx
  · intro l t hl ht
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hU l t hl ht).2.1 ε hε] with n hn x hx
    rw [←(hA x (hConv.ordConnected.out hl ht hx)).2]
    exact hn x hx
  · intro l t hl ht
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hU l t hl ht).2.2 ε hε] with n hn x hx
    rw [←(hA x (hConv.ordConnected.out hl ht hx)).1]
    exact hn x hx
  · intro x hx A
    obtain ⟨δ,hδ,H⟩:=hOut x hx A
    exact ⟨δ,hδ,hχ.tendsto_atTop.eventually H⟩
#print axioms strip_geometry_extract
end RobinFull
