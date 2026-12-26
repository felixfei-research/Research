import LondonActualManyFullNeutralC6
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 25000
set_option linter.unusedSectionVars false

/-- The real-space C6 parameter budget becomes unconditional at large
minimum separation, with any prescribed additive error in the C6
coefficient and a positive retained fraction of the local free form.
The choice of accuracy is made before the local gap and blob constant
are known, so it applies to the actual existential local estimates. -/
theorem actual_london_C6_uniform_budget {C6 δ:ℝ}(hC6:0≤C6)(hδ:0<δ):
    ∃ε α θ:ℝ,0<ε ∧ 1/2≤α ∧ 0<θ ∧ θ<1 ∧
      ∀g:ℝ,0<g→∀C A:ℝ,0≤C→0≤A→∃R₀:ℝ,1<R₀ ∧ ∀R:ℝ,R₀≤R→
      let κ:=12*C*A^2/R^2
      let η:=42*C*A^2/(g*R^2)
      let M:=165888*A^3
      let r:=768*M*R^(-7/2:ℝ)
      (1+((κ+r)/(2*g))^2)*α≤1-η-7*r/g-θ ∧
      ((1+ε)*(C6+ε)+(1+ε⁻¹)*M^2/(2*g*R))/α≤C6+δ:=by
  let ε:=min (1/4:ℝ) (δ/(8*(C6+1)))
  let α:=1-ε
  let θ:=ε/2
  have hε:0<ε:=lt_min (by norm_num) (by positivity)
  have hε4:ε≤1/4:=min_le_left _ _
  have hα:0<α:=by unfold α;linarith only [hε4]
  have hεD:8*ε*(C6+1)≤δ:=by
    have H:=min_le_right (1/4:ℝ) (δ/(8*(C6+1)))
    change ε≤δ/(8*(C6+1)) at H
    have H':ε*(8*(C6+1))≤δ:=(le_div_iff₀ (by positivity)).mp H
    nlinarith only [H']
  have hLim:((1+ε)*(C6+ε))/α<C6+δ:=by
    apply (div_lt_iff₀ hα).2
    have h1:ε*(2*C6+1+ε)≤2*ε*(C6+1):=by
      have H:=mul_nonneg hε.le (show 0≤1-ε by linarith only [hε4])
      nlinarith only [H]
    have h2:δ*ε≤δ/4:=by
      have H:=mul_le_mul_of_nonneg_left hε4 hδ.le
      nlinarith only [H]
    have h3:0≤ε*(C6+1):=by positivity
    unfold α
    nlinarith only [h1,h2,hεD,hδ,h3]
  refine ⟨ε,α,θ,hε,(by unfold α;linarith only [hε4]),(by unfold θ;positivity),(by unfold θ;linarith only [hε4]),?_⟩
  intro g hg C A hC hA
  let M:=165888*A^3
  let κ:=fun R:ℝ=>12*C*A^2/R^2
  let η:=fun R:ℝ=>42*C*A^2/(g*R^2)
  let r:=fun R:ℝ=>768*M*R^(-7/2:ℝ)
  let L:=fun R:ℝ=>(1+((κ R+r R)/(2*g))^2)*α
  let U:=fun R:ℝ=>1-η R-7*r R/g-θ
  let K:=fun R:ℝ=>((1+ε)*(C6+ε)+(1+ε⁻¹)*M^2/(2*g*R))/α
  have hP:Tendsto (fun R:ℝ=>R^2) atTop atTop:=tendsto_pow_atTop (by norm_num:2≠0)
  have hInv:Tendsto (fun R:ℝ=>(R^2)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hP
  have hκ:Tendsto κ atTop (𝓝 0):=by simpa [κ,div_eq_mul_inv] using hInv.const_mul (12*C*A^2)
  have hη:Tendsto η atTop (𝓝 0):=by
    have H:=hInv.const_mul (42*C*A^2/g)
    have HE:η=fun R:ℝ=>(42*C*A^2/g)*(R^2)⁻¹:=by funext R;unfold η;rw [div_eq_mul_inv,mul_inv_rev,div_eq_mul_inv];ring
    rw [HE]
    simpa using H
  have hr:Tendsto r atTop (𝓝 0):=by
    have H:Tendsto (fun R:ℝ=>R^(-7/2:ℝ)) atTop (𝓝 0):=by
      convert _root_.tendsto_rpow_neg_atTop (show 0<(7/2:ℝ) by norm_num) using 1 <;> norm_num
    simpa [r] using H.const_mul (768*M)
  have hL:Tendsto L atTop (𝓝 α):=by
    have H:=((tendsto_const_nhds.add (((hκ.add hr).div_const (2*g)).pow 2)).mul_const α : Tendsto L atTop _)
    simpa [zero_div] using H
  have hU:Tendsto U atTop (𝓝 (1-θ)):=by
    have H:=(((tendsto_const_nhds.sub hη).sub ((hr.const_mul 7).div_const g)).sub tendsto_const_nhds : Tendsto U atTop _)
    simpa [zero_div] using H
  have hαU:α<1-θ:=by unfold α θ;linarith only [hε]
  have hBudget:∀ᶠR:ℝ in atTop,L R<U R:=hL.eventually_lt hU hαU
  have hRem:Tendsto (fun R:ℝ=>(1+ε⁻¹)*M^2/(2*g*R)) atTop (𝓝 0):=by
    have H:=tendsto_inv_atTop_zero.const_mul ((1+ε⁻¹)*M^2/(2*g))
    have HE:(fun R:ℝ=>(1+ε⁻¹)*M^2/(2*g*R))=(fun R:ℝ=>((1+ε⁻¹)*M^2/(2*g))*R⁻¹):=by
      funext R;rw [div_eq_mul_inv,mul_inv_rev,div_eq_mul_inv];ring
    rw [HE];simpa using H
  have hK:Tendsto K atTop (𝓝 (((1+ε)*(C6+ε))/α)):=by
    have H:=((tendsto_const_nhds.add hRem).div_const α : Tendsto K atTop _)
    simpa using H
  have hCoeff:∀ᶠR:ℝ in atTop,K R<C6+δ:=hK.eventually (gt_mem_nhds hLim)
  have hEv:∀ᶠR:ℝ in atTop,L R<U R ∧ K R<C6+δ:=hBudget.and hCoeff
  obtain ⟨R₁,hR₁⟩:=eventually_atTop.1 hEv
  refine ⟨max 2 R₁,(by linarith only [le_max_left (2:ℝ) R₁]),?_⟩
  intro R hR κ' η' M' r'
  exact ⟨(hR₁ R ((le_max_right _ _).trans hR)).1.le,(hR₁ R ((le_max_right _ _).trans hR)).2.le⟩

#print axioms actual_london_C6_uniform_budget
end
end LondonLower
