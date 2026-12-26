import LondonActualManyProductCore
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 20000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]

/-- A nonnegative normalized smooth compact mollifier in an arbitrary
positive site radius, normalized using the actual Haar integral. -/
theorem actual_london_local_small_bump {r:ℝ}(hr:0<r):
    ∃ψ:E→ℝ,ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ Integrable ψ μ ∧
      (∫z,ψ z ∂μ)=1 ∧ (∀z,0≤ψ z) ∧ ∀z,r≤‖z‖→ψ z=0:=by
  let F:=fun z:E=>Real.smoothTransition (1-‖z‖^2/r^2)
  have hF:ContDiff ℝ 1 F:=Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))
  have hF0(z:E):0≤F z:=Real.smoothTransition.nonneg _
  have hFS(z:E)(hz:r≤‖z‖):F z=0:=by
    apply Real.smoothTransition.zero_of_nonpos
    have H:r^2≤‖z‖^2:=pow_le_pow_left₀ hr.le hz 2
    have hD:1≤‖z‖^2/r^2:=(le_div_iff₀ (by positivity)).2 (by simpa using H)
    linarith only [hD]
  have hFcomp:HasCompactSupport F:=HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) r)
    (fun x hx=>by
      rw [mem_closedBall,dist_zero_right]
      by_contra h
      exact hx (hFS x (le_of_not_ge h)))
  have hFI:Integrable F μ:=hF.continuous.integrable_of_hasCompactSupport hFcomp
  let m:=∫z:E,F z ∂μ
  have hm:0<m:=by
    apply integral_pos_of_integrable_nonneg_nonzero hF.continuous hFI hF0 (x:=0)
    simp [F,Real.smoothTransition.one_of_one_le]
  let ψ:=fun z:E=>m⁻¹*F z
  refine ⟨ψ,contDiff_const.mul hF,hFcomp.comp_left (g:=fun t:ℝ=>m⁻¹*t) (by simp),hFI.const_mul _,?_,
    fun z=>mul_nonneg (inv_nonneg.mpr hm.le) (hF0 z),?_⟩
  · unfold ψ;rw [integral_const_mul];exact inv_mul_cancel₀ hm.ne'
  · intro z hz;simp [ψ,hFS z hz]

/-- Actual product approximate identity: normalized on the product Haar
space, positive, uniformly localized, and explicitly a product of
single-coordinate smooth bumps. -/
theorem actual_london_many_product_mollifier {r:ℝ}(hr:0<r):
    ∃ψ:E→ℝ,ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ (∀z,r≤‖z‖→ψ z=0) ∧
      let φ:=londonManyProductWave (fun _:S=>ψ)
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀y,0≤φ y) ∧
      (∫y,φ y ∂londonManyMeasure μ S)=1 ∧ (∀y:S→E,2*r≤‖y‖→φ y=0):=by
  obtain ⟨ψ,hC,hS,hI,hM,hP,hR⟩:=actual_london_local_small_bump μ hr
  refine ⟨ψ,hC,hS,hR,london_many_product_contDiff _ (fun _=>hC),london_many_product_compact _ (fun _=>hS),?_ ,?_ ,?_⟩
  · intro y
    exact Finset.prod_nonneg (fun i _=>hP (y i))
  · unfold londonManyProductWave
    rw [(actual_london_integrable_site_product μ (fun _:S=>ψ) (fun _=>hI)).2]
    simp [hM]
  · intro y hy
    obtain ⟨i,hi⟩:∃i:S,r≤‖y i‖:=by
      by_contra h
      push_neg at h
      have H:‖y‖≤r:=(pi_norm_le_iff_of_nonneg hr.le).2 (fun i=>(h i).le)
      linarith only [H,hy,hr]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hR _ hi)

#print axioms actual_london_many_product_mollifier
end
end LondonLower
