import LondonActualCorrelatedOneBodyLedger
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I]

lemma london_pair_smooth_slopes (ψ:E→E→ℝ)(hψ:ContDiff ℝ 1 (fun p:E×E=>ψ p.1 p.2))(v:E):
    (fun p:E×E=>londonPairSlopeL ψ p.1 p.2 v)= (fun p=>fderiv ℝ (fun p:E×E=>ψ p.1 p.2) p (v,0)) ∧
    (fun p:E×E=>londonPairSlopeR ψ p.1 p.2 v)= (fun p=>fderiv ℝ (fun p:E×E=>ψ p.1 p.2) p (0,v)):=by
  constructor
  · funext p
    have hL:=((actual_london_affine_deriv p.1 v 0).prod (hasDerivAt_const (0:ℝ) p.2))
    have hD:HasFDerivAt (fun p:E×E=>ψ p.1 p.2) (fderiv ℝ (fun p:E×E=>ψ p.1 p.2) p) (p.1+(0:ℝ)•v,p.2):=by
      simpa using ((hψ.differentiable (by norm_num)) p).hasFDerivAt
    exact (hD.comp_hasDerivAt 0 hL).deriv
  · funext p
    have hR:=((hasDerivAt_const (0:ℝ) p.1).prod (actual_london_affine_deriv p.2 v 0))
    have hD:HasFDerivAt (fun p:E×E=>ψ p.1 p.2) (fderiv ℝ (fun p:E×E=>ψ p.1 p.2) p) (p.1,p.2+(0:ℝ)•v):=by
      simpa using ((hψ.differentiable (by norm_num)) p).hasFDerivAt
    exact (hD.comp_hasDerivAt 0 hR).deriv

lemma london_pair_smooth_slopes_continuous (ψ:E→E→ℝ)(hψ:ContDiff ℝ 1 (fun p:E×E=>ψ p.1 p.2))(v:E):
    Continuous (fun p:E×E=>londonPairSlopeL ψ p.1 p.2 v) ∧ Continuous (fun p:E×E=>londonPairSlopeR ψ p.1 p.2 v):=by
  have H:=london_pair_smooth_slopes ψ hψ v
  rw [H.1,H.2]
  exact ⟨(hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const,(hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const⟩

lemma london_pair_slopes_zero_outside (ψ:E→E→ℝ)(L:ℝ)
    (hL:∀x z:E,L≤‖x‖→ψ x z=0)(hR:∀x z:E,L≤‖z‖→ψ x z=0)
    (x z v:E)(h: L<‖x‖∨L<‖z‖):
    londonPairSlopeL ψ x z v=0 ∧ londonPairSlopeR ψ x z v=0:=by
  have hN(u:E)(hu:L<‖u‖):∀ᶠt:ℝ in 𝓝 0,L<‖u+t•v‖:=by
    apply ContinuousAt.eventually_lt continuousAt_const (show ContinuousAt (fun t:ℝ=>‖u+t•v‖) 0 by fun_prop)
    simpa using hu
  rcases h with h|h
  · constructor
    · unfold londonPairSlopeL
      have he:(fun t:ℝ=>ψ (x+t•v) z)=ᶠ[𝓝 0]fun _:ℝ=>0:= (hN x h).mono (fun t ht=>hL _ _ ht.le)
      rw [he.deriv_eq,deriv_const]
    · unfold londonPairSlopeR
      simp [hL x _ h.le]
  · constructor
    · unfold londonPairSlopeL
      simp [hR _ z h.le]
    · unfold londonPairSlopeR
      have he:(fun t:ℝ=>ψ x (z+t•v))=ᶠ[𝓝 0]fun _:ℝ=>0:= (hN z h).mono (fun t ht=>hR _ _ ht.le)
      rw [he.deriv_eq,deriv_const]

/-- Real smooth compact odd-pair core functions, before the parity
restriction, have genuine square integrable physical directional
slopes. Their singular nuclear potential terms are separately
absolutely integrable, not just their algebraic difference. -/
theorem actual_london_smooth_compact_pair_form_domain (hDim:Module.finrank ℝ E=3)
    (ψ:E→E→ℝ)(hψ:ContDiff ℝ 1 (fun p:E×E=>ψ p.1 p.2))
    {L:ℝ}(hL:0≤L)
    (hSuppL:∀x z:E,L≤‖x‖→ψ x z=0)(hSuppR:∀x z:E,L≤‖z‖→ψ x z=0)
    (b:I→E):
    MemLp (fun p:E×E=>ψ p.1 p.2) 2 (μ.prod μ) ∧
    (∀j:I,MemLp (fun p:E×E=>londonPairSlopeL ψ p.1 p.2 (b j)) 2 (μ.prod μ) ∧
       MemLp (fun p:E×E=>londonPairSlopeR ψ p.1 p.2 (b j)) 2 (μ.prod μ)) ∧
    Integrable (fun p:E×E=>|1-2*‖p.1‖⁻¹| *(ψ p.1 p.2)^2) (μ.prod μ) ∧
    Integrable (fun p:E×E=>|1-2*‖p.2‖⁻¹| *(ψ p.1 p.2)^2) (μ.prod μ) ∧
    Integrable (fun p:E×E=>londonPairLeftDensity b ψ p.1 p.2) (μ.prod μ) ∧
    Integrable (fun p:E×E=>londonPairRightDensity b ψ p.1 p.2) (μ.prod μ):=by
  let T:=closedBall (0:E) L
  let U:=T ×ˢ T
  have hU:IsCompact U:=(isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hOutside(p:E×E)(hp:p∉U):L<‖p.1‖∨L<‖p.2‖:=by
    simpa only [U,T,mem_prod,mem_closedBall,dist_zero_right,not_and_or,not_le] using hp
  have hFc:Continuous (fun p:E×E=>ψ p.1 p.2):=hψ.continuous
  have hFS:HasCompactSupport (fun p:E×E=>ψ p.1 p.2):=HasCompactSupport.intro hU (by
    intro p hp
    rcases hOutside p hp with h|h
    · exact hSuppL _ _ h.le
    · exact hSuppR _ _ h.le)
  have hF:MemLp (fun p:E×E=>ψ p.1 p.2) 2 (μ.prod μ):=
    (memLp_two_iff_integrable_sq hFc.aestronglyMeasurable).2 ((hFc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.intro hU (by intro p hp; rcases hOutside p hp with h|h; simp [hSuppL _ _ h.le]; simp [hSuppR _ _ h.le])))
  have hSlope:∀j:I,MemLp (fun p:E×E=>londonPairSlopeL ψ p.1 p.2 (b j)) 2 (μ.prod μ) ∧
      MemLp (fun p:E×E=>londonPairSlopeR ψ p.1 p.2 (b j)) 2 (μ.prod μ):=by
    intro j
    obtain ⟨hLc,hRc⟩:=london_pair_smooth_slopes_continuous ψ hψ (b j)
    have hLS:HasCompactSupport (fun p:E×E=>londonPairSlopeL ψ p.1 p.2 (b j)):=
      HasCompactSupport.intro hU (fun p hp=>(london_pair_slopes_zero_outside ψ L hSuppL hSuppR p.1 p.2 (b j) (hOutside p hp)).1)
    have hRS:HasCompactSupport (fun p:E×E=>londonPairSlopeR ψ p.1 p.2 (b j)):=
      HasCompactSupport.intro hU (fun p hp=>(london_pair_slopes_zero_outside ψ L hSuppL hSuppR p.1 p.2 (b j) (hOutside p hp)).2)
    exact ⟨(memLp_two_iff_integrable_sq hLc.aestronglyMeasurable).2 ((hLc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.intro hU (by intro p hp; simp [(london_pair_slopes_zero_outside ψ L hSuppL hSuppR p.1 p.2 (b j) (hOutside p hp)).1]))),
      (memLp_two_iff_integrable_sq hRc.aestronglyMeasurable).2 ((hRc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.intro hU (by intro p hp; simp [(london_pair_slopes_zero_outside ψ L hSuppL hSuppR p.1 p.2 (b j) (hOutside p hp)).2])))⟩
  obtain ⟨B0,hB0⟩:=hU.exists_bound_of_continuousOn hFc.continuousOn
  let B:=max 0 B0
  have hB:0≤B:=le_max_left _ _
  let A:=T.indicator (fun _=>(1:ℝ))
  let C:=T.indicator (fun x:E=>1+2*‖x‖⁻¹)
  have hAi:Integrable A μ:=(integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne (by simp))
  have hCi:Integrable C μ:=by
    have H:=actual_london_coulomb_ball_integrable μ hDim L
    have H':Integrable (T.indicator (fun x:E=>‖x‖⁻¹)) μ:=by
      have heq:londonCoulombKernel (0:E)=(fun x:E=>‖x‖⁻¹):=by funext x; simp [londonCoulombKernel]
      rw [heq] at H
      exact H
    have H2:=hAi.add (H'.const_mul 2)
    convert H2 using 1
    funext x
    by_cases hx:x∈T <;> simp [A,C,Pi.add_apply,hx]
  have hA0:∀x:E,0≤A x:=by intro x; by_cases hx:x∈T <;> simp [A,hx]
  have hC0:∀x:E,0≤C x:=by intro x; by_cases hx:x∈T <;> simp [C,hx] <;> positivity
  have hψB:∀p:E×E,p∈U→(ψ p.1 p.2)^2≤B^2:=by
    intro p hp
    have H:|ψ p.1 p.2|≤B:=(hB0 p hp).trans (le_max_right _ _)
    rw [←sq_abs (ψ p.1 p.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) H _
  have hAbs(x:E):|1-2*‖x‖⁻¹|≤1+2*‖x‖⁻¹:=by
    have p:0≤‖x‖⁻¹:=by positivity
    rw [abs_le]; constructor <;> linarith
  have hVleft:Integrable (fun p:E×E=>|1-2*‖p.1‖⁻¹| *(ψ p.1 p.2)^2) (μ.prod μ):=by
    apply ((hCi.mul_prod hAi).const_mul (B^2)).mono'
    · have hMeas:Measurable (fun p:E×E=>|1-2*‖p.1‖⁻¹|):=by measurability
      exact hMeas.aestronglyMeasurable.mul (hF.integrable_sq.1)
    · apply Eventually.of_forall
      intro p
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
      by_cases hp:p∈U
      · have h1:p.1∈T:=hp.1
        have h2:p.2∈T:=hp.2
        change _≤B^2*(C p.1*A p.2)
        rw [show C p.1=1+2*‖p.1‖⁻¹ from indicator_of_mem h1 _,show A p.2=1 from indicator_of_mem h2 _,mul_one,mul_comm (B^2)]
        exact mul_le_mul (hAbs _) (hψB p hp) (sq_nonneg _) (by positivity)
      · rcases hOutside p hp with h|h
        · simp only [hSuppL _ _ h.le,zero_pow (by decide:2≠0),mul_zero]; exact mul_nonneg (sq_nonneg B) (mul_nonneg (hC0 _) (hA0 _))
        · simp only [hSuppR _ _ h.le,zero_pow (by decide:2≠0),mul_zero]; exact mul_nonneg (sq_nonneg B) (mul_nonneg (hC0 _) (hA0 _))
  have hVright:Integrable (fun p:E×E=>|1-2*‖p.2‖⁻¹| *(ψ p.1 p.2)^2) (μ.prod μ):=by
    apply ((hAi.mul_prod hCi).const_mul (B^2)).mono'
    · have hMeas:Measurable (fun p:E×E=>|1-2*‖p.2‖⁻¹|):=by measurability
      exact hMeas.aestronglyMeasurable.mul (hF.integrable_sq.1)
    · apply Eventually.of_forall
      intro p
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
      by_cases hp:p∈U
      · have h1:p.1∈T:=hp.1
        have h2:p.2∈T:=hp.2
        change _≤B^2*(A p.1*C p.2)
        rw [show C p.2=1+2*‖p.2‖⁻¹ from indicator_of_mem h2 _,show A p.1=1 from indicator_of_mem h1 _,one_mul,mul_comm (B^2)]
        exact mul_le_mul (hAbs _) (hψB p hp) (sq_nonneg _) (by positivity)
      · rcases hOutside p hp with h|h
        · simp only [hSuppL _ _ h.le,zero_pow (by decide:2≠0),mul_zero]; exact mul_nonneg (sq_nonneg B) (mul_nonneg (hA0 _) (hC0 _))
        · simp only [hSuppR _ _ h.le,zero_pow (by decide:2≠0),mul_zero]; exact mul_nonneg (sq_nonneg B) (mul_nonneg (hA0 _) (hC0 _))
  have hVL:Integrable (fun p:E×E=>(1-2*‖p.1‖⁻¹)*(ψ p.1 p.2)^2) (μ.prod μ):=by
    apply hVleft.mono'
    · have hMeas:Measurable (fun p:E×E=>(1-2*‖p.1‖⁻¹)):=by measurability
      exact hMeas.aestronglyMeasurable.mul hF.integrable_sq.1
    · apply Eventually.of_forall
      intro p
      rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)]
  have hVR:Integrable (fun p:E×E=>(1-2*‖p.2‖⁻¹)*(ψ p.1 p.2)^2) (μ.prod μ):=by
    apply hVright.mono'
    · have hMeas:Measurable (fun p:E×E=>(1-2*‖p.2‖⁻¹)):=by measurability
      exact hMeas.aestronglyMeasurable.mul hF.integrable_sq.1
    · apply Eventually.of_forall
      intro p
      rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨hF,hSlope,hVleft,hVright,?_,?_⟩
  · exact ((integrable_finset_sum Finset.univ (fun j _=>(hSlope j).1.integrable_sq)).add hVL).const_mul _
  · exact ((integrable_finset_sum Finset.univ (fun j _=>(hSlope j).2.integrable_sq)).add hVR).const_mul _

#print axioms actual_london_smooth_compact_pair_form_domain
end
end LondonLower
