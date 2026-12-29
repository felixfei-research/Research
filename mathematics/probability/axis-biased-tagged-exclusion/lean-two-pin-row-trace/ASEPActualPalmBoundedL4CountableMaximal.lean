import ASEPActualPalmL4PastFourthMonotone
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmBoundedL4FiniteTimeMaximal {Ω ι:Type*} [LinearOrder ι] {m:MeasurableSpace Ω}
    (μ:@Measure Ω m) [IsFiniteMeasure μ] (ms:ι→MeasurableSpace Ω) (hms:Monotone ms) (hle:∀t,ms t≤m)
    (f:ι→Ω→ℝ) (F:Ω→ℝ) (hF:@StronglyMeasurable Ω ℝ _ m F) (C:ℝ) (hC:0≤C)
    (hBound:∀t,∀ᵐa ∂μ,|f t a|≤C∧|F a|≤C) (hFB:∀ᵐa ∂μ,|F a|≤C)
    (hAd:∀t,@StronglyMeasurable Ω ℝ _ (ms t) (f t))
    (hM:∀t B,@MeasurableSet Ω (ms t) B→∫a in B,F a-f t a ∂μ=0)
    (ε:ℝ) (hε:0<ε) (S:Finset ι):
    ε^4*μ.real (actualPalmFiniteTimeHitEvent f ε S)≤∫a,F a^4 ∂μ:=by
  letI:MeasurableSpace Ω:=m
  let H:=actualPalmFiniteTimeHitEvent f ε
  have hF4:Integrable (fun a=>F a^4) μ:=by
    apply Integrable.of_bound (hF.pow 4).aestronglyMeasurable (C^4)
    filter_upwards [hFB] with a ha
    simp only [Real.norm_eq_abs,Pi.pow_apply,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ha _
  have hI (t:ι):Integrable (fun a=>(f t a)^4) μ:=by
    apply Integrable.of_bound (((hAd t).mono (hle t)).pow 4).aestronglyMeasurable (C^4)
    filter_upwards [hBound t] with a ha
    simp only [Real.norm_eq_abs,Pi.pow_apply,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ha.1 _
  have hK:∀S,ε^4*μ.real (H S)≤∫a in H S,F a^4 ∂μ:=by
    intro S
    induction S using Finset.induction_on_max with
    | h0=>simp [H,actualPalmFiniteTimeHitEvent]
    | step t S ht ih=>
      let B:={a | ε < |f t a|}\H S
      have hE:@MeasurableSet Ω (ms t) {a | ε < |f t a|}:=by
        letI:MeasurableSpace Ω:=ms t
        exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hAd t).measurable)
      have hH:@MeasurableSet Ω (ms t) (H S):=actualPalmFiniteTimeHitMeasurable f ε S (fun s hs=>(hAd s).measurable.mono (hms (ht s hs).le) le_rfl)
      have hB:@MeasurableSet Ω (ms t) B:=hE.diff hH
      have hB':MeasurableSet B:=hle t _ hB
      have hB2:ε^4*μ.real B≤∫a in B,(f t a)^4 ∂μ:=by
        have h :=setIntegral_mono_on (μ:=μ) (s:=B) (f:=fun _=>ε^4) (g:=fun a=>(f t a)^4)
          (integrable_const _).integrableOn (hI t).integrableOn hB'
          (fun a ha=>by
            have hab:ε < |f t a|:=ha.1
            have Hs:ε^4 < |f t a|^4:=pow_lt_pow_left₀ hab hε.le (by norm_num)
            have he:|f t a|^4=(f t a)^4:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
            rw [he] at Hs
            exact Hs.le)
        rw [setIntegral_const,smul_eq_mul,mul_comm] at h
        exact h
      have hB3:=actualPalmBoundedFourthPastMonotone (hle t) μ (f t) F (hAd t) hF C hC (hBound t) (hM t) B hB
      have hU:H (insert t S)=H S∪B:=by
        unfold H
        rw [actualPalmFiniteTimeHitEventInsert]
        ext a
        change (a∈H S ∨ ε < |f t a|)↔(a∈H S ∨ (ε < |f t a|∧a∉H S))
        tauto
      rw [hU,measureReal_union Set.disjoint_sdiff_right hB',setIntegral_union Set.disjoint_sdiff_right hB' hF4.integrableOn hF4.integrableOn,mul_add]
      exact add_le_add ih (hB2.trans hB3)
  apply (hK S).trans
  have Hle:(∫a in H S,F a^4 ∂μ)≤∫a in (univ:Set Ω),F a^4 ∂μ:=setIntegral_mono_set hF4.integrableOn (Eventually.of_forall fun _=>by positivity) (Eventually.of_forall fun (a:Ω) (_:a∈H S)=>show a∈(univ:Set Ω) from Set.mem_univ a)
  simpa only [Measure.restrict_univ] using Hle

theorem actualPalmBoundedL4CountableTimeMaximal {Ω ι:Type*} [LinearOrder ι] {m:MeasurableSpace Ω}
    (μ:@Measure Ω m) [IsFiniteMeasure μ] (ms:ι→MeasurableSpace Ω) (hms:Monotone ms) (hle:∀t,ms t≤m)
    (f:ι→Ω→ℝ) (F:Ω→ℝ) (hF:@StronglyMeasurable Ω ℝ _ m F) (C:ℝ) (hC:0≤C)
    (hBound:∀t,∀ᵐa ∂μ,|f t a|≤C∧|F a|≤C) (hFB:∀ᵐa ∂μ,|F a|≤C)
    (hAd:∀t,@StronglyMeasurable Ω ℝ _ (ms t) (f t))
    (hM:∀t B,@MeasurableSet Ω (ms t) B→∫a in B,F a-f t a ∂μ=0)
    (ε:ℝ) (hε:0<ε) (times:ℕ→ι):
    μ {a | ∃n:ℕ, ε < |f (times n) a|}≤ENNReal.ofReal ((∫a,F a^4 ∂μ)/ε^4):=by
  let H:=fun n:ℕ=>actualPalmFiniteTimeHitEvent f ε ((range n).image times)
  have hm:Monotone H:=by
    intro n l hnl a ha
    obtain ⟨t,ht,hf⟩:=ha
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp ht
    exact ⟨times k,Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hnl),rfl⟩,hf⟩
  have he:{a | ∃n:ℕ,ε < |f (times n) a|}=⋃n,H n:=by
    ext a
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨n+1,times n,Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self n),rfl⟩,hn⟩
    · rintro ⟨n,t,ht,ha⟩
      obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp ht
      exact ⟨k,ha⟩
  rw [he,hm.measure_iUnion]
  apply iSup_le
  intro n
  have Hn:=actualPalmBoundedL4FiniteTimeMaximal μ ms hms hle f F hF C hC hBound hFB hAd hM ε hε ((range n).image times)
  change ε^4*μ.real (H n)≤_ at Hn
  have hr:μ.real (H n)≤(∫a,F a^4 ∂μ)/ε^4:=(le_div_iff₀ (pow_pos hε 4)).mpr (by linarith)
  have hr':ENNReal.ofReal (μ.real (H n))≤ENNReal.ofReal ((∫a,F a^4 ∂μ)/ε^4):=ENNReal.ofReal_le_ofReal hr
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] at hr'


#print axioms actualPalmBoundedL4FiniteTimeMaximal
#print axioms actualPalmBoundedL4CountableTimeMaximal
end
end ASEPTwoPin
