import ASEPActualPalmMarkedDiscreteMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def actualPalmFiniteTimeHitEvent {Ω ι:Type*} (f:ι→Ω→ℝ) (ε:ℝ) (S:Finset ι):Set Ω:=
  {a | ∃s∈S,ε < |f s a|}

theorem actualPalmFiniteTimeHitEventInsert {Ω ι:Type*} [DecidableEq ι] (f:ι→Ω→ℝ) (ε:ℝ) (S:Finset ι) (t:ι):
    actualPalmFiniteTimeHitEvent f ε (insert t S)=actualPalmFiniteTimeHitEvent f ε S∪{a | ε < |f t a|}:=by
  ext a
  unfold actualPalmFiniteTimeHitEvent
  simp only [Set.mem_setOf_eq,Finset.mem_insert,Set.mem_union]
  constructor
  · rintro ⟨s,hs,ha⟩
    rcases hs with rfl|hs
    · exact Or.inr ha
    · exact Or.inl ⟨s,hs,ha⟩
  · rintro (⟨s,hs,ha⟩|ha)
    · exact ⟨s,Or.inr hs,ha⟩
    · exact ⟨t,Or.inl rfl,ha⟩

theorem actualPalmFiniteTimeHitMeasurable {Ω ι:Type*} [DecidableEq ι] {m:MeasurableSpace Ω}
    (f:ι→Ω→ℝ) (ε:ℝ) (S:Finset ι) (hF:∀s∈S,@Measurable Ω ℝ m _ (f s)):
    @MeasurableSet Ω m (actualPalmFiniteTimeHitEvent f ε S):=by
  letI:MeasurableSpace Ω:=m
  induction S using Finset.induction_on with
  |empty=>simp [actualPalmFiniteTimeHitEvent]
  |insert t S ht ih=>
    rw [actualPalmFiniteTimeHitEventInsert]
    exact (ih (fun s hs=>hF s (Finset.mem_insert_of_mem hs))).union
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hF t (Finset.mem_insert_self _ _))))

theorem actualPalmL2FiniteTimeMaximal {Ω ι:Type*} [LinearOrder ι] {m:MeasurableSpace Ω}
    (μ:@Measure Ω m) [IsFiniteMeasure μ] (ms:ι→MeasurableSpace Ω) (hms:Monotone ms) (hle:∀t,ms t≤m)
    (f:ι→Ω→ℝ) (F:Ω→ℝ) (hf:∀t,MemLp (f t) 2 μ) (hF:MemLp F 2 μ)
    (hAd:∀t,@StronglyMeasurable Ω ℝ _ (ms t) (f t))
    (hM:∀t B,@MeasurableSet Ω (ms t) B→∫a in B,F a-f t a ∂μ=0)
    (ε:ℝ) (hε:0<ε) (S:Finset ι):
    ε^2*μ.real (actualPalmFiniteTimeHitEvent f ε S)≤∫a,F a^2 ∂μ:=by
  letI:MeasurableSpace Ω:=m
  let H:=actualPalmFiniteTimeHitEvent f ε
  have hF2:Integrable (fun a=>F a^2) μ:=(memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  have hK:∀S,ε^2*μ.real (H S)≤∫a in H S,F a^2 ∂μ:=by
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
      have hB2:ε^2*μ.real B≤∫a in B,(f t a)^2 ∂μ:=by
        have h :=setIntegral_mono_on (μ:=μ) (s:=B) (f:=fun _=>ε^2) (g:=fun a=>(f t a)^2)
          (integrable_const _).integrableOn ((memLp_two_iff_integrable_sq (hf t).aestronglyMeasurable).mp (hf t)).integrableOn hB'
          (fun a ha=>by
            have hab:ε < |f t a|:=ha.1
            have Hs:ε^2 < |f t a|^2:=(sq_lt_sq₀ hε.le (abs_nonneg _)).mpr hab
            rw [sq_abs] at Hs;exact Hs.le)
        rw [setIntegral_const,smul_eq_mul,mul_comm] at h
        exact h
      have hB3:=actualPalmL2PastSquareMonotone (hle t) μ (f t) F (hf t) hF (hAd t) (hM t) B hB
      have hU:H (insert t S)=H S∪B:=by
        unfold H
        rw [actualPalmFiniteTimeHitEventInsert]
        ext a
        change (a∈H S ∨ ε < |f t a|)↔(a∈H S ∨ (ε < |f t a|∧a∉H S))
        tauto
      rw [hU,measureReal_union Set.disjoint_sdiff_right hB',setIntegral_union Set.disjoint_sdiff_right hB' hF2.integrableOn hF2.integrableOn,mul_add]
      exact add_le_add ih (hB2.trans hB3)
  apply (hK S).trans
  have Hle:(∫a in H S,F a^2 ∂μ)≤∫a in (univ:Set Ω),F a^2 ∂μ:=setIntegral_mono_set hF2.integrableOn (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall fun (a:Ω) (_:a∈H S)=>show a∈(univ:Set Ω) from Set.mem_univ a)
  simpa only [Measure.restrict_univ] using Hle

theorem actualPalmL2CountableTimeMaximal {Ω ι:Type*} [LinearOrder ι] {m:MeasurableSpace Ω}
    (μ:@Measure Ω m) [IsFiniteMeasure μ] (ms:ι→MeasurableSpace Ω) (hms:Monotone ms) (hle:∀t,ms t≤m)
    (f:ι→Ω→ℝ) (F:Ω→ℝ) (hf:∀t,MemLp (f t) 2 μ) (hF:MemLp F 2 μ)
    (hAd:∀t,@StronglyMeasurable Ω ℝ _ (ms t) (f t))
    (hM:∀t B,@MeasurableSet Ω (ms t) B→∫a in B,F a-f t a ∂μ=0)
    (ε:ℝ) (hε:0<ε) (times:ℕ→ι):
    μ {a | ∃n:ℕ, ε < |f (times n) a|}≤ENNReal.ofReal ((∫a,F a^2 ∂μ)/ε^2):=by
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
  have Hn:=actualPalmL2FiniteTimeMaximal μ ms hms hle f F hf hF hAd hM ε hε ((range n).image times)
  change ε^2*μ.real (H n)≤_ at Hn
  have hr:μ.real (H n)≤(∫a,F a^2 ∂μ)/ε^2:=(le_div_iff₀ (sq_pos_of_pos hε)).mpr (by linarith)
  have hr':ENNReal.ofReal (μ.real (H n))≤ENNReal.ofReal ((∫a,F a^2 ∂μ)/ε^2):=ENNReal.ofReal_le_ofReal hr
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] at hr'

#print axioms actualPalmFiniteTimeHitEventInsert
#print axioms actualPalmFiniteTimeHitMeasurable
#print axioms actualPalmL2FiniteTimeMaximal
#print axioms actualPalmL2CountableTimeMaximal
end
end ASEPTwoPin
