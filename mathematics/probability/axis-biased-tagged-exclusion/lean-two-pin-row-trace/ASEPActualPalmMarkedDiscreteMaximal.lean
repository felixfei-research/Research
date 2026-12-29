import ASEPActualPalmMarkedL2PastSquareMonotone
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def actualPalmFiniteHitEvent {Ω:Type*} (f:ℕ→Ω→ℝ) (ε:ℝ):ℕ→Set Ω
  | 0 =>∅
  | n+1 =>actualPalmFiniteHitEvent f ε n∪{a | ε < |f n a|}

theorem actualPalmFiniteHitEventMem {Ω:Type*} (f:ℕ→Ω→ℝ) (ε:ℝ) (n:ℕ) (a:Ω):
    a∈actualPalmFiniteHitEvent f ε n↔∃k<n,ε < |f k a|:=by
  induction n with
  |zero=>simp [actualPalmFiniteHitEvent]
  |succ n ih=>
    rw [actualPalmFiniteHitEvent,Set.mem_union,ih]
    constructor
    · intro h;rcases h with ⟨k,hk,ha⟩|ha
      · exact ⟨k,by omega,ha⟩
      · exact ⟨n,by omega,ha⟩
    · rintro ⟨k,hk,ha⟩
      by_cases h:k<n
      · exact Or.inl ⟨k,h,ha⟩
      · have he:k=n:=by omega
        subst k;exact Or.inr ha

theorem actualPalmL2FiniteMaximal {Ω:Type*} {m:MeasurableSpace Ω}
    (μ:@Measure Ω m) [IsFiniteMeasure μ] (ms:ℕ→MeasurableSpace Ω) (hms:Monotone ms) (hle:∀n,ms n≤m)
    (f:ℕ→Ω→ℝ) (F:Ω→ℝ) (hf:∀n,MemLp (f n) 2 μ) (hF:MemLp F 2 μ)
    (hAd:∀n,@StronglyMeasurable Ω ℝ _ (ms n) (f n))
    (hM:∀n B,@MeasurableSet Ω (ms n) B→∫a in B,F a-f n a ∂μ=0)
    (ε:ℝ) (hε:0<ε) (n:ℕ):
    ε^2*μ.real (actualPalmFiniteHitEvent f ε n)≤∫a,F a^2 ∂μ:=by
  letI:MeasurableSpace Ω:=m
  let H:=actualPalmFiniteHitEvent f ε
  have hH:∀n,@MeasurableSet Ω (ms n) (H n):=by
    intro n
    induction n with
    | zero=>exact @MeasurableSet.empty Ω (ms 0)
    | succ n ih=>
      have hE:@MeasurableSet Ω (ms n) {a | ε < |f n a|}:=by
        letI:MeasurableSpace Ω:=ms n
        exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hAd n).measurable)
      exact hms (Nat.le_succ n) _ (ih.union hE)
  have hF2:Integrable (fun a=>F a^2) μ:=(memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  have hK:∀n,ε^2*μ.real (H n)≤∫a in H n,F a^2 ∂μ:=by
    intro n
    induction n with
    | zero=>simp [H,actualPalmFiniteHitEvent]
    | succ n ih=>
      let B:={a | ε < |f n a|}\H n
      have hE:@MeasurableSet Ω (ms n) {a | ε < |f n a|}:=by
        letI:MeasurableSpace Ω:=ms n
        exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hAd n).measurable)
      have hB:@MeasurableSet Ω (ms n) B:=hE.diff (hH n)
      have hB':MeasurableSet B:=hle n _ hB
      have hB2:ε^2*μ.real B≤∫a in B,(f n a)^2 ∂μ:=by
        have h :=setIntegral_mono_on (μ:=μ) (s:=B) (f:=fun _=>ε^2) (g:=fun a=>(f n a)^2)
          (integrable_const _).integrableOn ((memLp_two_iff_integrable_sq (hf n).aestronglyMeasurable).mp (hf n)).integrableOn hB'
          (fun a ha=>by
            have hab:ε < |f n a|:=ha.1
            have Hs:ε^2 < |f n a|^2:=(sq_lt_sq₀ hε.le (abs_nonneg _)).mpr hab
            rw [sq_abs] at Hs
            exact Hs.le)
        rw [setIntegral_const,smul_eq_mul,mul_comm] at h
        exact h
      have hB3:=actualPalmL2PastSquareMonotone (hle n) μ (f n) F (hf n) hF (hAd n) (hM n) B hB
      have hU:H (n+1)=H n∪B:=by
        change H n∪{a | ε < |f n a|}=H n∪({a | ε < |f n a|}\H n)
        ext a;change (a∈H n ∨ ε < |f n a|)↔(a∈H n ∨ (ε < |f n a| ∧ a∉H n));tauto
      rw [hU,measureReal_union Set.disjoint_sdiff_right hB',setIntegral_union Set.disjoint_sdiff_right hB' hF2.integrableOn hF2.integrableOn,mul_add]
      exact add_le_add ih (hB2.trans hB3)
  apply (hK n).trans
  have Hle:(∫a in H n,F a^2 ∂μ)≤∫a in (univ:Set Ω),F a^2 ∂μ:=setIntegral_mono_set hF2.integrableOn (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall fun (a:Ω) (_:a∈H n)=>show a∈(univ:Set Ω) from Set.mem_univ a)
  simpa only [Measure.restrict_univ] using Hle

#print axioms actualPalmFiniteHitEventMem
#print axioms actualPalmL2FiniteMaximal
end
end ASEPTwoPin
