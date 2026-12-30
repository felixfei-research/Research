import ASEP1DGenericCharacteristicProbTransfer
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem actualPhysicalCentered_measurable (S:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ) (t:NNReal):
    Measurable (fun ω=>actualPhysicalCentered S ρ p ω t):=by
  unfold actualPhysicalCentered
  have H:Measurable (fun ω=>tagPosition S ω t):=(tagPosition_adapted S t).mono (asepFiniteRangeMarkedNaturalPastLE _ t) le_rfl
  exact measurable_const.mul (((measurable_of_countable (fun x:ℤ=>(x:ℝ))).comp H).sub measurable_const)
theorem actualRankInitialProxy_aemeasurable (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (a:ℝ) (t:NNReal):
    AEStronglyMeasurable (fun ω=>actualRankInitialProxy S ρ a ω t) (pathLaw S ρ hρ hρ1 p hp):=by
  unfold actualRankInitialProxy
  exact (actualRank_memLp S hS ρ hρ hρ1 p hp hpos t).aestronglyMeasurable.add ((initialRaySum_measurable ρ (decide (0≤a)) (initialRayClock a t)).comp (envAt_measurable S 0)).stronglyMeasurable.aestronglyMeasurable
theorem actualPhysical_jointCharacteristic (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0):
    ∃σ:ℝ,0≤σ∧∀M:ℕ,∀k:ℕ→ℝ,∀w:ℕ→NNReal,(∀i,w i≤1)→
      let T:=fun i=>∑j∈Finset.range i,w j
      Tendsto (fun n:ℕ=>∫ω,asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range M,k i*
        (actualPhysicalCentered S ρ p ω (((n^2:ℕ):NNReal)*T (i+1))-actualPhysicalCentered S ρ p ω (((n^2:ℕ):NNReal)*T i))))∂pathLaw S ρ hρ hρ1 p hp)
      atTop (𝓝 (Real.exp (-(∑i∈Finset.range M,(w i:ℝ)*(k i)^2*(σ+ρ*(1-ρ)*|taggedVelocity S ρ p-heightCharacteristic S ρ p|))/2):ℂ)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let a:=taggedVelocity S ρ p-heightCharacteristic S ρ p
  let P:=actualPhysicalCentered S ρ p
  let Q:=actualRankInitialProxy S ρ a
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  obtain ⟨σ,hσ,hQ⟩:=actualRankInitialProxy_jointCharacteristic ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm a
  refine ⟨σ,hσ,?_⟩
  intro M k w hw T
  let X:=fun n:ℕ=>fun ω=>(n:ℝ)⁻¹*(∑i∈Finset.range M,k i*(P ω (((n^2:ℕ):NNReal)*T (i+1))-P ω (((n^2:ℕ):NNReal)*T i)))
  let Y:=fun n:ℕ=>fun ω=>(n:ℝ)⁻¹*(∑i∈Finset.range M,k i*(Q ω (((n^2:ℕ):NNReal)*T (i+1))-Q ω (((n^2:ℕ):NNReal)*T i)))
  have hX:∀n,AEStronglyMeasurable (X n) μ:=by
    intro n
    apply Measurable.aestronglyMeasurable
    exact measurable_const.mul (Finset.measurable_sum _ fun i _=>measurable_const.mul ((actualPhysicalCentered_measurable S ρ p _).sub (actualPhysicalCentered_measurable S ρ p _)))
  have hY:∀n,AEStronglyMeasurable (Y n) μ:=by
    intro n
    apply AEStronglyMeasurable.const_mul
    convert (Finset.aestronglyMeasurable_sum (Finset.range M) (fun i _=>((actualRankInitialProxy_aemeasurable S hS ρ hρ hρ1 p hp hpos a (((n^2:ℕ):NNReal)*T (i+1))).sub (actualRankInitialProxy_aemeasurable S hS ρ hρ hρ1 p hp hpos a (((n^2:ℕ):NNReal)*T i))).const_mul (k i))) using 1
    ext ω
    simp [Finset.sum_apply,Q]
  have hT(i:ℕ):T i≤(i:NNReal):=by
    unfold T
    calc
      _≤∑j∈Finset.range i,(1:NNReal):=Finset.sum_le_sum fun j hj=>hw j
      _=i:=by simp
  let B:NNReal:=(M+1:ℕ)
  let τ:=fun n:ℕ=>((n^2:ℕ):NNReal)*B
  have hB:0<B:=by unfold B;positivity
  have hτ:Tendsto τ atTop atTop:=by
    have H:Tendsto (fun n:ℕ=>(n:NNReal)) atTop atTop:=tendsto_natCast_atTop_atTop
    apply tendsto_atTop_mono' _ _ (H.const_mul_atTop hB)
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have h1:(1:NNReal)≤n:=by exact_mod_cast hn
    have h2:(n:NNReal)≤(n:NNReal)^2:=by simpa using pow_le_pow_right₀ h1 (show 1≤2 by decide)
    unfold τ
    push_cast
    simpa [mul_comm] using mul_le_mul_of_nonneg_right h2 (show 0≤B from zero_le _)
  have hP:∀ε:ℝ,0<ε→Tendsto (fun n:ℕ=>μ {ω|ε< |X n ω-Y n ω|}) atTop (𝓝 0):=by
    intro ε he
    let A:=∑i∈Finset.range M,|k i|
    have hA:0≤A:=Finset.sum_nonneg fun i _=>abs_nonneg _
    let δ:=ε/(2*(A+1)*Real.sqrt (B:ℝ))
    have hδ:0<δ:=by unfold δ;positivity
    let E:=fun n:ℕ=>{ω|∃t:NNReal,t≤τ n∧δ*Real.sqrt (τ n:ℝ)< |P ω t-Q ω t|}
    have H:Tendsto (fun n=>μ (E n)) atTop (𝓝 0):=(actualPhysicalProxy_limit ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm δ hδ).comp hτ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    · exact Eventually.of_forall fun _=>bot_le
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      apply measure_mono
      intro ω hω
      by_contra h
      have hn0:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
      have hN(i:ℕ)(hi:i≤M+1):((n^2:ℕ):NNReal)*T i≤τ n:=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (hT i).trans
        unfold B;exact_mod_cast hi
      have hE(i:ℕ)(hi:i≤M+1):|P ω (((n^2:ℕ):NNReal)*T i)-Q ω (((n^2:ℕ):NNReal)*T i)|≤δ*Real.sqrt (τ n:ℝ):=by
        by_contra! hh
        exact h ⟨_,hN i hi,hh⟩
      have hScale:Real.sqrt (τ n:ℝ)=(n:ℝ)*Real.sqrt (B:ℝ):=by
        unfold τ
        push_cast
        rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn0.le]
      have heSum:|∑i∈Finset.range M,k i*((P ω (((n^2:ℕ):NNReal)*T (i+1))-P ω (((n^2:ℕ):NNReal)*T i))-
        (Q ω (((n^2:ℕ):NNReal)*T (i+1))-Q ω (((n^2:ℕ):NNReal)*T i)))|≤
        A*(2*δ*Real.sqrt (τ n:ℝ)):=by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        unfold A
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have H:=abs_sub_le (P ω (((n^2:ℕ):NNReal)*T (i+1))-Q ω (((n^2:ℕ):NNReal)*T (i+1))) 0 (P ω (((n^2:ℕ):NNReal)*T i)-Q ω (((n^2:ℕ):NNReal)*T i))
        have hi':i<M:=Finset.mem_range.mp hi
        have h1:=hE (i+1) (by omega)
        have h2:=hE i (by omega)
        have hEq:(P ω (((n^2:ℕ):NNReal)*T (i+1))-P ω (((n^2:ℕ):NNReal)*T i))-
        (Q ω (((n^2:ℕ):NNReal)*T (i+1))-Q ω (((n^2:ℕ):NNReal)*T i))=
        (P ω (((n^2:ℕ):NNReal)*T (i+1))-Q ω (((n^2:ℕ):NNReal)*T (i+1)))-
        (P ω (((n^2:ℕ):NNReal)*T i)-Q ω (((n^2:ℕ):NNReal)*T i)):=by ring
        rw [hEq]
        simp only [sub_zero,zero_sub,abs_neg] at H
        linarith
      have hwEq:X n ω-Y n ω=(n:ℝ)⁻¹*(∑i∈Finset.range M,k i*((P ω (((n^2:ℕ):NNReal)*T (i+1))-P ω (((n^2:ℕ):NNReal)*T i))-
        (Q ω (((n^2:ℕ):NNReal)*T (i+1))-Q ω (((n^2:ℕ):NNReal)*T i)))):=by
        unfold X Y
        rw [←mul_sub,←Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        ring
      change ε< |X n ω-Y n ω| at hω
      rw [hwEq,abs_mul,abs_of_nonneg (inv_nonneg.mpr hn0.le)] at hω
      have H1:=mul_le_mul_of_nonneg_left heSum (inv_nonneg.mpr hn0.le)
      rw [hScale] at H1
      have hBound:(n:ℝ)⁻¹*(A*(2*δ*((n:ℝ)*Real.sqrt (B:ℝ))))≤ε:=by
        have hS:0<Real.sqrt (B:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast hB)
        unfold δ
        have hAP:0<A+1:=by linarith
        field_simp [hn0.ne',hS.ne',hAP.ne']
        nlinarith
      exact (not_lt_of_ge (H1.trans hBound)) hω
  have hCharDiff:=characteristicProbTransfer_limit μ atTop X Y hX hY hP
  have hDiff:=tendsto_zero_iff_norm_tendsto_zero.mpr hCharDiff
  have H:=hDiff.add (hQ M k w hw)
  change Tendsto (fun n:ℕ=>(∫ω,asepCharacteristicPhase (X n ω)∂μ)-(∫ω,asepCharacteristicPhase (Y n ω)∂μ)+(∫ω,asepCharacteristicPhase (Y n ω)∂μ)) atTop _ at H
  simpa only [sub_add_cancel,zero_add,X,P] using H
#print axioms actualPhysicalCentered_measurable
#print axioms actualRankInitialProxy_aemeasurable
#print axioms actualPhysical_jointCharacteristic
end
end ASEP1D
