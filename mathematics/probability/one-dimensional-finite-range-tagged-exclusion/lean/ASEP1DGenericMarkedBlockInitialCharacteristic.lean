import ASEP1DGenericMarkedPiecewiseInitialRow
import ASEP1DGenericBracketScaledTimes
import ASEPFiniteRangeMarkedCylinderJointCharacteristic
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem genericMarked_blockInitialCharacteristic {I:Type*} (D:Finset Site)
    (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D)) [IsProbabilityMeasure μ]
    (M B:I→NNReal→ASEPFiniteRangeMarkedRealTimePath D→ℝ)
    (hM:∀i,asepFiniteRangeMarkedNaturalMartingaleProperty D μ (M i))
    (hL2:∀i t,MemLp (M i t) 2 μ)
    (hBx:∀i t,@StronglyMeasurable _ ℝ _ (asepFiniteRangeMarkedNaturalPast D t) (B i t))
    (hB:∀i t,Integrable (B i t) μ)
    (C Cbr:ℝ) (hC:0≤C) (hCbr:0≤Cbr)
    (hMom:∀(i:I) (u v:NNReal),u≤v→v-u≤1→∀r:ℕ,r≤4→Integrable (fun a=>|M i v a-M i u a|^r) μ∧(∫a,|M i v a-M i u a|^r∂μ)≤C)
    (hBound:∀i,∀ᵐa∂μ,∀u v:NNReal,u≤v→0≤B i v a-B i u a∧B i v a-B i u a≤Cbr*((v:ℝ)-(u:ℝ)))
    (hCancel:∀i u v,u≤v→∀A:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D u) A→(∫a in A,(M i v a-M i u a)^2-(B i v a-B i u a)∂μ)=0)
    (c:I→ℝ) (hB0:∀i,∀ᵐa∂μ,B i 0 a=0)
    (hLLN:∀i,Tendsto (fun T:NNReal=>∫a,|(T:ℝ)⁻¹*B i T a-c i|∂μ) atTop (𝓝 0))
    (b:ℕ) (sel:ℕ→I) (w:ℕ→NNReal) (hw:∀i,w i≤1)
    (Z:ℕ→ASEPFiniteRangeMarkedRealTimePath D→ℂ)
    (hZm:∀m,@StronglyMeasurable _ ℂ _ (asepFiniteRangeMarkedNaturalPast D 0) (Z m))
    (hZn:∀m,∀ᵐa∂μ,‖Z m a‖≤1):
    let T:=fun i=>∑j∈Finset.range i,w j
    Tendsto (fun n:ℕ=>‖(∫a,Z n a*asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range b,
      (M (sel i) (((n^2:ℕ):NNReal)*T (i+1)) a-M (sel i) (((n^2:ℕ):NNReal)*T i) a))) ∂μ)-
      (Real.exp (-(∑i∈Finset.range b,(w i:ℝ)*c (sel i))/2):ℂ)*(∫a,Z n a∂μ)‖) atTop (𝓝 0):=by
  dsimp only
  let T:=fun i=>∑j∈Finset.range i,w j
  let L:=Cbr
  let Q:ℝ:=(∑i∈Finset.range b,(w i:ℝ)*c (sel i))/2
  let K:=max ((b:ℝ)*L) Q
  have hL:0≤L:=hCbr
  have hK:0≤K:=(mul_nonneg (Nat.cast_nonneg _) hL).trans (le_max_left _ _)
  obtain ⟨b0,hb0⟩:=exists_nat_ge L
  let b':ℕ:=b0+1
  let R:=fun n:ℕ=>((n+b':ℕ):ℝ)
  let A:=fun n:ℕ=>(n+b')^2
  let N:=fun n:ℕ=>b*A n
  let τ:=fun n j=>asepBlockRowTime (A n) w j
  let σ:=fun n j=>sel (j/A n)
  let s:=fun n:ℕ=>(R n)⁻¹
  have hR1(n:ℕ):1≤R n:=by unfold R b';exact_mod_cast (show 1≤n+(b0+1) by omega)
  have hRp(n:ℕ):0<R n:=lt_of_lt_of_le zero_lt_one (hR1 n)
  have hRc(n:ℕ):L≤R n:=hb0.trans (by unfold R b';exact_mod_cast (show b0≤n+(b0+1) by omega))
  have hA(n:ℕ):(A n:ℝ)=(R n)^2:=by unfold R A;norm_cast
  have hAp(n:ℕ):0<A n:=by unfold A b';positivity
  have hRN:Tendsto R atTop atTop:=by
    apply tendsto_atTop_mono (f:=fun n:ℕ=>(n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n;unfold R;change (n:ℝ)≤_;exact_mod_cast Nat.le_add_right n b'
  have hAt:Tendsto (fun n:ℕ=>(A n:ℝ)) atTop atTop:=by
    apply tendsto_atTop_mono (f:=R) _ hRN
    intro n;rw [hA];nlinarith [hR1 n,sq_nonneg (R n-1)]
  have hs0(n:ℕ):0≤s n:=inv_nonneg.mpr (hRp n).le
  have hs:Tendsto s atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hRN
  have hScale(n:ℕ):(s n)^2*L/2≤1:=by
    unfold s
    have h1:0<R n:=hRp n
    have h2:1≤R n:=hR1 n
    have h3:L≤R n:=hRc n
    rw [inv_pow,←div_eq_inv_mul,div_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (R n-1)]
  have hSum(n:ℕ):(s n)^2*(N n:ℝ)*L/2≤K:=by
    have hn:(N n:ℝ)=(b:ℝ)*(R n)^2:=by unfold N;rw [Nat.cast_mul,hA]
    rw [hn]
    have h:(s n)^2*((b:ℝ)*(R n)^2)=(b:ℝ):=by unfold s;field_simp [(hRp n).ne']
    rw [h]
    exact (show (b:ℝ)*L/2≤(b:ℝ)*L by linarith [mul_nonneg (Nat.cast_nonneg b) hL]).trans (le_max_left _ _)
  have h3:Tendsto (fun n:ℕ=>(N n:ℝ)*(s n)^3) atTop (𝓝 0):=by
    have he:∀n,(N n:ℝ)*(s n)^3=(b:ℝ)*s n:=by intro n;unfold N;rw [Nat.cast_mul,hA];unfold s;field_simp [(hRp n).ne']
    simpa only [he,mul_zero] using hs.const_mul (b:ℝ)
  have h4:Tendsto (fun n:ℕ=>(N n:ℝ)*(s n)^4) atTop (𝓝 0):=by
    have he:∀n,(N n:ℝ)*(s n)^4=(b:ℝ)*(s n)^2:=by intro n;unfold N;rw [Nat.cast_mul,hA];unfold s;field_simp [(hRp n).ne']
    simpa only [he,zero_pow two_ne_zero,mul_zero] using (hs.pow 2).const_mul (b:ℝ)
  have hτ(n:ℕ):Monotone (τ n):=asepBlockRowTimeMono (A n) w
  have hunit:∀n j,j<N n→τ n (j+1)-τ n j≤1:=fun n j _=>asepBlockRowTimeUnit (A n) w hw j
  let E:=fun i n a=>(A n:ℝ)⁻¹*B (sel i) ((A n:NNReal)*T i) a-(T i:ℝ)*c (sel i)
  let E':=fun i n a=>(A n:ℝ)⁻¹*B (sel i) ((A n:NNReal)*T (i+1)) a-(T (i+1):ℝ)*c (sel i)
  have hE(i:ℕ)(n:ℕ):Integrable (E i n) μ:=((hB _ _).const_mul _).sub (integrable_const _)
  have hE'(i:ℕ)(n:ℕ):Integrable (E' i n) μ:=((hB _ _).const_mul _).sub (integrable_const _)
  have ht0(n:ℕ):0<(A n:ℝ):=by exact_mod_cast hAp n
  have heq(n:ℕ):((A n:ℝ).toNNReal)=(A n:NNReal):=by simp
  have HL(i:ℕ):Tendsto (fun n=>∫a,|E i n a| ∂μ) atTop (𝓝 0):=by
    have H:=genericBracket_scaledTimes μ (B (sel i)) (c (sel i)) (hB0 (sel i)) (hLLN (sel i)) (fun n=>(A n:ℝ)) ht0 hAt (T i)
    simpa only [heq] using H
  have HL'(i:ℕ):Tendsto (fun n=>∫a,|E' i n a| ∂μ) atTop (𝓝 0):=by
    have H:=genericBracket_scaledTimes μ (B (sel i)) (c (sel i)) (hB0 (sel i)) (hLLN (sel i)) (fun n=>(A n:ℝ)) ht0 hAt (T (i+1))
    simpa only [heq] using H
  have Hfinite:=asepGenericFiniteL1Limit μ (fun i n a=>E' i n a-E i n a) (Finset.range b)
    (fun i _ n=>(hE' i n).sub (hE i n)) (fun i _=>asepGenericL1SubLimit μ _ _ (hE' i) (hE i) (HL' i) (HL i))
  let d:=fun n j a=>(s n)^2/2*(B (σ n j) (τ n (j+1)) a-B (σ n j) (τ n j) a)
  have hq(n:ℕ)(a:_):(∑j∈Finset.range (N n),d n j a)-Q=(1/2:ℝ)*(∑i∈Finset.range b,(E' i n a-E i n a)):=by
    have H:=asepBlockRowSelectedScaledTelescoping b (A n) (hAp n) sel (fun i j=>B i (τ n j) a) ((s n)^2/2)
    change (∑j∈Finset.range (N n),d n j a)=_ at H
    rw [H]
    simp_rw [τ,asepBlockRowTimeBoundary _ (hAp n) w]
    change (s n)^2/2*(∑i∈Finset.range b,(B (sel i) ((A n:NNReal)*T (i+1)) a-B (sel i) ((A n:NNReal)*T i) a))-Q=_
    have hscale:(s n)^2=(A n:ℝ)⁻¹:=by rw [hA];unfold s;rw [inv_pow]
    rw [hscale]
    unfold Q E' E
    rw [Finset.mul_sum,Finset.mul_sum,show (∑i∈Finset.range b,(w i:ℝ)*c (sel i))/2=(∑i∈Finset.range b,(w i:ℝ)*c (sel i))*(2:ℝ)⁻¹ by ring,Finset.sum_mul,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hT:(T (i+1):ℝ)=(T i:ℝ)+(w i:ℝ):=by unfold T;rw [Finset.sum_range_succ,NNReal.coe_add]
    rw [hT]
    ring
  have hBracket:Tendsto (fun n=>∫a,|(∑j∈Finset.range (N n),d n j a)-Q| ∂μ) atTop (𝓝 0):=by
    simp_rw [hq,abs_mul,abs_of_nonneg (by norm_num:0≤(1/2:ℝ)),integral_const_mul]
    simpa using Hfinite.const_mul (1/2:ℝ)
  have hτ0(n:ℕ):τ n 0=0:=by
    unfold τ
    rw [show (0:ℕ)=0*A n by simp,asepBlockRowTimeBoundary _ (hAp n) w]
    simp
  have HH:=genericMarked_piecewiseInitialRow D μ M B hM hL2 hBx hB C Cbr hC hCbr hMom hBound hCancel N τ hτ hunit σ s hs0 K Q hK (le_max_right _ _) hScale hSum h3 h4 (fun n=>Z (n+b')) (fun n=>by rw [hτ0];exact hZm _) (fun n=>hZn _) hBracket
  let x:=fun n j a=>s n*(M (σ n j) (τ n (j+1)) a-M (σ n j) (τ n j) a)
  have hxs(n:ℕ)(a:_):(∑j∈Finset.range (N n),x n j a)=s n*(∑i∈Finset.range b,(M (sel i) ((A n:NNReal)*T (i+1)) a-M (sel i) ((A n:NNReal)*T i) a)):=by
    have H:=asepBlockRowSelectedScaledTelescoping b (A n) (hAp n) sel (fun i j=>M i (τ n j) a) (s n)
    change (∑j∈Finset.range (N n),x n j a)=_ at H
    simpa only [τ,asepBlockRowTimeBoundary _ (hAp n) w] using H
  dsimp only at HH
  change Tendsto (fun n=>‖(∫a,Z (n+b') a*asepCharacteristicPhase (∑j∈Finset.range (N n),x n j a)∂μ)-(Real.exp (-Q):ℂ)*(∫a,Z (n+b') a∂μ)‖) atTop (𝓝 0) at HH
  simp_rw [hxs] at HH
  apply asepNatShiftedLimit _ _ b'
  simpa only [s,R,A,Q,neg_div] using HH

#print axioms genericMarked_blockInitialCharacteristic
end
end ASEP1D
