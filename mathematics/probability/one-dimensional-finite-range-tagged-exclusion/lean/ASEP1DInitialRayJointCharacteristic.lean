import ASEP1DInitialRayTimeScale
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3500000
theorem initialRayJointCharacteristic_limit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (a:ℝ) (positive:Bool)
    (M:ℕ) (k:ℕ→ℝ) (t:ℕ→NNReal) (ht:Monotone t):
    Tendsto (fun n:ℕ=>∫η,asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range M,k i*
          (initialRaySum ρ η positive (initialRayClock a (((n^2:ℕ):NNReal)*t (i+1)))-
           initialRaySum ρ η positive (initialRayClock a (((n^2:ℕ):NNReal)*t i)))))∂palmMeasure ρ hρ hρ1)
      atTop (𝓝 (Real.exp (-(ρ*(1-ρ)/2)*(∑i∈Finset.range M,|a| *((t (i+1):ℝ)-(t i:ℝ))*(k i)^2)):ℂ)):=by
  let m:=fun n i=>initialRayClock a (((n^2:ℕ):NNReal)*t i)
  let U:=fun n:ℕ=>∑i∈Finset.range M,((m n (i+1)-m n i:ℕ):ℝ)*(((n:ℝ)⁻¹)*k i)^2
  let V:=fun n:ℕ=>∑i∈Finset.range M,((m n (i+1)-m n i:ℕ):ℝ)*|((n:ℝ)⁻¹)*k i|^3
  have hm(n:ℕ):Monotone (m n):=fun i j hij=>initialRayClock_mono a (mul_le_mul_of_nonneg_left (ht hij) (by positivity))
  have hD(i:ℕ):Tendsto (fun n:ℕ=>((m n (i+1)-m n i:ℕ):ℝ)/(n:ℝ)^2) atTop (𝓝 (|a| *((t (i+1):ℝ)-(t i:ℝ)))):=by
    have H:=(initialRayClock_scaledLimit a (t (i+1))).sub (initialRayClock_scaledLimit a (t i))
    have H1:(fun n:ℕ=>((m n (i+1)-m n i:ℕ):ℝ)/(n:ℝ)^2)=(fun n:ℕ=>(m n (i+1):ℝ)/(n:ℝ)^2-(m n i:ℝ)/(n:ℝ)^2):=by
      funext n
      rw [Nat.cast_sub (hm n (Nat.le_succ i)),sub_div]
    rw [H1]
    convert H using 1 <;> ring
  have hU:Tendsto U atTop (𝓝 (∑i∈Finset.range M,|a| *((t (i+1):ℝ)-(t i:ℝ))*(k i)^2)):=by
    unfold U
    apply tendsto_finset_sum
    intro i hi
    have H:=(hD i).const_mul ((k i)^2)
    convert H using 1
    · ext n
      rw [mul_pow,inv_pow,div_eq_mul_inv]
      ring
    · congr 1;ring
  have hnat:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hInv:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hnat
  have hV:Tendsto V atTop (𝓝 0):=by
    unfold V
    have H:∀i∈Finset.range M,Tendsto (fun n:ℕ=>((m n (i+1)-m n i:ℕ):ℝ)*|((n:ℝ)⁻¹)*k i|^3) atTop (𝓝 0):=by
      intro i hi
      have J:=((hD i).mul hInv).const_mul (|k i|^3)
      convert J using 1
      · ext n
        rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),mul_pow,pow_succ ((n:ℝ)⁻¹) 2,inv_pow,div_eq_mul_inv]
        ring
      · ring
    simpa using (tendsto_finset_sum (Finset.range M) H)
  let Z:=fun n:ℕ=>∫η,asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range M,k i*(initialRaySum ρ η positive (m n (i+1))-initialRaySum ρ η positive (m n i))))∂palmMeasure ρ hρ hρ1
  let G:=fun n:ℕ=>(Real.exp (-(ρ*(1-ρ)/2)*U n):ℂ)
  have hG:Tendsto G atTop (𝓝 (Real.exp (-(ρ*(1-ρ)/2)*(∑i∈Finset.range M,|a| *((t (i+1):ℝ)-(t i:ℝ))*(k i)^2)):ℂ)):=by
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp (hU.const_mul (-(ρ*(1-ρ)/2))))
  have hV5:Tendsto (fun n=>5*V n) atTop (𝓝 0):=by simpa only [mul_zero] using hV.const_mul 5
  have hZG:Tendsto (fun n=>‖Z n-G n‖) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV5
    · exact Filter.Eventually.of_forall fun _=>norm_nonneg _
    · let A:=∑i∈Finset.range M,|k i|
      obtain ⟨N,hN⟩:=exists_nat_gt (max A 1)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn':(N:ℝ)≤n:=by exact_mod_cast hn
      have hn0:(0:ℝ)<n:=lt_of_lt_of_le (lt_of_le_of_lt (by norm_num:0≤(1:ℝ)) ((le_max_right _ _).trans_lt hN)) hn'
      have H(i:ℕ)(hi:i∈Finset.range M):|((n:ℝ)⁻¹)*k i|≤1:=by
        rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hn0.le),←div_eq_inv_mul]
        apply (div_le_one hn0).mpr
        exact (Finset.single_le_sum (fun j _=>abs_nonneg (k j)) hi).trans ((le_max_left _ _).trans (hN.le.trans hn'))
      have J:=initialRayBlockGaussian_bound ρ hρ hρ1 positive (m n) (hm n) M (fun i=>(n:ℝ)⁻¹*k i) H
      change ‖Z n-G n‖≤_
      unfold Z G U V
      have hEq(η:ℤ→Bool):(n:ℝ)⁻¹*(∑i∈Finset.range M,k i*(initialRaySum ρ η positive (m n (i+1))-initialRaySum ρ η positive (m n i)))=∑i∈Finset.range M,((n:ℝ)⁻¹*k i)*(initialRaySum ρ η positive (m n (i+1))-initialRaySum ρ η positive (m n i)):=by
        rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi;ring
      simp_rw [hEq]
      exact J
  have hDiff:Tendsto (fun n=>Z n-G n) atTop (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero.mpr hZG
  have H:=hDiff.add hG
  simpa [Z,m] using H
#print axioms initialRayJointCharacteristic_limit
end
end ASEP1D
