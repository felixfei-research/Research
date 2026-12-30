import ASEP1DInitialRaySecondMoment
import ASEP1DInitialRayGridTight
import ASEPGenericRealFloorDiffusiveScale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
theorem actualInitialRay_realEndpointL1 (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (a:ℝ) (t:NNReal):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let M:=fun t:NNReal=>fun ω=>initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)
    Tendsto (fun r:ℝ=>∫z,|r⁻¹*M ((r^2).toNNReal*t) z-(⌊r⌋₊:ℝ)⁻¹*M (((⌊r⌋₊^2:ℕ):NNReal)*t) z| ∂μ) atTop (𝓝 0):=by
  intro μ M
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let c:=ρ*(1-ρ)*|a|
  let χ:=ρ*(1-ρ)
  have hc:0≤c:=mul_nonneg (mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le)) (abs_nonneg _)
  have hχ:0≤χ:=mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le)
  have hM(t:NNReal):MemLp (M t) 2 μ:=(actualInitialRay_memLpFourth S hS ρ hρ hρ1 p hp a t).1.mono_exponent (by norm_num)
  have hE(t:NNReal):(∫z,(M t z)^2∂μ)≤(t:ℝ)*c+χ:=by
    rw [show (∫z,(M t z)^2∂μ)=χ*(initialRayClock a t:ℝ) from actualInitialRay_second S hS ρ hρ hρ1 p hp (decide (0≤a)) _]
    have he:=initialRayClock_error a t
    rw [abs_le] at he
    unfold c
    nlinarith [mul_le_mul_of_nonneg_left he.2 hχ]
  have hD(s t:NNReal)(hst:s≤t):(∫z,(M t z-M s z)^2∂μ)≤((t:ℝ)-(s:ℝ))*c+2*χ:=by
    rw [show (∫z,(M t z-M s z)^2∂μ)=χ*((initialRayClock a t-initialRayClock a s:ℕ):ℝ) from actualInitialRayDifference_second S hS ρ hρ hρ1 p hp (decide (0≤a)) _ _ (initialRayClock_mono a hst)]
    have he:=initialRayClock_error a t
    have hs:=initialRayClock_error a s
    rw [abs_le] at he hs
    rw [Nat.cast_sub (initialRayClock_mono a hst)]
    unfold c
    nlinarith [mul_le_mul_of_nonneg_left he.2 hχ,mul_le_mul_of_nonneg_left hs.1 hχ]
  let N:=fun r:ℝ=>((⌊r⌋₊^2:ℕ):NNReal)*t
  let R:=fun r:ℝ=>(r^2).toNNReal*t
  let d:=fun r z=>r⁻¹*M (R r) z-(⌊r⌋₊:ℝ)⁻¹*M (N r) z
  let b:=fun r:ℝ=>2*(t:ℝ)*c*(1-((⌊r⌋₊:ℝ)/r)^2)+2*(t:ℝ)*c*((⌊r⌋₊:ℝ)/r-1)^2+6*χ*r⁻¹^2
  have hb:Tendsto b atTop (𝓝 0):=by
    have H:Tendsto (fun r:ℝ=>6*χ*r⁻¹^2) atTop (𝓝 0):=by simpa using (tendsto_inv_atTop_zero.pow 2).const_mul (6*χ)
    simpa only [b,mul_zero,add_zero] using ((asepGenericRealFloorDiffusiveScale.2.1.const_mul (2*(t:ℝ)*c)).add (asepGenericRealFloorDiffusiveScale.2.2.const_mul (2*(t:ℝ)*c))).add H
  have hbound:∀ᶠr in atTop,(∫z,(d r z)^2 ∂μ)≤b r:=by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    have hrp:0<r:=lt_of_lt_of_le zero_lt_one hr
    have hn:0<(⌊r⌋₊:ℝ):=by exact_mod_cast Nat.floor_pos.mpr hr
    have hnr:(⌊r⌋₊:ℝ)≤r:=Nat.floor_le hrp.le
    have hNR:N r≤R r:=by
      have H:((⌊r⌋₊:ℝ)^2)*(t:ℝ)≤r^2*(t:ℝ):=mul_le_mul_of_nonneg_right ((sq_le_sq₀ hn.le hrp.le).mpr hnr) t.coe_nonneg
      exact_mod_cast (show (N r:ℝ)≤(R r:ℝ) by simpa [N,R,Real.coe_toNNReal _ (sq_nonneg r)] using H)
    let A:=fun z=>M (R r) z-M (N r) z
    let B:=fun z=>M (N r) z
    have hA:Integrable (fun z=>(A z)^2) μ:=(memLp_two_iff_integrable_sq ((hM _).sub (hM _)).aestronglyMeasurable).mp ((hM _).sub (hM _))
    have hB:Integrable (fun z=>(B z)^2) μ:=(memLp_two_iff_integrable_sq (hM _).aestronglyMeasurable).mp (hM _)
    have hd:MemLp (d r) 2 μ:=((hM _).const_mul _).sub ((hM _).const_mul _)
    calc
      _≤∫z,2*r⁻¹^2*(A z)^2+2*(r⁻¹-(⌊r⌋₊:ℝ)⁻¹)^2*(B z)^2 ∂μ:=by
        apply integral_mono ((memLp_two_iff_integrable_sq hd.aestronglyMeasurable).mp hd) ((hA.const_mul _).add (hB.const_mul _))
        intro z
        have he:d r z=r⁻¹*A z+(r⁻¹-(⌊r⌋₊:ℝ)⁻¹)*B z:=by unfold d A B;ring
        change (d r z)^2≤2*r⁻¹^2*(A z)^2+2*(r⁻¹-(⌊r⌋₊:ℝ)⁻¹)^2*(B z)^2
        rw [he]
        nlinarith [sq_nonneg (r⁻¹*A z-(r⁻¹-(⌊r⌋₊:ℝ)⁻¹)*B z)]
      _≤2*r⁻¹^2*(((R r:NNReal):ℝ)-(N r:ℝ))*c+2*(r⁻¹-(⌊r⌋₊:ℝ)⁻¹)^2*(N r:ℝ)*c+6*χ*r⁻¹^2:=by
        rw [integral_add (hA.const_mul _) (hB.const_mul _),integral_const_mul,integral_const_mul]
        unfold A B
        have hA:=hD _ _ hNR
        have hB:=hE (N r)
        have hdiff:|r⁻¹-(⌊r⌋₊:ℝ)⁻¹|≤r⁻¹:=by
          rw [abs_le]
          have hh: r≤2*(⌊r⌋₊:ℝ):=by
            have h1:(1:ℝ)≤⌊r⌋₊:=by exact_mod_cast (Nat.floor_pos.mpr hr)
            linarith [Nat.lt_floor_add_one r]
          constructor
          · have H:(⌊r⌋₊:ℝ)⁻¹≤2*r⁻¹:=by rw [←div_eq_mul_inv,inv_eq_one_div];exact (div_le_div_iff₀ hn hrp).2 (by linarith)
            linarith
          · linarith [inv_nonneg.mpr hn.le]
        have H:=pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        rw [sq_abs] at H
        nlinarith [mul_le_mul_of_nonneg_left hA (show 0≤2*r⁻¹^2 by positivity),mul_le_mul_of_nonneg_left hB (show 0≤2*(r⁻¹-(⌊r⌋₊:ℝ)⁻¹)^2 by positivity),mul_le_mul_of_nonneg_left H hχ]
      _=b r:=by
        unfold R N b
        push_cast
        rw [Real.coe_toNNReal _ (sq_nonneg r)]
        field_simp [hrp.ne',hn.ne']
        <;> ring
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hbound,hb.eventually (eventually_lt_nhds (show 0<(ε/2)^2 by positivity))] with r hr hbr
  have hd:MemLp (d r) 2 μ:=((hM _).const_mul _).sub ((hM _).const_mul _)
  have H:=asepGenericProbabilityAbsoluteSquareBound μ (d r) hd (ε/2) (by positivity) (hr.trans hbr.le)
  change dist (∫z,|d r z| ∂μ) 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _=>abs_nonneg _)]
  linarith
#print axioms actualInitialRay_realEndpointL1
end
end ASEP1D
