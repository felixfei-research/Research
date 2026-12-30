import ASEPGenericRealFloorDiffusiveScale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepGenericRealScaleEndpointMartingale {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (M:NNReal→Ω→ℝ) (hM:∀t,MemLp (M t) 2 μ) (c:ℝ) (hc:0≤c)
    (hE:∀t,(∫z,(M t z)^2 ∂μ)=(t:ℝ)*c)
    (hD:∀s t:NNReal,s≤t→(∫z,(M t z-M s z)^2 ∂μ)=((t:ℝ)-(s:ℝ))*c)
    (t:NNReal):
    Tendsto (fun r:ℝ=>∫z,|r⁻¹*M ((r^2).toNNReal*t) z-(⌊r⌋₊:ℝ)⁻¹*M (((⌊r⌋₊^2:ℕ):NNReal)*t) z| ∂μ) atTop (𝓝 0):=by
  let N:=fun r:ℝ=>((⌊r⌋₊^2:ℕ):NNReal)*t
  let R:=fun r:ℝ=>(r^2).toNNReal*t
  let d:=fun r z=>r⁻¹*M (R r) z-(⌊r⌋₊:ℝ)⁻¹*M (N r) z
  let b:=fun r:ℝ=>2*(t:ℝ)*c*(1-((⌊r⌋₊:ℝ)/r)^2)+2*(t:ℝ)*c*((⌊r⌋₊:ℝ)/r-1)^2
  have hb:Tendsto b atTop (𝓝 0):=by
    simpa only [b,mul_zero,add_zero] using (asepGenericRealFloorDiffusiveScale.2.1.const_mul (2*(t:ℝ)*c)).add (asepGenericRealFloorDiffusiveScale.2.2.const_mul (2*(t:ℝ)*c))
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
      _=2*r⁻¹^2*(((R r:NNReal):ℝ)-(N r:ℝ))*c+2*(r⁻¹-(⌊r⌋₊:ℝ)⁻¹)^2*(N r:ℝ)*c:=by
        rw [integral_add (hA.const_mul _) (hB.const_mul _),integral_const_mul,integral_const_mul]
        unfold A B
        rw [hD _ _ hNR,hE]
        ring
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
#print axioms asepGenericRealScaleEndpointMartingale
end
end ASEPTwoPin
