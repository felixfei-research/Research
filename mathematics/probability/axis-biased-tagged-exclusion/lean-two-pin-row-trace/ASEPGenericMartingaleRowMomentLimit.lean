import ASEPGenericMartingaleCompensatedMomentBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepGenericCompensatedRowMomentLimit {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (x d:ℕ→ℕ→Ω→ℝ) (N:ℕ→ℕ) (C K:ℝ) (s:ℕ→ℝ) (hC:0≤C) (hK:0≤K) (hs:∀m,0≤s m)
    (hx1:∀m k,k<N m→Integrable (fun a=>|x m k a|) μ)
    (hx3:∀m k,k<N m→Integrable (fun a=>|x m k a|^3) μ)
    (hdm:∀m k,k<N m→AEStronglyMeasurable (d m k) μ)
    (hd:∀m k,k<N m→∀ᵐa∂μ,0≤d m k a∧d m k a≤K*(s m)^2)
    (h1:∀m k,k<N m→(∫a,|x m k a| ∂μ)≤C*s m)
    (h3:∀m k,k<N m→(∫a,|x m k a|^3 ∂μ)≤C*(s m)^3)
    (hL3:Tendsto (fun m=>(N m:ℝ)*(s m)^3) atTop (𝓝 0))
    (hL4:Tendsto (fun m=>(N m:ℝ)*(s m)^4) atTop (𝓝 0)):
    Tendsto (fun m=>∑k∈Finset.range (N m),∫a,4*|x m k a|^3+4*d m k a*|x m k a|+(d m k a)^2 ∂μ) atTop (𝓝 0):=by
  apply squeeze_zero (fun m=>Finset.sum_nonneg fun k hk=>integral_nonneg_of_ae
    ((hd m k (Finset.mem_range.mp hk)).mono fun a ha=>by have hda:=ha.1; positivity))
    (g:=fun m=>(4*C+4*K*C)*((N m:ℝ)*(s m)^3)+K^2*((N m:ℝ)*(s m)^4))
  · intro m
    calc
      _≤∑_k∈Finset.range (N m), (4*C*(s m)^3+4*K*C*(s m)^3+K^2*(s m)^4):=
        Finset.sum_le_sum fun k hk=>(asepGenericCompensatedMomentBound μ (x m k) (d m k) C K (s m) hC hK (hs m)
          (hx1 m k (Finset.mem_range.mp hk)) (hx3 m k (Finset.mem_range.mp hk)) (hdm m k (Finset.mem_range.mp hk))
          (hd m k (Finset.mem_range.mp hk)) (h1 m k (Finset.mem_range.mp hk)) (h3 m k (Finset.mem_range.mp hk))).2
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul];ring
  · simpa using (hL3.const_mul (4*C+4*K*C)).add (hL4.const_mul (K^2))

#print axioms asepGenericCompensatedRowMomentLimit
end
end ASEPTwoPin
