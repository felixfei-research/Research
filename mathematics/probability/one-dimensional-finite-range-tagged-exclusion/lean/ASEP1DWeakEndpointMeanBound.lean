import ASEP1DPalmSpatialL1Max
import ASEP1DAmbientShiftedEndpointAverage
import ASEP1DAmbientWeakShiftTelescope
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem Lp2_expectedAbs_le_norm {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ] (u:Lp ℝ 2 μ):
    (∫a,|u a|∂μ)≤‖u‖:=by
  have hLp:MemLp (fun a=>|u a|) 2 μ:=by simpa only [Real.norm_eq_abs] using (Lp.memLp u).norm
  have H:=integral_square_mass_bound μ _ hLp
  simp only [sq_abs,Measure.real,measure_univ,ENNReal.toReal_one,one_mul] at H
  have E:‖u‖^2=(∫a,(u a)^2∂μ):=by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    simp [pow_two]
  rw [←E] at H
  exact le_of_sq_le_sq H (norm_nonneg _)
theorem Lp2_coeRangeSum {α:Type*} [MeasurableSpace α] (μ:Measure α) (u:ℕ→Lp ℝ 2 μ) (N:ℕ):
    (((∑j∈Finset.range N,u j):Lp ℝ 2 μ):α→ℝ)=ᵐ[μ](fun a=>∑j∈Finset.range N,u j a):=by
  induction N with
  | zero => simpa only [Finset.sum_range_zero] using (Lp.coeFn_zero (p:=2) (μ:=μ) (E:=ℝ))
  | succ N ih =>
    rw [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑j∈Finset.range N,u j) (u N),ih] with a e1 e2
    rw [e1,Pi.add_apply,e2,Finset.sum_range_succ]
theorem weakEndpointAverage_pointwise {α:Type*} [MeasurableSpace α] (μ:Measure α)
    (χ:ℕ→Lp ℝ 2 μ) (A B:α→ℝ) (hA:∀a,0≤A a) (hB:∀a,0≤B a) (N:ℕ)
    (h:∀ᵐa∂μ,∀j≤N,|χ j a-χ 0 a|≤A a+B a):
    ∀ᵐa∂μ,|χ 0 a|≤|(((N+1:ℕ):ℝ)⁻¹•∑j∈Finset.range (N+1),χ j) a|+A a+B a:=by
  let c:=((N+1:ℕ):ℝ)⁻¹
  have hc:0≤c:=by positivity
  have hE:c*((N+1:ℕ):ℝ)=1:=inv_mul_cancel₀ (by positivity)
  filter_upwards [h,Lp.coeFn_smul c (∑j∈Finset.range (N+1),χ j),Lp2_coeRangeSum μ χ (N+1)] with a H h1 h2
  rw [h1,Pi.smul_apply,h2,smul_eq_mul]
  change |χ 0 a|≤|c*∑j∈Finset.range (N+1),χ j a|+A a+B a
  have e:χ 0 a-c*∑j∈Finset.range (N+1),χ j a=c*∑j∈Finset.range (N+1),(χ 0 a-χ j a):=by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_sub,←mul_assoc,hE,one_mul]
  have hD:|χ 0 a-c*∑j∈Finset.range (N+1),χ j a|≤A a+B a:=by
    rw [e,abs_mul,abs_of_nonneg hc]
    calc
      _≤c*∑j∈Finset.range (N+1),|χ 0 a-χ j a|:=mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc
      _≤c*∑j∈Finset.range (N+1),(A a+B a):=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j hj=>by rw [abs_sub_comm];exact H j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))) hc
      _=_:=by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_assoc,hE,one_mul]
  have HH:=abs_sub_le (χ 0 a) (c*∑j∈Finset.range (N+1),χ j a) 0
  simp only [sub_zero] at HH
  linarith
theorem weakEndpointAverage_expected {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    (χ:ℕ→Lp ℝ 2 μ) (A B:α→ℝ) (hA:∀a,0≤A a) (hB:∀a,0≤B a)
    (hAi:Integrable A μ) (hBi:Integrable B μ) (N:ℕ)
    (h:∀ᵐa∂μ,∀j≤N,|χ j a-χ 0 a|≤A a+B a):
    (∫a,|χ 0 a|∂μ)≤‖(((N+1:ℕ):ℝ)⁻¹•∑j∈Finset.range (N+1),χ j)‖+(∫a,A a∂μ)+(∫a,B a∂μ):=by
  let u:=( ((N+1:ℕ):ℝ)⁻¹•∑j∈Finset.range (N+1),χ j)
  have hU:Integrable (fun a=>|u a|) μ:=((Lp.memLp u).integrable (by norm_num)).abs
  have H:=integral_mono_ae ((Lp.memLp (χ 0)).integrable (by norm_num)).abs ((hU.add hAi).add hBi) (weakEndpointAverage_pointwise μ χ A B hA hB N h)
  have hUA:Integrable (fun a=>|u a|+A a) μ:=hU.add hAi
  simp only [Pi.add_apply] at H
  rw [integral_add hUA hBi,integral_add hU hAi] at H
  exact H.trans (add_le_add_right (add_le_add_right (Lp2_expectedAbs_le_norm μ u) _) _)
#print axioms Lp2_expectedAbs_le_norm
#print axioms Lp2_coeRangeSum
#print axioms weakEndpointAverage_pointwise
#print axioms weakEndpointAverage_expected
end
end ASEP1D
