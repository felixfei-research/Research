import FrohlichActualDensityTonelli
import FrohlichActualDensityRegularity
noncomputable section
set_option maxHeartbeats 900000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace Interval
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {κ S:Type*}[Fintype κ][DecidableEq κ][Fintype S]

def actualOrdinarySpinLTConstant:ℝ:=(32*(4*actualLTKernelMass)^(2/3:ℝ)*Real.log 2)⁻¹

theorem actual_ordinary_spin_LT_constant_pos:0<actualOrdinarySpinLTConstant:=by
  have hm:0<actualLTKernelMass:=actual_lt_kernel_sq_pos
  exact inv_pos.mpr (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity :0<4*actualLTKernelMass) _))
    (Real.log_pos (by norm_num)))

/-- Ordinary finite-spin mixed-state kinetic Lieb--Thirring on the
actual Hilbert wave, with a universal (nonsharp) strictly positive
constant. Derived in real space from the rank-one Pauli estimate and
the integrated central second difference; no Fourier or LT premise. -/
theorem actual_ordinary_mixed_spin_LT {n q:ℕ}(hq:0<q):
    OrdinaryMixedStateSpinLT κ S n q actualOrdinarySpinLTConstant:=by
  intro labels u hu hc hf hn
  let K:=∑ i:κ,actualParticleKinetic u i
  have hKi(i:κ):0≤actualParticleKinetic u i:=Finset.sum_nonneg (fun _ _=>integral_nonneg (fun _=>sq_nonneg _))
  have hK:0≤K:=Finset.sum_nonneg (fun i _=>hKi i)
  let B:ℝ:=(q:ℝ)*actualLTKernelMass
  have hq':0<(q:ℝ):=by exact_mod_cast hq
  have hm:0<actualLTKernelMass:=actual_lt_kernel_sq_pos
  have hB:0<B:=mul_pos hq' hm
  have hrho(x:PhysSpace):0≤ordinaryParticleDensity u x:=Finset.sum_nonneg (fun i _=>actual_slice_mass_nonneg _ i x)
  have hhigh(x:PhysSpace)(r:ℝ):0≤actualLTHighDensity u r x:=Finset.sum_nonneg (fun i _=>actual_slice_mass_nonneg _ i x)
  have hlow(x:PhysSpace)(r:ℝ):0≤actualLTLowDensity u r x:=Finset.sum_nonneg (fun i _=>actual_slice_mass_nonneg _ i x)
  have hpoint(x:PhysSpace):
      ENNReal.ofReal ((ordinaryParticleDensity u x)^(5/3:ℝ)/(32*(4*B)^(2/3:ℝ)))≤
      ∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal ((r⁻¹)^3*actualLTHighDensity u r x):=by
    apply actual_scale_density_lower _ B (hrho x) hB (fun r=>actualLTHighDensity u r x)
      (fun r=>actualLTLowDensity u r x) (fun r _=>hhigh x r) (fun r _=>hlow x r)
    · intro r hr
      exact actual_scaled_pauli_bound labels u hu.continuous hc hf hn r hr x
    · intro r _
      exact actual_density_triangle u hu.continuous hc r x
  have H: (∫⁻ x:PhysSpace,ENNReal.ofReal ((ordinaryParticleDensity u x)^(5/3:ℝ)/(32*(4*B)^(2/3:ℝ))))≤
      ENNReal.ofReal (Real.log 2*K):=by
    refine (lintegral_mono hpoint).trans ?_
    rw [actual_weighted_high_density_total u hu.continuous hc]
    have Hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>actual_high_scale_energy_bound u hu hc i)
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (Real.log_nonneg (by norm_num)) (hKi i)),←Finset.mul_sum] at Hsum
    exact Hsum
  have hI:Integrable (fun x=>ordinaryParticleDensity u x^(5/3:ℝ)) volume:=
    actual_ordinary_density_integrable_rpow u hu.continuous hc (5/3:ℝ) (by norm_num)
  have hden:0<32*(4*B)^(2/3:ℝ):=mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hi:=hI.div_const (32*(4*B)^(2/3:ℝ))
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
    (fun x=>div_nonneg (Real.rpow_nonneg (hrho x) _) hden.le)),integral_div] at H
  have Hreal: (∫ x,ordinaryParticleDensity u x^(5/3:ℝ))/(32*(4*B)^(2/3:ℝ))≤Real.log 2*K:=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.log_nonneg (by norm_num)) hK)).mp H
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  have hscale:(4*B)^(2/3:ℝ)=(4*actualLTKernelMass)^(2/3:ℝ)*(q:ℝ)^(2/3:ℝ):=by
    have he:4*B=(4*actualLTKernelMass)*(q:ℝ):=by unfold B;ring
    rw [he,Real.mul_rpow (by positivity :0≤4*actualLTKernelMass) hq'.le]
  rw [hscale] at Hreal hden
  have h0:0<(q:ℝ)^(2/3:ℝ):=Real.rpow_pos_of_pos hq' _
  have h1:0<(4*actualLTKernelMass)^(2/3:ℝ):=Real.rpow_pos_of_pos (by positivity) _
  change (actualOrdinarySpinLTConstant/(q:ℝ)^(2/3:ℝ))*(∫ x,ordinaryParticleDensity u x^(5/3:ℝ))≤K
  have hE:actualOrdinarySpinLTConstant/(q:ℝ)^(2/3:ℝ)=
      (32*((4*actualLTKernelMass)^(2/3:ℝ)*(q:ℝ)^(2/3:ℝ))*Real.log 2)⁻¹:=by
    unfold actualOrdinarySpinLTConstant
    field_simp [h0.ne',h1.ne',hlog.ne']
  rw [hE]
  have H2:= (div_le_iff₀ hden).mp Hreal
  rw [←div_eq_inv_mul]
  apply (div_le_iff₀ (mul_pos hden hlog)).2
  nlinarith only [H2]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_ordinary_spin_LT_constant_pos
#print axioms NeutralFrohlichFock.actual_ordinary_mixed_spin_LT
