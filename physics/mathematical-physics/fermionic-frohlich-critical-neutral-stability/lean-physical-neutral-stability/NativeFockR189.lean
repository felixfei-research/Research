import NativeFockR188
noncomputable section
set_option maxHeartbeats 2200000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]

theorem physical_momentum_schwartz_pair (u v:𝓢(V,ℂ)):
    (∫k:V,starRingEnd ℂ (physicalMomentumSchwartz u k)*physicalMomentumSchwartz v k)=
      ∫x:V,starRingEnd ℂ (u x)*v x:=by
  let d:=physicalDilationFactor V physicalMomentumScale
  let r:=physicalMomentumScale
  have hr:=physical_momentum_scale_pos
  let G:=fun k:V=>starRingEnd ℂ (𝓕 (u:V→ℂ) k)*𝓕 (v:V→ℂ) k
  have H(k:V):starRingEnd ℂ (physicalMomentumSchwartz u k)*physicalMomentumSchwartz v k=(d^2:ℝ)•G (r•k):=by
    rw [physical_momentum_schwartz_apply,physical_momentum_schwartz_apply]
    unfold physicalMomentumTransform G
    simp only [Complex.real_smul,map_mul,Complex.conj_ofReal,Complex.ofReal_pow]
    change _=_
    ring
  simp_rw [H]
  rw [integral_smul,Measure.integral_comp_smul_of_nonneg volume G r (hR:=hr.le),smul_smul,physical_dilation_factor_sq hr,
    mul_inv_cancel₀ (pow_pos hr _).ne',one_smul]
  have huF:Integrable (𝓕 (u:V→ℂ)) volume:=((SchwartzMap.fourierTransformCLE ℂ) u).integrable
  have huC:Integrable (fun k=>starRingEnd ℂ (𝓕 (u:V→ℂ) k)) volume:=Complex.conjCLE.toContinuousLinearMap.integrable_comp huF
  have Hpair:=physical_fourier_pairing (v:V→ℂ) (fun k=>starRingEnd ℂ (𝓕 (u:V→ℂ) k)) v.integrable huC
  simp_rw [physical_fourier_conjugate _ huF] at Hpair
  rw [Continuous.fourier_inversion u.continuous u.integrable huF] at Hpair
  unfold G
  simpa only [mul_comm] using Hpair

theorem physical_momentum_coulomb_conj (a k:PhysSpace):
    physicalMomentumCoulombKernel (-a) k=starRingEnd ℂ (physicalMomentumCoulombKernel a k):=by
  unfold physicalMomentumCoulombKernel
  rw [map_mul,Complex.conj_ofReal,←Complex.exp_conj]
  congr 2
  simp [map_mul,Complex.conj_I,Complex.conj_ofReal,inner_neg_left]

/-- Actual normalized distribution pairing in the direction needed for
creation/annihilation, with the correct conjugated momentum kernel. -/
theorem physical_coulomb_schwartz_momentum_pairing (a:PhysSpace)(f:𝓢(PhysSpace,ℂ)):
    (∫x:PhysSpace,physicalCoulombField a x•f x)=
      ∫k:PhysSpace,starRingEnd ℂ (physicalMomentumCoulombKernel a k)*physicalMomentumSchwartz f k:=by
  have H:=physical_coulomb_momentum_distribution (-a) (physicalMomentumSchwartz f)
  have hpoint(x:PhysSpace):physicalOneMomentumTransform (physicalMomentumSchwartz f) x=f (-x):=by
    change physicalMomentumTransform (physicalMomentumSchwartz f) x=_
    rw [←physical_momentum_schwartz_apply]
    simpa only [neg_neg] using physical_momentum_schwartz_double_neg f (-x)
  simp_rw [hpoint,physical_momentum_coulomb_conj] at H
  rw [←H]
  let F:=fun x:PhysSpace=>physicalCoulombField a x•f x
  have hN:∀x:PhysSpace,physicalCoulombField (-a) x•f (-x)=F (-x):=by
    intro x
    unfold F physicalCoulombField
    rw [sub_neg_eq_add,show -x-a= -(x+a) by abel,norm_neg]
  simp_rw [hN]
  exact (integral_neg_eq_self (μ:=volume) F).symm

end NeutralFrohlichFock
