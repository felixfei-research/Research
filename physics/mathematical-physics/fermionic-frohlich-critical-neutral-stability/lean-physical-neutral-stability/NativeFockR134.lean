import NativeFockR133

/-! The missing N=1 case of the original theorem, now for actual
complex/real arbitrary finite spin (no fermion exclusion is needed).
It uses the physical fixed-radius infinitesimal field estimate and
explicit alpha-polynomial constant. -/
noncomputable section
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def oneElectronStabilityConstant:ℝ:=
  4*shortHUnitTrace fixedRadialH+512*(shortHUnitTrace fixedRadialH+1)*smearEnergy fixedRadialLong

theorem one_electron_radius_eq (α:ℝ)(hα:0≤α):
    fixedFormRadius α (1/2) 1=1/(64*(α+1)*(shortHUnitTrace fixedRadialH+1)) := by
  unfold fixedFormRadius
  have hH:=shortHUnitTrace_nonneg fixedRadialH
  have h1:0<α+1:=by positivity
  have h2:0<shortHUnitTrace fixedRadialH+1:=by positivity
  field_simp [h1.ne',h2.ne']
  norm_num <;> ring

theorem one_electron_mass_coeff_bound (α:ℝ)(hα:0≤α):
    fixedFormMassCoefficient α (1/2) 1≤oneElectronStabilityConstant*(α+α^2) := by
  let H:=shortHUnitTrace fixedRadialH
  let F:=smearEnergy fixedRadialLong
  let r:=1/(64*(α+1)*(H+1))
  have hH:0≤H:=shortHUnitTrace_nonneg fixedRadialH
  have hF:0≤F:=integral_nonneg (fun _=>sq_nonneg _)
  have hD:0<64*(α+1)*(H+1):=by positivity
  have hr:r≤1:=by
    unfold r
    apply (div_le_iff₀ hD).mpr
    nlinarith only [hα,hH,mul_nonneg hα hH]
  have hrInv:r⁻¹=64*(α+1)*(H+1):=by unfold r;rw [one_div,inv_inv]
  unfold fixedFormMassCoefficient
  rw [one_electron_radius_eq α hα]
  unfold oneElectronStabilityConstant
  norm_num only [Nat.cast_one]
  change α/(1/2)*(2*r*H*(1:ℝ))+(α/fixedFormLongEta (1/2) 1)*r⁻¹*F*(1:ℝ)≤(4*H+512*(H+1)*F)*(α+α^2)
  rw [hrInv]
  norm_num [fixedFormLongEta]
  have hE:α/(1/2)*(2*r*H)≤4*α*H:=by
    have h:=mul_le_mul_of_nonneg_left hr (show 0≤4*α*H by positivity)
    nlinarith
  nlinarith only [hE,mul_nonneg (show 0≤4*H by positivity) (sq_nonneg α)]

theorem single_electron_repulsion_zero [Subsingleton ι](X:ι→PhysSpace):
    (∑ i,∑ j∈Finset.univ.erase i,(dist (X i) (X j))⁻¹)=0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j hj
  exact ((Finset.mem_erase.mp hj).1 (Subsingleton.elim j i)).elim

theorem one_electron_form_integral [Subsingleton ι](K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(α:ℝ):
    (∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι)=
      integratedCoreKinetic K ψ+integratedCoreNumber K ψ+√α*integratedPhysicalField K ψ := by
  have hφ:=actual_finite_joint_density_C1 K ψ hs hc
  have hT:=any_core_kinetic_integrable K ψ hs hc
  have hN:=any_core_number_integrable K ψ hs hc
  have hF:Integrable (fun X=>√α*(∑ i,∫ y,physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y))) (particleVolume ι):=
    (integrable_finset_sum _ (fun i _=>fixed_any_particle_coulomb_expectation_integrable _ hφ.1 hφ.2 i)).const_mul _
  unfold originalPhysicalForm
  simp_rw [single_electron_repulsion_zero,mul_zero,zero_mul,add_zero]
  have h1:=integral_add (hT.add hN) hF
  have h2:=integral_add hT hN
  simp only [Pi.add_apply] at h1 h2
  rw [h1,h2,integral_const_mul]
  rfl

theorem actual_single_electron_neutral_frohlich (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))(hN:Fintype.card ι=1)
    (α:ℝ)(hα:0≤α):
    (1/2:ℝ)*integratedCoreKinetic K ψ-oneElectronStabilityConstant*(α+α^2)*integratedCoreMass K ψ
      ≤ (∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι) := by
  letI:Subsingleton ι:=Fintype.card_le_one_iff_subsingleton.mp hN.le
  have hf:=actual_field_infinitesimal_form_bound K ψ hs hc hB α (1/2) hα (by norm_num)
  rw [hN] at hf
  have hM:=integrated_core_mass_nonneg K ψ
  have hG:=integrated_core_number_nonneg K ψ
  have h:=mul_le_mul_of_nonneg_right (one_electron_mass_coeff_bound α hα) hM
  have hAbs:=mul_le_mul_of_nonneg_left (neg_abs_le (integratedPhysicalField K ψ)) (Real.sqrt_nonneg α)
  rw [one_electron_form_integral K ψ hs hc α]
  linarith only [hf,hM,hG,h,hAbs]

end NeutralFrohlichFock
