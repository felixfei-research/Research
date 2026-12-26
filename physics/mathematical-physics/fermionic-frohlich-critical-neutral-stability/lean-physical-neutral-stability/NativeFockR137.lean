import NativeFockR136

/-! Actual fixed-N physical form-norm equivalence on the smooth core.
Explicit N-independent stability is also combined across the original
N≥1 theorem. -/
noncomputable section
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι E:Type*}[Fintype ι][DecidableEq ι][NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def integratedOriginalForm (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)(α:ℝ):ℝ:=
  ∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι

def freePhysicalFormNormSq (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E):ℝ:=
  integratedCoreKinetic K ψ+integratedCoreNumber K ψ+integratedCoreMass K ψ

def actualInteractionMassBound (α ε:ℝ)(N:ℕ):ℝ:=
  fixedFormMassCoefficient α (ε/2) N+repulsionMassCoefficient α (ε/2) N

theorem actual_interaction_mass_bound_nonneg (α ε:ℝ)(hα:0≤α)(hε:0<ε)(N:ℕ):
    0≤ actualInteractionMassBound α ε N := by
  have h:=shortHUnitTrace_nonneg fixedRadialH
  have hf:0≤smearEnergy fixedRadialLong:=integral_nonneg (fun _=>sq_nonneg _)
  have hr:=fixed_form_radius_pos α (ε/2) hα (by positivity) N
  have hη:=fixed_form_eta_pos (ε/2) (by positivity) N
  unfold actualInteractionMassBound fixedFormMassCoefficient repulsionMassCoefficient
  positivity

theorem integrated_original_core_split [Nontrivial ι](K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(α:ℝ):
    integratedOriginalForm K ψ α=integratedCoreKinetic K ψ+integratedCoreNumber K ψ+
      √α*integratedPhysicalField K ψ+α*integratedCoreRepulsion K ψ := by
  have hφ:=actual_finite_joint_density_C1 K ψ hs hc
  have hN:=any_core_number_integrable K ψ hs hc
  have hF:Integrable (fun X=>√α*(∑ i,∫ y,physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y))) (particleVolume ι):=
    (integrable_finset_sum _ (fun i _=>fixed_any_particle_coulomb_expectation_integrable _ hφ.1 hφ.2 i)).const_mul _
  have hR:=original_repulsion_integrable_all_smooth K ψ hs hc
  unfold integratedOriginalForm integratedCoreKinetic integratedCoreNumber integratedPhysicalField integratedCoreRepulsion
  rw [original_physical_integral_eq_kinetic_add K ψ hs hc α]
  unfold originalNonkineticForm repulsionWeight
  simp_rw [mul_assoc]
  have h1:=integral_add (hN.add hF) (hR.const_mul α)
  have h2:=integral_add hN hF
  simp only [Pi.add_apply] at h1 h2
  rw [h1,h2,integral_const_mul,integral_const_mul]
  ring

theorem actual_full_interaction_infinitesimal_form_bound (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))(α ε:ℝ)(hα:0≤α)(hε:0<ε):
    |integratedOriginalForm K ψ α-(integratedCoreKinetic K ψ+integratedCoreNumber K ψ)|≤
      ε*(integratedCoreKinetic K ψ+integratedCoreNumber K ψ)+
      actualInteractionMassBound α ε (Fintype.card ι)*integratedCoreMass K ψ := by
  have hM:=integrated_core_mass_nonneg K ψ
  have hT:=integrated_core_kinetic_nonneg K ψ
  have hG:=integrated_core_number_nonneg K ψ
  have hF:=actual_field_infinitesimal_form_bound K ψ hs hc hB α (ε/2) hα (by positivity)
  by_cases hι:Nontrivial ι
  · letI:=hι
    rw [integrated_original_core_split K ψ hs hc α]
    have hR:=actual_repulsion_infinitesimal_form_bound K ψ hs hc α (ε/2) hα (by positivity)
    have hR0:=integrated_repulsion_nonneg K ψ
    rw [show integratedCoreKinetic K ψ+integratedCoreNumber K ψ+√α*integratedPhysicalField K ψ+
      α*integratedCoreRepulsion K ψ-(integratedCoreKinetic K ψ+integratedCoreNumber K ψ)=
      √α*integratedPhysicalField K ψ+α*integratedCoreRepulsion K ψ by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg α),abs_of_nonneg (mul_nonneg hα hR0)]
    unfold actualInteractionMassBound
    nlinarith only [hF,hR,mul_nonneg hε.le hG]
  · letI:Subsingleton ι:=not_nontrivial_iff_subsingleton.mp hι
    unfold integratedOriginalForm
    rw [one_electron_form_integral K ψ hs hc α]
    rw [show integratedCoreKinetic K ψ+integratedCoreNumber K ψ+√α*integratedPhysicalField K ψ-
      (integratedCoreKinetic K ψ+integratedCoreNumber K ψ)=√α*integratedPhysicalField K ψ by ring,
      abs_mul,abs_of_nonneg (Real.sqrt_nonneg α)]
    have hR:0≤repulsionMassCoefficient α (ε/2) (Fintype.card ι):=by unfold repulsionMassCoefficient;positivity
    unfold actualInteractionMassBound
    nlinarith only [hF,mul_nonneg hε.le hT,mul_nonneg hε.le hG,mul_nonneg hR hM]

theorem physical_shifted_form_norm_equivalence (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))(α:ℝ)(hα:0≤α):
    let C:=actualInteractionMassBound α (1/2) (Fintype.card ι)
    (1/2:ℝ)*freePhysicalFormNormSq K ψ≤
      integratedOriginalForm K ψ α+(C+1)*integratedCoreMass K ψ ∧
    integratedOriginalForm K ψ α+(C+1)*integratedCoreMass K ψ≤
      (2*C+2)*freePhysicalFormNormSq K ψ := by
  intro C
  have hC:0≤C:=actual_interaction_mass_bound_nonneg α (1/2) hα (by norm_num) _
  have h:=abs_le.mp (actual_full_interaction_infinitesimal_form_bound K ψ hs hc hB α (1/2) hα (by norm_num))
  have hM:=integrated_core_mass_nonneg K ψ
  have hT:=integrated_core_kinetic_nonneg K ψ
  have hG:=integrated_core_number_nonneg K ψ
  change -((1/2)*(integratedCoreKinetic K ψ+integratedCoreNumber K ψ)+C*integratedCoreMass K ψ)≤_ ∧
    _≤(1/2)*(integratedCoreKinetic K ψ+integratedCoreNumber K ψ)+C*integratedCoreMass K ψ at h
  unfold freePhysicalFormNormSq
  constructor
  · linarith only [h.1,hM]
  · nlinarith only [h.2,hM,hT,hG,mul_nonneg hC hT,mul_nonneg hC hG]

def fullCanonicalStability (KL:ℝ)(q:ℕ):ℝ:=canonicalPhysicalStability KL q+oneElectronStabilityConstant

theorem one_electron_stability_constant_nonneg:0≤ oneElectronStabilityConstant := by
  have h:=shortHUnitTrace_nonneg fixedRadialH
  have hf:0≤smearEnergy fixedRadialLong:=integral_nonneg (fun _=>sq_nonneg _)
  unfold oneElectronStabilityConstant
  positivity

theorem canonical_physical_stability_nonneg (KL:ℝ)(q:ℕ)(hKL:0<KL)(hq:0<q):
    0≤ canonicalPhysicalStability KL q := by
  have hk:=hardyConstant_pos (actual_aggregate_spin_constant_nonneg KL hKL) (by positivity : 0≤(q:ℝ)) (by norm_num : 0<(1/64:ℝ))
  have hC:=canonical_profile_constant_pos
  have hc0:=canonical_radius_coefficient_pos
  unfold canonicalPhysicalStability uniformStabilityConstant
  positivity

local instance (q:ℕ) : InnerProductSpace ℝ (ComplexSpinTensor ι q) := InnerProductSpace.rclikeToReal ℂ _

theorem actual_complex_neutral_frohlich_all_particle_core {q:ℕ}(K:ℕ)
    (ψ:∀ n,(ι→PhysSpace)×Sector n→ComplexSpinTensor ι q)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hP:∀ n≤K,ComplexFermionic (ψ n))(hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))
    (hN:0<Fintype.card ι)(KL α:ℝ)(hKL:0<KL)(hq:0<q)(hα:0<α)
    (hLT:∀ n≤K,∀ σ:Mask ι,OrdinaryMixedStateSpinLT (ProbeIndex σ) (ι→Fin q) n q KL):
    (1/2:ℝ)*integratedCoreKinetic K ψ-
      fullCanonicalStability KL q*(α+α^2)*(Fintype.card ι:ℝ)*integratedCoreMass K ψ
      ≤ integratedOriginalForm K ψ α := by
  have hM:=integrated_core_mass_nonneg K ψ
  have hC:=canonical_physical_stability_nonneg KL q hKL hq
  have hC1:=one_electron_stability_constant_nonneg
  have hN0:0≤(Fintype.card ι:ℝ):=Nat.cast_nonneg _
  have hα0:0≤α+α^2:=by positivity
  by_cases hι:Nontrivial ι
  · letI:=hι
    have h:=actual_complex_spin_neutral_frohlich_canonical_core K ψ hs hc hP hB KL α hKL hq hα hLT
    change (1/2:ℝ)*integratedCoreKinetic K ψ-
      canonicalPhysicalStability KL q*(α+α^2)*(Fintype.card ι:ℝ)*integratedCoreMass K ψ≤ integratedOriginalForm K ψ α at h
    unfold fullCanonicalStability
    linarith only [h,mul_nonneg (mul_nonneg (mul_nonneg hC1 hα0) hN0) hM]
  · letI:Subsingleton ι:=not_nontrivial_iff_subsingleton.mp hι
    have hN1:Fintype.card ι=1:=by
      have h1:=Fintype.card_le_one_iff_subsingleton.mpr (inferInstance:Subsingleton ι)
      omega
    have h:=actual_single_electron_neutral_frohlich K ψ hs hc hB hN1 α hα.le
    unfold fullCanonicalStability integratedOriginalForm
    rw [hN1,Nat.cast_one,mul_one]
    linarith only [h,mul_nonneg (mul_nonneg hC hα0) hM]

end NeutralFrohlichFock
