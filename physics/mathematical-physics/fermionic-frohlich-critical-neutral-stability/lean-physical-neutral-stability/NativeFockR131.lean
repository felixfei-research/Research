import NativeFockR130

/-! All-particle fixed-radius split of the physical phonon field.
The original UV-free φ integral is exactly the sum of genuine
long smearing and short electronic commutator pairing, even for
one electron. -/
noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

theorem fixed_any_particle_coulomb_expectation_integrable (φ:(ι→PhysSpace)×PhysSpace→ℝ)
    (hφ:ContDiff ℝ 1 φ)(hc:HasCompactSupport φ)(i:ι):
    Integrable (fun X=>∫ y,physicalCoulombField (X i) y*φ (X,y)) (particleVolume ι) := by
  obtain ⟨C,hC,hb,_⟩:=compact_test_bounds_generic φ hφ hc
  obtain ⟨R,hR⟩:=hc.isCompact.isBounded.subset_closedBall (0:(ι→PhysSpace)×PhysSpace)
  let M:=2*max 0 R+1
  have hM:0<M:=by unfold M;positivity
  let G:=fun X:ι→PhysSpace=>∫ z,physicalCoulombField 0 z*φ (X,z+X i)
  have h0 (X:ι→PhysSpace): (∫ y,physicalCoulombField (X i) y*φ (X,y))=G X := by
    unfold G
    have h:=integral_sub_right_eq_self (μ:=(volume:Measure PhysSpace))
      (fun z=>physicalCoulombField 0 z*φ (X,z+X i)) (X i)
    simpa [physicalCoulombField,sub_add_cancel] using h
  let B:PhysSpace→ℝ:=(closedBall (0:PhysSpace) M).indicator (fun z=>C*physicalCoulombField 0 z)
  have hB:Integrable B volume:=by
    rw [show B=(closedBall (0:PhysSpace) M).indicator (fun z=>C*physicalCoulombField 0 z) from rfl,
      integrable_indicator_iff measurableSet_closedBall]
    exact (physical_coulomb_unit_core_integrable M hM).const_mul C
  have hF:∀ X:ι→PhysSpace,AEStronglyMeasurable (fun z=>physicalCoulombField 0 z*φ (X,z+X i)) volume:=by
    intro X
    have hf:Measurable (physicalCoulombField 0):=by unfold physicalCoulombField;fun_prop
    exact hf.aestronglyMeasurable.mul (hφ.continuous.comp (by fun_prop)).aestronglyMeasurable
  have hdom:∀ X:ι→PhysSpace,∀ᵐ z∂(volume:Measure PhysSpace),‖physicalCoulombField 0 z*φ (X,z+X i)‖≤B z:=by
    intro X
    apply Eventually.of_forall
    intro z
    by_cases hz:z∈closedBall (0:PhysSpace) M
    · rw [show B z=C*physicalCoulombField 0 z from indicator_of_mem hz _,norm_mul,Real.norm_eq_abs,
        abs_of_nonneg (show 0≤physicalCoulombField 0 z by unfold physicalCoulombField;positivity),mul_comm C]
      exact mul_le_mul_of_nonneg_left (hb _) (by unfold physicalCoulombField;positivity)
    · have hzero:φ (X,z+X i)=0:=by
        by_contra H
        have HH:=hR (subset_tsupport _ H)
        rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at HH
        have hXi:‖X i‖≤‖X‖:=by simpa using dist_le_pi_dist X (0:ι→PhysSpace) i
        have hzz:‖z‖≤‖z+X i‖+‖X i‖:=by simpa using norm_sub_le (z+X i) (X i)
        apply hz
        rw [mem_closedBall,dist_zero_right]
        unfold M
        linarith only [HH.1,HH.2,hXi,hzz,le_max_right 0 R]
      rw [show B z=0 from indicator_of_notMem hz _,hzero,mul_zero,norm_zero]
  have hcont:Continuous G := continuous_of_dominated hF hdom hB
    (Eventually.of_forall fun z=>continuous_const.mul (hφ.continuous.comp (by fun_prop)))
  have hcompact:HasCompactSupport G:=by
    apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst)
    intro X hX
    by_contra H
    have hz(z:PhysSpace):φ (X,z+X i)=0:=by
      by_contra hh
      exact H ⟨_,subset_tsupport _ hh,rfl⟩
    exact hX (by simp [G,hz])
  simp_rw [h0]
  exact hcont.integrable_of_hasCompactSupport hcompact


def fixedFockShortPair (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (r:ℝ)(i:ι)(l:Fin 3)(X:ι→PhysSpace):ℝ:=
  2*physical_pairing K (fixedRadiusH r i l X) 0
    (fun n=>jointPartial (ψ n) X (electronicDirection i (physBasis l))) (fun n z=>ψ n (X,z))

def fixedFockLongExpectation (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (r:ℝ)(i:ι)(X:ι→PhysSpace):ℝ:=
  fieldExpectationActual K (fixedRadiusL r i X) (fun n z=>ψ n (X,z))

theorem fixed_fock_short_pair_integrable (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))(r:ℝ)(hr:0<r)(i:ι):
    Integrable (fun X=>∫ y,fixedRadiusS r i X y*finiteDensityJoint K ψ (X,y)) (particleVolume ι)∧
    (∀ l,Integrable (fixedFockShortPair K ψ r i l) (particleVolume ι))∧
    (∫ X,(∫ y,fixedRadiusS r i X y*finiteDensityJoint K ψ (X,y)) ∂particleVolume ι)=
      ∑ l:Fin 3,∫ X,fixedFockShortPair K ψ r i l X ∂particleVolume ι := by
  have hφ:=actual_finite_joint_density_C1 K ψ hs hc
  have H:=fixed_short_integrated_identity (finiteDensityJoint K ψ) hφ.1 hφ.2 r hr i
  have hEq(l:Fin 3)(X:ι→PhysSpace):
      (∫ y,fixedRadiusH r i l X y*fderiv ℝ (finiteDensityJoint K ψ) (X,y) (electronicDirection i (physBasis l),0))=
      fixedFockShortPair K ψ r i l X :=
    actual_smeared_density_electronic_derivative K ψ hs hc hB X (electronicDirection i (physBasis l))
      (fixedRadiusH r i l X) (fixed_radius_H_memLp r hr i X l)
  simp_rw [hEq] at H
  exact H

theorem fixed_fock_coulomb_split_at (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))(r:ℝ)(hr:0<r)(i:ι)(X:ι→PhysSpace):
    (∫ y,physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y))=
      (∫ y,fixedRadiusS r i X y*finiteDensityJoint K ψ (X,y))+fixedFockLongExpectation K ψ r i X := by
  let φ:=finiteDensityJoint K ψ
  have hφ:=actual_finite_joint_density_C1 K ψ hs hc
  have hφX:ContDiff ℝ 1 (fun y=>φ (X,y)):=hφ.1.comp (by fun_prop)
  have hS:= (actual_scaled_fixed_radial_weak_pairing r hr (X i) (fun y=>φ (X,y)) hφX).1
  simp_rw [mul_comm (φ (X,_)) _,←show fixedRadiusS r i X=scaledShortProfile r ((r⁻¹)^2) fixedRadialShort (X i) from rfl] at hS
  let f:=fixedRadiusL r i X
  let u:∀ n,Sector n→E:=fun n z=>ψ n (X,z)
  have hu(n:ℕ)(hn:n≤K):MemLp (u n) 2 (ν n):=joint_slice_memLp (μ:=ν n) (ψ n) (hs n hn).continuous (hc n hn) X
  have hf:=fixed_radius_L_memLp r hr i X
  have hL:Integrable (fun y=>f y*φ (X,y)) volume:=actual_field_smeared_integrable K u f hf hu
  have hE:=physical_finiteField_density K f u hf hu (fun n hn=>hB n hn X)
  simp_rw [fixed_radius_coulomb_split r hr i X,add_mul]
  rw [integral_add hL hS]
  unfold fixedFockLongExpectation
  exact (add_comm _ _).trans (by rw [hE]; rfl)

theorem fixed_fock_long_expectation_integrable (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))(r:ℝ)(hr:0<r)(i:ι):
    Integrable (fixedFockLongExpectation K ψ r i) (particleVolume ι) := by
  have hφ:=actual_finite_joint_density_C1 K ψ hs hc
  have hI:=fixed_any_particle_coulomb_expectation_integrable _ hφ.1 hφ.2 i
  have hS:=(fixed_fock_short_pair_integrable K ψ hs hc hB r hr i).1
  apply (hI.sub hS).congr
  apply Eventually.of_forall
  intro X
  simp only [Pi.sub_apply]
  linarith only [fixed_fock_coulomb_split_at K ψ hs hc hB r hr i X]

def integratedPhysicalField (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E):ℝ:=
  ∫ X,(∑ i,∫ y,physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y)) ∂particleVolume ι

theorem fixed_fock_integrated_field_split (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))(r:ℝ)(hr:0<r):
    integratedPhysicalField K ψ=
      (∑ i:ι,∑ l:Fin 3,∫ X,fixedFockShortPair K ψ r i l X ∂particleVolume ι)+
      (∑ i:ι,∫ X,fixedFockLongExpectation K ψ r i X ∂particleVolume ι) := by
  have hφ:=actual_finite_joint_density_C1 K ψ hs hc
  unfold integratedPhysicalField
  rw [integral_finset_sum _ (fun i _=>fixed_any_particle_coulomb_expectation_integrable _ hφ.1 hφ.2 i)]
  have he(i:ι):(∫ X,(∫ y,physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y)) ∂particleVolume ι)=
      (∑ l:Fin 3,∫ X,fixedFockShortPair K ψ r i l X ∂particleVolume ι)+
      (∫ X,fixedFockLongExpectation K ψ r i X ∂particleVolume ι):=by
    simp_rw [fixed_fock_coulomb_split_at K ψ hs hc hB r hr i]
    rw [integral_add (fixed_fock_short_pair_integrable K ψ hs hc hB r hr i).1
      (fixed_fock_long_expectation_integrable K ψ hs hc hB r hr i),(fixed_fock_short_pair_integrable K ψ hs hc hB r hr i).2.2]
  simp_rw [he,Finset.sum_add_distrib]

end NeutralFrohlichFock
