import NativeFockR103

/-! Actual ultraviolet-free Coulomb expectation equals the split
form, and the integrated corrected shifted form equals it on the
collision-free compact smooth finite-Fock core. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem physical_Coulomb_split (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(X:ι→PhysSpace)(hx:Function.Injective X)(i:ι)(y:PhysSpace):
    physicalCoulombField (X i) y=fixedEll X c0 α i y+shortSActual c0 α i X y := by
  rw [actual_physical_coulomb_field_scale (physicalRadius c0 α i X)
    (actual_short_frame_radius_pos X hx c0 α hc0 hα i)]
  unfold fixedEll shortSActual physicalRadius scaledShortProfile
  dsimp only
  rw [unit_radial_split actualUnitCutoff]
  unfold fixedRadialLong fixedRadialShort
  ring

def originalPhysicalForm (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)(X:ι→PhysSpace)(α:ℝ):ℝ :=
  physicalLocalKinetic K (coreElectronicPartial ψ X)+
  unshiftedNumberActual K (fun n z=>ψ n (X,z))+
  Real.sqrt α*(∑ i,∫ y,physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y))+
  α*(∑ i,∑ j∈Finset.univ.erase i,(dist (X i) (X j))⁻¹)*jointFockMass K ψ X

theorem original_physical_form_split_eq (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))
    (X:ι→PhysSpace)(hx:Function.Injective X)(c0 α:ℝ)(hc0:0<c0)(hα:0<α):
    originalPhysicalForm K ψ X α=originalSplitForm K ψ X c0 α := by
  let u:∀ n,Sector n→E:=fun n z=>ψ n (X,z)
  let φ:=finiteDensityJoint K ψ
  have hu(n:ℕ)(hn:n≤K):MemLp (u n) 2 (ν n):=by
    simpa [u,ν,particleVolume_eq_volume] using joint_slice_memLp (ψ n) (hs n hn).continuous (hc n hn) X
  have hφ:=actual_finite_joint_density_C1 K ψ hs hc
  obtain ⟨B,hB0,hb,_⟩:=compact_test_bounds_generic φ hφ.1 hφ.2
  have hcont:Continuous (fun y=>φ (X,y)):=hφ.1.continuous.comp (by fun_prop)
  have hS(i:ι):Integrable (fun y=>shortSActual c0 α i X y*φ (X,y)) volume :=
    integrable_mul_bounded (shortSActual_integrable c0 α hc0 hα X hx i) hcont.aestronglyMeasurable B (fun y=>hb (X,y))
  have hL(i:ι):Integrable (fun y=>fixedEll X c0 α i y*φ (X,y)) volume :=
    actual_field_smeared_integrable K u _ (fixedEll_memLp c0 α hc0 hα X hx i) hu
  have h1(i:ι):(∫ y,physicalCoulombField (X i) y*φ (X,y))=
      (∫ y,fixedEll X c0 α i y*φ (X,y))+(∫ y,shortSActual c0 α i X y*φ (X,y)):=by
    simp_rw [physical_Coulomb_split c0 α hc0 hα X hx i,add_mul]
    exact integral_add (hL i) (hS i)
  have h2:fieldExpectationActual K (fixedLongShift X c0 α) u=
      Real.sqrt α*(∑ i,∫ y,fixedEll X c0 α i y*φ (X,y)):=by
    rw [physical_finiteField_density K _ u (actual_fixedLongShift_memLp X hx c0 α hc0 hα) hu (fun n hn=>hB n hn X)]
    unfold fixedLongShift
    change (∫ y,Real.sqrt α*(∑ i,fixedEll X c0 α i y)*φ (X,y))=_
    simp_rw [mul_assoc,Finset.sum_mul,integral_const_mul,integral_finset_sum _ (fun i _=>hL i)]
  unfold originalPhysicalForm originalSplitForm
  change physicalLocalKinetic K (coreElectronicPartial ψ X)+unshiftedNumberActual K u+
      Real.sqrt α*(∑ i,∫ y,physicalCoulombField (X i) y*φ (X,y))+_=
    physicalLocalKinetic K (coreElectronicPartial ψ X)+unshiftedNumberActual K u+
      fieldExpectationActual K (fixedLongShift X c0 α) u+
      Real.sqrt α*(∑ i,∫ y,φ (X,y)*shortSActual c0 α i X y)+_
  rw [h2]
  simp_rw [h1,Finset.sum_add_distrib,mul_comm (φ (X,_)) (shortSActual c0 α _ X _)]
  ring

theorem core_integrated_physical_form_identity
    (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))
    (δ S c0 α:ℝ)(hδ:0<δ)(hS:0<S)(hc0:0<c0)(hα:0<α)
    (hsep:∀ X∈tsupport (jointFockMass K ψ),∀ i j:ι,i≠j→4*δ≤dist (X i) (X j))
    (hwin:∀ X∈tsupport (jointFockMass K ψ),∀ i:ι,‖X i‖+globalRadius c0 α≤S/4)
    (hInt:Integrable (fun X=>originalPhysicalForm K ψ X α) (particleVolume ι)):
    Integrable (fun X=>coreCorrectedShiftedForm K ψ X c0 α) (particleVolume ι) ∧
      (∫ X,coreCorrectedShiftedForm K ψ X c0 α ∂particleVolume ι)=
      (∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι) := by
  let P:=jointFockMass K ψ
  have hP:=actual_fock_mass_C1 K ψ hs hc
  have h1(i:ι):=actual_fock_short_IBP_integrated K ψ hs hc hB c0 α hc0 hα i
  have h2:=actual_scalar_cross_IBP_sum_integral_zero P hP.1 hP.2.1 δ S c0 α hδ hS hc0 hα hsep hwin
  let A:=fun X:ι→PhysSpace=>Real.sqrt α*(∑ i,finiteLocalShortIBP K ψ c0 α i X)
  let B:=fun X:ι→PhysSpace=>2*α*(∑ i,∑ j∈Finset.univ.erase i,crossScalarIBP P c0 α i j X)
  have hA:Integrable A (particleVolume ι):=(integrable_finset_sum _ (fun i _=>(h1 i).1)).const_mul _
  have hB':Integrable B (particleVolume ι):=h2.1.const_mul _
  have hA0:(∫ X,A X ∂particleVolume ι)=0:=by
    unfold A
    rw [integral_const_mul,integral_finset_sum _ (fun i _=>(h1 i).1)]
    simp_rw [(fun i=>(h1 i).2)]
    simp
  have hB0:(∫ X,B X ∂particleVolume ι)=0:=by
    unfold B
    rw [integral_const_mul,h2.2,mul_zero]
  have hEq:(fun X=>originalPhysicalForm K ψ X α+A X+B X)=ᵐ[particleVolume ι]
    (fun X=>coreCorrectedShiftedForm K ψ X c0 α):=by
    filter_upwards [particleVolume_ae_regular_radii (ι:=ι) c0 α] with X hX
    have H:=core_physical_form_IBP_identity K ψ hs hc hB X hX.1 c0 α hc0 hα
    rw [original_physical_form_split_eq K ψ hs hc hB X hX.1 c0 α hc0 hα]
    exact H.symm
  have hI:= (hInt.add hA).add hB'
  refine ⟨hI.congr hEq,?_⟩
  rw [←integral_congr_ae hEq]
  change (∫ X,((fun X=>originalPhysicalForm K ψ X α)+A+B) X ∂particleVolume ι)=_
  have H:=integral_add (hInt.add hA) hB'
  have H2:=integral_add hInt hA
  simp only [Pi.add_apply] at H H2
  simp only [Pi.add_apply]
  rw [H,H2,hA0,hB0,add_zero,add_zero]

end NeutralFrohlichFock
