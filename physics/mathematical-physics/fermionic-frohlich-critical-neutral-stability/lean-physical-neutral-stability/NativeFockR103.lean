import NativeFockR102

/-! Corrected physical form identity: every signed cross term and
self scalar is explicitly placed. The difference between the original
split Hamiltonian and the corrected shifted form is a sum of actual
short and off-diagonal long scalar IBP densities. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem core_comm_expansion (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))
    (X:ι→PhysSpace)(hx:Function.Injective X)(c0 α:ℝ)(hc0:0<c0)(hα:0<α):
    -physicalCommTerm K X c0 α fixedRadialH (fixedLongShift X c0 α)
      (fun n z=>ψ n (X,z)) (fun i l n z=> -coreElectronicPartial ψ X i l n z)=
    Real.sqrt α*(∑ i,∑ l:Fin 3,2*physical_pairing K (shortHActual c0 α i l X) 0
      (coreElectronicPartial ψ X i l) (fun n z=>ψ n (X,z)))+
    2*α*(∑ i,∑ l:Fin 3,fderiv ℝ (jointFockMass K ψ) X (electronicDirection i (physBasis l))*
      (∫ y,shortHActual c0 α i l X y*actualEllSum c0 α X y)) := by
  let p:=coreElectronicPartial ψ X
  let u:∀ n,Sector n→E:=fun n z=>ψ n (X,z)
  let L:=fixedLongShift X c0 α
  have hu (n:ℕ)(hn:n≤K):MemLp (u n) 2 (ν n):=by
    simpa [u,ν,particleVolume_eq_volume] using joint_slice_memLp (ψ n) (hs n hn).continuous (hc n hn) X
  have hp(i:ι)(l:Fin 3)(n:ℕ)(hn:n≤K):MemLp (p i l n) 2 (ν n):=by
    simpa [p,coreElectronicPartial,ν,particleVolume_eq_volume] using
      joint_partial_memLp (ψ n) (hs n hn) (hc n hn) X (electronicDirection i (physBasis l))
  have hBp(i:ι)(l:Fin 3)(n:ℕ)(hn:n≤K):Bosonic (p i l n):=
    joint_partial_bosonic (ψ n) (hs n hn) (hB n hn) X (electronicDirection i (physBasis l))
  have hmass:= (actual_fock_mass_C1 K ψ hs hc).2.2
  unfold physicalCommTerm
  change -(∑ i,∑ l:Fin 3,2*Real.sqrt α*physical_pairing K (shortHActual c0 α i l X)
    (scalarOverlap (shortHActual c0 α i l X) L) (fun n z=> -p i l n z) u)=_
  simp_rw [cross_pair_neg,mul_neg,Finset.sum_neg_distrib,neg_neg]
  have he(i:ι)(l:Fin 3):
      2*Real.sqrt α*physical_pairing K (shortHActual c0 α i l X)
        (scalarOverlap (shortHActual c0 α i l X) L) (p i l) u =
      Real.sqrt α*(2*physical_pairing K (shortHActual c0 α i l X) 0 (p i l) u)+
      2*α*(fderiv ℝ (jointFockMass K ψ) X (electronicDirection i (physBasis l))*
        (∫ y,shortHActual c0 α i l X y*actualEllSum c0 α X y)) := by
    rw [actual_cross_pair_shift_difference K _ _ _ _ (shortHActual_memLp X hx c0 α hc0 hα i l)
      (hp i l) hu (hBp i l),hmass]
    unfold L
    rw [actual_scalar_overlap_with_shift]
    change _=Real.sqrt α*(2*physical_pairing K (shortHActual c0 α i l X) 0 (p i l) u)+
      2*α*( (2*∑ n∈Finset.range (K+1),pairEnergy (p i l n) (u n))*
        (∫ y,shortHActual c0 α i l X y*actualEllSum c0 α X y))
    ring_nf
    rw [Real.sq_sqrt hα.le]
    ring
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum]
  rfl

theorem core_res_expansion (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))
    (X:ι→PhysSpace)(hx:Function.Injective X)(c0 α:ℝ)(hc0:0<c0)(hα:0<α):
    physicalResTerm K X c0 α (fixedSelfRadiusDerivative X c0 α) fixedRadialD (fixedLongShift X c0 α) (fun n z=>ψ n (X,z))=
      Real.sqrt α*(∑ i,∑ l:Fin 3,actualParticleRadiusDerivative X c0 α i i l*
        (∫ y,shortDActual c0 α i l X y*finiteDensityJoint K ψ (X,y)))+
      2*α*jointFockMass K ψ X*(∫ y,actualResidSum c0 α X y*actualEllSum c0 α X y) := by
  let u:∀ n,Sector n→E:=fun n z=>ψ n (X,z)
  have hu (n:ℕ)(hn:n≤K):MemLp (u n) 2 (ν n):=by
    simpa [u,ν,particleVolume_eq_volume] using joint_slice_memLp (ψ n) (hs n hn).continuous (hc n hn) X
  unfold physicalResTerm
  change Real.sqrt α*physical_field_pair K (actualResidSum c0 α X)
      (scalarOverlap (actualResidSum c0 α X) (fixedLongShift X c0 α)) u=_
  rw [physical_field_expectation_square K _ _ u (actual_resid_sum_memLp c0 α hc0 hα X hx) hu (fun n hn=>hB n hn X),
    actual_resid_field_expectation K u hu (fun n hn=>hB n hn X) c0 α hc0 hα X hx,actual_scalar_overlap_with_shift]
  change _=Real.sqrt α*(∑ i,∑ l:Fin 3,actualParticleRadiusDerivative X c0 α i i l*
    (∫ y,shortDActual c0 α i l X y*finiteFieldDensity K u y))+
    2*α*finiteFockEnergy K u*(∫ y,actualResidSum c0 α X y*actualEllSum c0 α X y)
  ring_nf
  rw [Real.sq_sqrt hα.le]
  ring

theorem core_shift_scalar_expansion (K:ℕ)(u:∀ n,Sector n→E)
    (hu:∀ n≤K,MemLp (u n) 2 (ν n))(hB:∀ n≤K,Bosonic (u n))
    (X:ι→PhysSpace)(hx:Function.Injective X)(c0 α:ℝ)(hc0:0<c0)(hα:0<α):
    shiftedNumberActual K (fixedLongShift X c0 α) u+correctedScalar K X c0 α u=
      unshiftedNumberActual K u+fieldExpectationActual K (fixedLongShift X c0 α) u+
      α*(∑ i,∑ j∈Finset.univ.erase i,(dist (X i) (X j))⁻¹)*finiteFockEnergy K u-
      2*α*finiteFockEnergy K u*(∑ i,∫ y,shortSActual c0 α i X y*actualEllSum c0 α X y)+
      2*α*finiteFockEnergy K u*frameRadiusCost X c0 α*selfShortLongConst := by
  rw [physical_shifted_number_square K _ u (actual_fixedLongShift_memLp X hx c0 α hc0 hα) hu hB,
    actual_smear_long_scalar c0 α hα.le]
  unfold correctedScalar fixedScalarPerState fieldScalar
  unfold actualEllSum fieldSum shortSActual fixedShort physicalRadius
  ring

theorem core_physical_form_IBP_identity (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))
    (X:ι→PhysSpace)(hx:Function.Injective X)(c0 α:ℝ)(hc0:0<c0)(hα:0<α):
    coreCorrectedShiftedForm K ψ X c0 α=
      originalSplitForm K ψ X c0 α+
      Real.sqrt α*(∑ i,finiteLocalShortIBP K ψ c0 α i X)+
      2*α*(∑ i,∑ j∈Finset.univ.erase i,crossScalarIBP (jointFockMass K ψ) c0 α i j X) := by
  let u:∀ n,Sector n→E:=fun n z=>ψ n (X,z)
  have hu (n:ℕ)(hn:n≤K):MemLp (u n) 2 (ν n):=by
    simpa [u,ν,particleVolume_eq_volume] using joint_slice_memLp (ψ n) (hs n hn).continuous (hc n hn) X
  have h1:=core_comm_expansion K ψ hs hc hB X hx c0 α hc0 hα
  have h2:=core_res_expansion K ψ hs hc hB X hx c0 α hc0 hα
  have h3:=core_shift_scalar_expansion K u hu (fun n hn=>hB n hn X) X hx c0 α hc0 hα
  have h4:=actual_scalar_IBP_with_self_correction (jointFockMass K ψ) c0 α hc0 hα X hx
  unfold coreCorrectedShiftedForm localShiftedFormPhysical
  rw [local_kinetic_neg,sub_eq_add_neg,h1,h2]
  change physicalLocalKinetic K (coreElectronicPartial ψ X)+shiftedNumberActual K (fixedLongShift X c0 α) u+_+_+correctedScalar K X c0 α u=_
  change shiftedNumberActual K (fixedLongShift X c0 α) u+correctedScalar K X c0 α u=
    unshiftedNumberActual K u+fieldExpectationActual K (fixedLongShift X c0 α) u+
    α*(∑ i,∑ j∈Finset.univ.erase i,(dist (X i) (X j))⁻¹)*jointFockMass K ψ X-
    2*α*jointFockMass K ψ X*(∑ i,∫ y,shortSActual c0 α i X y*actualEllSum c0 α X y)+
    2*α*jointFockMass K ψ X*frameRadiusCost X c0 α*selfShortLongConst at h3
  rw [h4]
  unfold originalSplitForm finiteLocalShortIBP
  change _=
    physicalLocalKinetic K (coreElectronicPartial ψ X)+unshiftedNumberActual K u+
    fieldExpectationActual K (fixedLongShift X c0 α) u+
    Real.sqrt α*(∑ i,∫ y,finiteDensityJoint K ψ (X,y)*shortSActual c0 α i X y)+
    α*(∑ i,∑ j∈Finset.univ.erase i,(dist (X i) (X j))⁻¹)*jointFockMass K ψ X+_+_
  simp_rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.mul_sum]
  simp only [coreElectronicPartial,u] at *
  linear_combination (norm := ring_nf) h3
  unfold coreElectronicPartial
  rw [sub_self]

end NeutralFrohlichFock
