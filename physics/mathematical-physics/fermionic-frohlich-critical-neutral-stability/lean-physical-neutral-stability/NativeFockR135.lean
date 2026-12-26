import NativeFockR134

/-! The actual integrated one-center Hardy proof yields a quantitative
pair inverse-square estimate, not just integrability. This supplies
the original form's fixed-N Coulomb infinitesimal relative bound. -/
noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι E : Type*}[Fintype ι][DecidableEq ι]
  [NormedAddCommGroup E][InnerProductSpace ℝ E]

theorem actual_particle_pair_inverse_square_bound (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (i j : ι) :
    (∫ X,(dist (X i) (X j))⁻¹^2*‖ψ X‖^2 ∂particleVolume ι)≤4*actualParticleKinetic ψ i := by
  by_cases hij:i=j
  · subst j
    simp [actualParticleKinetic]
    exact Finset.sum_nonneg (fun _ _=>integral_nonneg (fun _=>sq_nonneg _))
  let k : {j : ι // j≠i} := ⟨j,Ne.symm hij⟩
  let μ := particleVolume {j : ι // j≠i}
  let e := (splitOne i).symm
  let A : (ι→PhysSpace)→ℝ := fun X => (dist (X i) (X j))⁻¹^2*‖ψ X‖^2
  let B : (ι→PhysSpace)→ℝ := fun X => 4*∑ d : Fin 3,‖actualParticlePartial ψ i (physBasis d) X‖^2
  have hA : Measurable A := by
    unfold A
    exact (by fun_prop : Measurable (fun X : ι→PhysSpace => (dist (X i) (X j))⁻¹^2)).mul
      (hψ.continuous.norm.pow 2).measurable
  have hAn : ∀ X, 0≤A X := by intro X;unfold A;positivity
  have hBn : ∀ X, 0≤B X := by intro X;unfold B;positivity
  have hB : Integrable B (particleVolume ι) := by
    unfold B
    exact (integrable_finset_sum _ fun d _=>actualParticlePartial_sq_integrable ψ hψ hc i (physBasis d)).const_mul 4
  have hBm : Measurable B := by
    unfold B
    exact (Finset.measurable_sum _ fun d _=>(actualParticlePartial_continuous ψ i (physBasis d) hψ).norm.measurable.pow_const 2).const_mul 4
  have he := (splitOne_volume i).symm _
  have hslice (z : {j : ι // j≠i}→PhysSpace) :
      (∫⁻ y : PhysSpace, ENNReal.ofReal (A (e (y,z)))) ≤ ∫⁻ y : PhysSpace, ENNReal.ofReal (B (e (y,z))) := by
    let u := oneParticleSlice i ψ z
    have hu := oneParticleSlice_contDiff i ψ hψ z
    have hcu := oneParticleSlice_compact i ψ hc z
    have h1 := actual_oneCenterHardy_four (z k) u hu hcu
    have h2 := mul_le_mul_of_nonneg_left (actual_integrated_kinetic_domination u hu hcu) (by norm_num : (0:ℝ)≤4)
    have hAe : (fun y : PhysSpace => A (e (y,z))) = fun y => (dist y (z k))⁻¹^2*physicalMassDensity u y := by
      funext y
      unfold A e physicalMassDensity u oneParticleSlice
      rw [splitOne_symm_first,splitOne_symm_other i (y,z) k]
    have hBe : (fun y : PhysSpace => B (e (y,z))) = fun y => 4*physicalCoordinateKinetic u y := by
      funext y
      unfold B physicalCoordinateKinetic u e
      simp_rw [oneParticleSlice_partial i ψ hψ z y]
    simp_rw [congrFun hAe,congrFun hBe]
    rw [←ofReal_integral_eq_lintegral_ofReal h1.1 (Eventually.of_forall fun x=>by unfold physicalMassDensity;positivity),
      ←ofReal_integral_eq_lintegral_ofReal ((actual_coordinate_kinetic_integrable u hu hcu).const_mul 4)
        (Eventually.of_forall fun x=>by unfold physicalCoordinateKinetic;positivity)]
    rw [integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (h1.2.trans h2)
  have hInt : (∫⁻ X,ENNReal.ofReal (A X) ∂particleVolume ι) ≤ ∫⁻ X,ENNReal.ofReal (B X) ∂particleVolume ι := by
    rw [←he.lintegral_comp_emb e.measurableEmbedding,←he.lintegral_comp_emb e.measurableEmbedding]
    change (∫⁻ p,ENNReal.ofReal (A (e p)) ∂volume.prod μ) ≤
      ∫⁻ p,ENNReal.ofReal (B (e p)) ∂volume.prod μ
    rw [lintegral_prod_symm' (fun p=>ENNReal.ofReal (A (e p)))
      ((ENNReal.measurable_ofReal.comp hA).comp e.measurable),
      lintegral_prod_symm' (fun p=>ENNReal.ofReal (B (e p)))
      ((ENNReal.measurable_ofReal.comp hBm).comp e.measurable)]
    exact lintegral_mono hslice
  have hAi:Integrable A (particleVolume ι):=actual_particle_pair_integrable ψ hψ hc i j
  rw [←ofReal_integral_eq_lintegral_ofReal hAi (Eventually.of_forall hAn),
    ←ofReal_integral_eq_lintegral_ofReal hB (Eventually.of_forall hBn)] at hInt
  have h: (∫ X,A X ∂particleVolume ι) ≤ ∫ X,B X ∂particleVolume ι :=
    (ENNReal.ofReal_le_ofReal_iff (show 0≤∫ X,B X ∂particleVolume ι from integral_nonneg hBn)).mp hInt
  change (∫ X,(dist (X i) (X j))⁻¹^2*‖ψ X‖^2 ∂particleVolume ι)≤_ at h
  unfold B at h
  rw [integral_const_mul,integral_finset_sum _ (fun d _=>actualParticlePartial_sq_integrable ψ hψ hc i (physBasis d))] at h
  exact h

variable [CompleteSpace E][Nontrivial ι]

theorem sector_pair_square_bound {n:ℕ}(F:(ι→PhysSpace)×Sector n→E)
    (hs:ContDiff ℝ 1 F)(hc:HasCompactSupport F)(i j:ι):
    (∫ X,(dist (X i) (X j))⁻¹^2*sectorEnergy (fun z=>F (X,z)) ∂particleVolume ι)≤
      4*∑ l:Fin 3,∫ X,sectorEnergy (jointPartial F X (electronicDirection i (physBasis l))) ∂particleVolume ι := by
  have h:=actual_particle_pair_inverse_square_bound (sectorElectronicSlice F hs hc)
    (sector_electronic_slice_C1 F hs hc) (sector_electronic_slice_compact F hs hc) i j
  simp_rw [sector_electronic_slice_norm,actualParticleKinetic,sector_electronic_slice_partial_norm] at h
  exact h

theorem fock_pair_square_bound (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(i j:ι):
    (∫ X,(dist (X i) (X j))⁻¹^2*jointFockMass K ψ X ∂particleVolume ι)≤
      4*(∑ l:Fin 3,∫ X,finiteFockEnergy K (coreElectronicPartial ψ X i l) ∂particleVolume ι) := by
  have hI(n:ℕ)(hn:n∈Finset.range (K+1)):
      Integrable (fun X=>(dist (X i) (X j))⁻¹^2*sectorEnergy (fun z=>ψ n (X,z))) (particleVolume ι):=by
    have hn':=Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have h:=actual_particle_pair_integrable (sectorElectronicSlice (ψ n) (hs n hn') (hc n hn'))
      (sector_electronic_slice_C1 (ψ n) (hs n hn') (hc n hn'))
      (sector_electronic_slice_compact (ψ n) (hs n hn') (hc n hn')) i j
    simp_rw [sector_electronic_slice_norm] at h
    exact h
  have hT(l:Fin 3)(n:ℕ)(hn:n∈Finset.range (K+1)):
      Integrable (fun X=>sectorEnergy (jointPartial (ψ n) X (electronicDirection i (physBasis l)))) (particleVolume ι):=by
    rw [particleVolume_eq_volume]
    exact compact_joint_partial_energy_integrable (ψ n) (hs _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) (hc _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) _
  unfold jointFockMass finiteFockEnergy coreElectronicPartial
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ (fun n hn=>hI n hn)]
  have he(l:Fin 3):(∫ X,∑ n∈Finset.range (K+1),sectorEnergy (jointPartial (ψ n) X (electronicDirection i (physBasis l))) ∂particleVolume ι)=
    ∑ n∈Finset.range (K+1),∫ X,sectorEnergy (jointPartial (ψ n) X (electronicDirection i (physBasis l))) ∂particleVolume ι:=
    integral_finset_sum _ (fun n hn=>hT l n hn)
  simp_rw [he]
  rw [←Finset.mul_sum,Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum (fun n hn=>sector_pair_square_bound (ψ n) (hs _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
    (hc _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) i j)

end NeutralFrohlichFock
