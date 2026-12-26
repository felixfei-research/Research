import NativeFockR125

/-! Explicit decomposition of the integrated physical finite Fock
Hamiltonian into its true diagonal sector energies and adjacent
phonon-sector Coulomb field contributions. -/
noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def integratedSectorMass (ψ:∀ n,(ι→PhysSpace)×Sector n→E)(n:ℕ):ℝ:=
  ∫ X,sectorEnergy (fun z=>ψ n (X,z)) ∂particleVolume ι

def integratedSectorKinetic (ψ:∀ n,(ι→PhysSpace)×Sector n→E)(n:ℕ):ℝ:=
  ∑ i:ι,∑ l:Fin 3,∫ X,sectorEnergy (jointPartial (ψ n) X (electronicDirection i (physBasis l))) ∂particleVolume ι

def repulsionWeight (X:ι→PhysSpace):ℝ:=∑ i,∑ j∈Finset.univ.erase i,(dist (X i) (X j))⁻¹

def integratedSectorRepulsion (ψ:∀ n,(ι→PhysSpace)×Sector n→E)(n:ℕ):ℝ:=
  ∫ X,repulsionWeight X*sectorEnergy (fun z=>ψ n (X,z)) ∂particleVolume ι

def integratedSectorCrossField (ψ:∀ n,(ι→PhysSpace)×Sector n→E)(n:ℕ):ℝ:=
  2*Real.sqrt (n+1)*(∑ i:ι,∫ X,(∫ y,physicalCoulombField (X i) y*
    sectDensityJoint (ψ n) (ψ (n+1)) (X,y)) ∂particleVolume ι)

theorem sector_mass_integrable {n:ℕ}(F:(ι→PhysSpace)×Sector n→E)
    (hs:ContDiff ℝ 1 F)(hc:HasCompactSupport F):
    Integrable (fun X=>sectorEnergy (fun z=>F (X,z))) (particleVolume ι) := by
  rw [particleVolume_eq_volume]
  exact compact_joint_energy_integrable F hs.continuous hc

theorem sector_repulsion_integrable {n:ℕ}(F:(ι→PhysSpace)×Sector n→E)
    (hs:ContDiff ℝ 1 F)(hc:HasCompactSupport F):
    Integrable (fun X=>repulsionWeight X*sectorEnergy (fun z=>F (X,z))) (particleVolume ι) := by
  let P:=fun X:ι→PhysSpace=>sectorEnergy (fun z=>F (X,z))
  let J:=nearestSquareSum (ι:=ι)
  have hP:=sector_mass_integrable F hs hc
  have hJ:=sector_nearest_square_integrable F hs hc
  unfold repulsionWeight
  simp_rw [Finset.sum_mul]
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro j hj
  have hij:i≠j:=Ne.symm (Finset.mem_erase.mp hj).1
  apply (hP.add hJ).mono'
  · exact ((((continuous_apply i).dist (continuous_apply j)).measurable.inv).aestronglyMeasurable).mul hP.aestronglyMeasurable
  · filter_upwards [particleVolume_collision_free (ι:=ι)] with X hX
    have hp0:0≤P X:=integral_nonneg (fun _=>sq_nonneg _)
    have hd:0<dist (X i) (X j):=dist_pos.mpr (hX.ne hij)
    have hn:0<nearestSeparation X i:=nearestSeparation_pos X hX i
    have he:(dist (X i) (X j))⁻¹≤(nearestSeparation X i)⁻¹:=
      (inv_le_inv₀ hd hn).mpr (actual_nearest_le_pair X i j (Ne.symm hij))
    have h2:(dist (X i) (X j))⁻¹^2≤J X:=(pow_le_pow_left₀ (inv_nonneg.mpr hd.le) he 2).trans
        (Finset.single_le_sum (fun k _=>sq_nonneg ((nearestSeparation X k)⁻¹)) (Finset.mem_univ i))
    have h3:(dist (X i) (X j))⁻¹≤1+J X:=by nlinarith [sq_nonneg ((dist (X i) (X j))⁻¹-1/2)]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hd.le) hp0)]
    change _≤P X+J X*P X
    linarith only [mul_le_mul_of_nonneg_right h3 hp0]

theorem fock_integrated_mass_sum (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    (∫ X,jointFockMass K ψ X ∂particleVolume ι)=∑ n∈Finset.range (K+1),integratedSectorMass ψ n := by
  unfold jointFockMass finiteFockEnergy integratedSectorMass
  exact integral_finset_sum _ (fun n hn=>sector_mass_integrable (ψ n)
    (hs n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) (hc n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))))

theorem fock_integrated_kinetic_sum (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    (∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι)
      =∑ n∈Finset.range (K+1),integratedSectorKinetic ψ n := by
  rw [physical_kinetic_integral_sum K ψ hs hc]
  unfold integratedSectorKinetic
  calc
    _=∑ i:ι,∑ n∈Finset.range (K+1),∑ l:Fin 3,∫ X,sectorEnergy (jointPartial (ψ n) X (electronicDirection i (physBasis l))) ∂particleVolume ι:=by
      apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_comm]
    _=_:=Finset.sum_comm

theorem fock_integrated_repulsion_sum (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    (∫ X,repulsionWeight X*jointFockMass K ψ X ∂particleVolume ι)
      =∑ n∈Finset.range (K+1),integratedSectorRepulsion ψ n := by
  unfold jointFockMass finiteFockEnergy integratedSectorRepulsion
  simp_rw [Finset.mul_sum]
  exact integral_finset_sum _ (fun n hn=>sector_repulsion_integrable (ψ n)
    (hs n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) (hc n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))))

theorem fock_integrated_number_sum (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    (∫ X,unshiftedNumberActual K (fun n z=>ψ n (X,z)) ∂particleVolume ι)
      =∑ n∈Finset.range (K+1),(n:ℝ)*integratedSectorMass ψ n := by
  unfold unshiftedNumberActual integratedSectorMass
  have hI(n:ℕ)(hn:n∈Finset.range K):Integrable (fun X=>(n+1:ℝ)*sectorEnergy (fun z=>ψ (n+1) (X,z))) (particleVolume ι):=
    (sector_mass_integrable _ (hs _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn))) (hc _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))).const_mul _
  rw [integral_finset_sum _ hI,Finset.sum_range_succ']
  simp_rw [integral_const_mul,Nat.cast_succ,Nat.cast_zero,zero_mul,add_zero]

theorem fock_integrated_cross_sum (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    (∫ X,(∑ i,∫ y,physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y)) ∂particleVolume ι)
      =∑ n∈Finset.range K,integratedSectorCrossField ψ n := by
  have D:=actual_finite_joint_density_C1 K ψ hs hc
  have hD(n:ℕ)(hn:n∈Finset.range K):ContDiff ℝ 1 (sectDensityJoint (ψ n) (ψ (n+1)))∧HasCompactSupport (sectDensityJoint (ψ n) (ψ (n+1))):=by
    have h:=actual_sector_joint_density_C1 (ψ n) (ψ (n+1))
      (hs _ (Nat.le_of_lt (Finset.mem_range.mp hn))) (hs _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))
      (hc _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))
    exact ⟨h.1,h.2.1⟩
  have hI(i:ι)(n:ℕ)(hn:n∈Finset.range K):Integrable
      (fun X=>∫ y,physicalCoulombField (X i) y*sectDensityJoint (ψ n) (ψ (n+1)) (X,y)) (particleVolume ι):=
    physical_coulomb_expectation_integrable _ (hD n hn).1 (hD n hn).2 i
  -- The fixed-X slice integral is additive on the smooth compact
  -- sector pairings: their Coulomb singularity is locally integrable.
  have hSlice(i:ι)(X:ι→PhysSpace)(hx:Function.Injective X)(n:ℕ)(hn:n∈Finset.range K):
      Integrable (fun y=>physicalCoulombField (X i) y*sectDensityJoint (ψ n) (ψ (n+1)) (X,y)) volume := by
    let φ:=sectDensityJoint (ψ n) (ψ (n+1))
    obtain ⟨B,hB0,hb,_⟩:=compact_test_bounds_generic φ (hD n hn).1 (hD n hn).2
    have hcont:Continuous (fun y=>φ (X,y)):=(hD n hn).1.continuous.comp (by fun_prop)
    have hS:Integrable (fun y=>shortSActual 1 1 i X y*φ (X,y)) volume:=
      integrable_mul_bounded (shortSActual_integrable 1 1 (by norm_num) (by norm_num) X hx i) hcont.aestronglyMeasurable B (fun y=>hb (X,y))
    have hu:=joint_slice_memLp (μ:=ν n) (ψ n) (hs n (Nat.le_of_lt (Finset.mem_range.mp hn))).continuous
      (hc n (Nat.le_of_lt (Finset.mem_range.mp hn))) X
    have hv:=joint_slice_memLp (μ:=ν (n+1)) (ψ (n+1)) (hs _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn))).continuous
      (hc _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn))) X
    have hL:Integrable (fun y=>fixedEll X 1 1 i y*φ (X,y)) volume:=
      by
        have H:Integrable (fun p:PhysSpace×Sector n=>fixedEll X 1 1 i p.1*inner ℝ (ψ n (X,p.2)) (ψ (n+1) (X,Fin.cons p.1 p.2))) (volume.prod (ν n)):=
           sectorField_pair_integrable _ _ _ (fixedEll_memLp 1 1 (by norm_num) (by norm_num) X hx i) hu hv
        have H2:=H.integral_prod_left
        simp_rw [integral_const_mul] at H2
        exact H2
    simp_rw [physical_Coulomb_split 1 1 (by norm_num) (by norm_num) X hx i,add_mul]
    exact hL.add hS
  have hEq:(fun X=>∑ i,∫ y,physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y))=ᵐ[particleVolume ι]
      (fun X=>∑ i,∑ n∈Finset.range K,2*Real.sqrt (n+1)*(∫ y,physicalCoulombField (X i) y*sectDensityJoint (ψ n) (ψ (n+1)) (X,y))) := by
    filter_upwards [particleVolume_collision_free (ι:=ι)] with X hx
    apply Finset.sum_congr rfl
    intro i _
    unfold finiteDensityJoint finiteFieldDensity
    change (∫ y,physicalCoulombField (X i) y*(2*∑ n∈Finset.range K,Real.sqrt (n+1)*sectDensityJoint (ψ n) (ψ (n+1)) (X,y)))=_
    simp_rw [Finset.mul_sum]
    have he(y:PhysSpace)(n:ℕ):physicalCoulombField (X i) y*(2*(Real.sqrt (n+1)*sectDensityJoint (ψ n) (ψ (n+1)) (X,y)))=
      (2*Real.sqrt (n+1))*(physicalCoulombField (X i) y*sectDensityJoint (ψ n) (ψ (n+1)) (X,y)):=by ring
    simp_rw [he]
    rw [integral_finset_sum _ (fun n hn=>(hSlice i X hx n hn).const_mul _)]
    simp_rw [integral_const_mul]
  rw [integral_congr_ae hEq]
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun n hn=>(hI i n hn).const_mul _))]
  have he(i:ι):(∫ X,∑ n∈Finset.range K,2*Real.sqrt (n+1)*(∫ y,physicalCoulombField (X i) y*sectDensityJoint (ψ n) (ψ (n+1)) (X,y)) ∂particleVolume ι)=
    ∑ n∈Finset.range K,2*Real.sqrt (n+1)*(∫ X,(∫ y,physicalCoulombField (X i) y*sectDensityJoint (ψ n) (ψ (n+1)) (X,y)) ∂particleVolume ι):=by
    rw [integral_finset_sum _ (fun n hn=>(hI i n hn).const_mul _)]
    simp_rw [integral_const_mul]
  simp_rw [he]
  rw [Finset.sum_comm]
  unfold integratedSectorCrossField
  simp_rw [Finset.mul_sum]

theorem fock_integrated_original_sum (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(α:ℝ):
    (∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι)=
      (∑ n∈Finset.range (K+1),(integratedSectorKinetic ψ n+(n:ℝ)*integratedSectorMass ψ n+α*integratedSectorRepulsion ψ n))+
      Real.sqrt α*(∑ n∈Finset.range K,integratedSectorCrossField ψ n) := by
  have D:=actual_finite_joint_density_C1 K ψ hs hc
  have hN:=core_number_integrable K ψ hs hc
  have hF:Integrable (fun X=>Real.sqrt α*(∑ i,∫ y,physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y))) (particleVolume ι):=
    (integrable_finset_sum _ (fun i _=>physical_coulomb_expectation_integrable _ D.1 D.2 i)).const_mul _
  have hR:=original_repulsion_integrable_all_smooth K ψ hs hc
  rw [original_physical_integral_eq_kinetic_add K ψ hs hc α,fock_integrated_kinetic_sum K ψ hs hc]
  unfold originalNonkineticForm
  simp_rw [mul_assoc]
  have h1:=integral_add (hN.add hF) (hR.const_mul α)
  have h2:=integral_add hN hF
  simp only [Pi.add_apply] at h1 h2
  rw [h1,h2,integral_const_mul,integral_const_mul]
  rw [fock_integrated_number_sum K ψ hs hc,fock_integrated_cross_sum K ψ hs hc]
  change _+(_+_+α*(∫ X,repulsionWeight X*jointFockMass K ψ X ∂particleVolume ι))=_
  rw [fock_integrated_repulsion_sum K ψ hs hc]
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum]
  ring

end NeutralFrohlichFock
