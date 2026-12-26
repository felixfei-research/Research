import NativeFockR198
import NativeFockR199
noncomputable section
set_option maxHeartbeats 2300000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _

theorem physical_test_integrated_cross_sum {q:ℕ}(K:ℕ)(F:∀n,PhysicalSectorTest ι q n)
    (hF:∀n,ContDiff ℝ SmoothOrder (F n).value):
    integratedPhysicalField K (sectorTestValues F)=∑ n∈Finset.range K,integratedSectorCrossField (sectorTestValues F) n:=by
  let ψ:=sectorTestValues F
  have hD(n:ℕ):ContDiff ℝ 1 (sectDensityJoint (ψ n) (ψ (n+1)))∧HasCompactSupport (sectDensityJoint (ψ n) (ψ (n+1))):=by
    have h:=actual_sector_joint_density_C1 (ψ n) (ψ (n+1)) (F n).smooth (F (n+1)).smooth (F (n+1)).compact
    exact ⟨h.1,h.2.1⟩
  have hI(i:ι)(n:ℕ):Integrable (fun X=>∫y,physicalCoulombField (X i) y*sectDensityJoint (ψ n) (ψ (n+1)) (X,y)) (particleVolume ι):=
    fixed_any_particle_coulomb_expectation_integrable _ (hD n).1 (hD n).2 i
  have hSlice(i:ι)(X:ι→PhysSpace)(n:ℕ):Integrable
      (fun y=>physicalCoulombField (X i) y*sectDensityJoint (ψ n) (ψ (n+1)) (X,y)) volume:=by
    have H(s:ι→Fin q):Integrable (fun y:PhysSpace=>(physicalCoulombField (X i) y•
       (∫ z:Sector n,starRingEnd ℂ ((F n).value (X,z) s)*(F (n+1)).value (X,Fin.cons y z) s ∂ν n)).re) volume:=
      Complex.reCLM.integrable_comp (physical_test_overlap_position_integrable (F n) (F (n+1)) (hF n) (hF (n+1)) X s (X i))
    apply (integrable_finset_sum Finset.univ (fun s _=>H s)).congr
    filter_upwards with y
    change _=physicalCoulombField (X i) y*sectDensityJoint (F n).value (F (n+1)).value (X,y)
    rw [physical_test_position_overlap_readout (F n) (F (n+1)) (hF n) (hF (n+1)) X y,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp [Complex.real_smul]
  have hEq(X:ι→PhysSpace):(∑ i,∫ y,physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y))=
      ∑ i,∑ n∈Finset.range K,2*Real.sqrt (n+1)*(∫ y,physicalCoulombField (X i) y*sectDensityJoint (ψ n) (ψ (n+1)) (X,y)):=by
    apply Finset.sum_congr rfl
    intro i _
    unfold finiteDensityJoint finiteFieldDensity
    change (∫ y,physicalCoulombField (X i) y*(2*∑ n∈Finset.range K,Real.sqrt (n+1)*sectDensityJoint (ψ n) (ψ (n+1)) (X,y)))=_
    simp_rw [Finset.mul_sum]
    have he(y:PhysSpace)(n:ℕ):physicalCoulombField (X i) y*(2*(Real.sqrt (n+1)*sectDensityJoint (ψ n) (ψ (n+1)) (X,y)))=
       (2*Real.sqrt (n+1))*(physicalCoulombField (X i) y*sectDensityJoint (ψ n) (ψ (n+1)) (X,y)):=by ring
    simp_rw [he]
    rw [integral_finset_sum _ (fun n _=>(hSlice i X n).const_mul _)]
    simp_rw [integral_const_mul]
  unfold integratedPhysicalField
  change (∫ X,(∑ i,∫ y,physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y)) ∂particleVolume ι)=_
  rw [show (fun X:ι→PhysSpace=>∑ i,∫ y,physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y))=_ from funext hEq]
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun n _=>(hI i n).const_mul _))]
  have he(i:ι):(∫ X,∑ n∈Finset.range K,2*Real.sqrt (n+1)*(∫ y,physicalCoulombField (X i) y*sectDensityJoint (ψ n) (ψ (n+1)) (X,y)) ∂particleVolume ι)=
    ∑ n∈Finset.range K,2*Real.sqrt (n+1)*(∫ X,(∫ y,physicalCoulombField (X i) y*sectDensityJoint (ψ n) (ψ (n+1)) (X,y)) ∂particleVolume ι):=by
    rw [integral_finset_sum _ (fun n _=>(hI i n).const_mul _)]
    simp_rw [integral_const_mul]
  simp_rw [he]
  rw [Finset.sum_comm]
  unfold integratedSectorCrossField
  simp_rw [Finset.mul_sum]
  rfl

/-- The standard finite-cutoff-in-particle-number momentum Hamiltonian form:
weak electron kinetic energy, phonon number, ordered Coulomb repulsion, and
adjacent phonon annihilation plus its conjugate with the exact singular
kernel. There is no UV cutoff in the momentum integrals. -/
def physicalMomentumFiniteForm {q:ℕ}(K:ℕ)(g:∀n,PhysicalSectorGraph ι q n)(α:ℝ):ℝ:=
  (∑ n∈Finset.range (K+1),(physicalSectorGraphKinetic (g n)+(n:ℝ)*‖(g n).1‖^2+
    α*physicalMomentumIntegratedRepulsion (g n).1))+
    Real.sqrt α*(∑ n∈Finset.range K,physicalMomentumIntegratedCross (g n).1 (g (n+1)).1)

theorem physical_test_momentum_finite_form_exact {q:ℕ}(K:ℕ)(F:∀n,PhysicalSectorTest ι q n)
    (hF:∀n,ContDiff ℝ SmoothOrder (F n).value)(α:ℝ):
    integratedOriginalForm K (sectorTestValues F) α=
      physicalMomentumFiniteForm K (fun n=>physicalMomentumGraph (F n).graph) α:=by
  unfold physicalMomentumFiniteForm
  simp only [physicalSectorGraphKinetic,physicalMomentumGraph,physicalGraphUnitary,Prod.fst,Prod.snd,LinearIsometryEquiv.norm_map]
  have hRep(n:ℕ):physicalMomentumIntegratedRepulsion (physicalSectorSpinMomentumFourier (F n).graph.1)=
      integratedSectorRepulsion (sectorTestValues F) n:=physical_test_momentum_repulsion_exact F hF n
  have hC(n:ℕ):physicalMomentumIntegratedCross (physicalSectorSpinMomentumFourier (F n).graph.1)
      (physicalSectorSpinMomentumFourier (F (n+1)).graph.1)=integratedSectorCrossField (sectorTestValues F) n:=
    (physical_test_cross_actual_integrated F hF n).symm
  simp_rw [hRep,hC]
  have hCross:=physical_test_integrated_cross_sum K F hF
  rw [←hCross]
  simp_rw [Finset.sum_add_distrib]
  have hK:=sector_test_kinetic_sum K F
  have hN:=sector_test_number_sum K F
  rw [←hK,←hN,←Finset.mul_sum]
  by_cases H:Nontrivial ι
  · letI:=H
    rw [integrated_original_core_split K (sectorTestValues F) (fun n _=>(F n).smooth) (fun n _=>(F n).compact)]
    have hR:=fock_integrated_repulsion_sum K (sectorTestValues F) (fun n _=>(F n).smooth) (fun n _=>(F n).compact)
    change integratedCoreRepulsion K (sectorTestValues F)=_ at hR
    rw [hR]
    ring
  · letI:Subsingleton ι:=not_nontrivial_iff_subsingleton.mp H
    unfold integratedOriginalForm
    rw [one_electron_form_integral K (sectorTestValues F) (fun n _=>(F n).smooth) (fun n _=>(F n).compact)]
    have hR(n:ℕ):integratedSectorRepulsion (sectorTestValues F) n=0:=by
      unfold integratedSectorRepulsion repulsionWeight
      simp_rw [single_electron_repulsion_zero,zero_mul,integral_zero]
    simp_rw [hR,Finset.sum_const_zero,mul_zero,add_zero]

end NeutralFrohlichFock
