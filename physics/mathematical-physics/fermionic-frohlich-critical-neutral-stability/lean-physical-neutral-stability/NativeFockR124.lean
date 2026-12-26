import NativeFockR123

/-! The original physical UV-free form for complex spinful states is
exactly the sum of the real and imaginary forms. Hence the complete
compact smooth finite-sector stability estimate holds for the usual
complex physical wavefunctions, with the same spin multiplicity. -/
noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {S:Type*}[Fintype S]
local instance : InnerProductSpace ℝ (EuclideanSpace ℂ S) := InnerProductSpace.rclikeToReal ℂ _
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

theorem physical_field_slice_integrable (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (X:ι→PhysSpace)(hx:Function.Injective X)(i:ι):
    Integrable (fun y=>physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y)) volume := by
  let u:∀ n,Sector n→E:=fun n z=>ψ n (X,z)
  let φ:=finiteDensityJoint K ψ
  have hu(n:ℕ)(hn:n≤K):MemLp (u n) 2 (ν n):=joint_slice_memLp (μ:=ν n) (ψ n) (hs n hn).continuous (hc n hn) X
  have hφ:=actual_finite_joint_density_C1 K ψ hs hc
  obtain ⟨B,hB0,hb,_⟩:=compact_test_bounds_generic φ hφ.1 hφ.2
  have hcont:Continuous (fun y=>φ (X,y)):=hφ.1.continuous.comp (by fun_prop)
  have hS:Integrable (fun y=>shortSActual 1 1 i X y*φ (X,y)) volume:=
    integrable_mul_bounded (shortSActual_integrable 1 1 (by norm_num) (by norm_num) X hx i) hcont.aestronglyMeasurable B (fun y=>hb (X,y))
  have hL:Integrable (fun y=>fixedEll X 1 1 i y*φ (X,y)) volume:=
    actual_field_smeared_integrable K u _ (fixedEll_memLp 1 1 (by norm_num) (by norm_num) X hx i) hu
  simp_rw [physical_Coulomb_split 1 1 (by norm_num) (by norm_num) X hx i,add_mul]
  exact hL.add hS

theorem complex_fock_original_form_split (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→EuclideanSpace ℂ S)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(X:ι→PhysSpace)(hx:Function.Injective X)(α:ℝ):
    originalPhysicalForm K ψ X α=
      originalPhysicalForm K (realFockPart ψ) X α+originalPhysicalForm K (imaginaryFockPart ψ) X α := by
  have hrs(n:ℕ)(hn:n≤K):ContDiff ℝ 1 (realFockPart ψ n):=real_fock_part_C1 ψ n (hs n hn)
  have hrc(n:ℕ)(hn:n≤K):HasCompactSupport (realFockPart ψ n):=spin_projection_compact _ _ (hc n hn)
  have his(n:ℕ)(hn:n≤K):ContDiff ℝ 1 (imaginaryFockPart ψ n):=imaginary_fock_part_C1 ψ n (hs n hn)
  have hic(n:ℕ)(hn:n≤K):HasCompactSupport (imaginaryFockPart ψ n):=spin_projection_compact _ _ (hc n hn)
  have he(i:ι):(∫ y,physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y))=
      (∫ y,physicalCoulombField (X i) y*finiteDensityJoint K (realFockPart ψ) (X,y))+
      (∫ y,physicalCoulombField (X i) y*finiteDensityJoint K (imaginaryFockPart ψ) (X,y)):=by
    simp_rw [complex_fock_field_density_split K ψ hs hc X,mul_add]
    exact integral_add (physical_field_slice_integrable K _ hrs hrc X hx i) (physical_field_slice_integrable K _ his hic X hx i)
  unfold originalPhysicalForm
  simp_rw [complex_fock_mass_split K ψ hs hc X,complex_fock_kinetic_split K ψ hs hc X,
    complex_fock_number_split K ψ hs hc X,he,Finset.sum_add_distrib]
  ring

theorem original_physical_integrable_all_smooth (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(α:ℝ):
    Integrable (fun X=>originalPhysicalForm K ψ X α) (particleVolume ι) := by
  have h:Integrable (fun X=>physicalLocalKinetic K (coreElectronicPartial ψ X)+originalNonkineticForm K ψ X α) (particleVolume ι):=
    (core_kinetic_integrable K ψ hs hc).add (original_nonkinetic_integrable K ψ hs hc α)
  convert h using 1
  funext X
  unfold originalPhysicalForm originalNonkineticForm
  ring

theorem complex_fock_physical_integral_split (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→EuclideanSpace ℂ S)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(α:ℝ):
    (∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι)=
      (∫ X,originalPhysicalForm K (realFockPart ψ) X α ∂particleVolume ι)+
      (∫ X,originalPhysicalForm K (imaginaryFockPart ψ) X α ∂particleVolume ι) := by
  rw [←integral_add (original_physical_integrable_all_smooth K _ (fun n hn=>real_fock_part_C1 _ _ (hs n hn))
      (fun n hn=>spin_projection_compact _ _ (hc n hn)) α)
    (original_physical_integrable_all_smooth K _ (fun n hn=>imaginary_fock_part_C1 _ _ (hs n hn))
      (fun n hn=>spin_projection_compact _ _ (hc n hn)) α)]
  apply integral_congr_ae
  filter_upwards [particleVolume_collision_free (ι:=ι)] with X hX
  exact complex_fock_original_form_split K ψ hs hc X hX α

theorem actual_complex_spin_neutral_frohlich_all_smooth_homogeneous {q:ℕ}(K:ℕ)
    (ψ:∀ n,(ι→PhysSpace)×Sector n→ComplexSpinTensor ι q)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hPauli:∀ n≤K,ComplexFermionic (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))
    (KL c0 α C:ℝ)(hKL:0<KL)(hq:0<q)(hc0:0<c0)(hα:0<α)
    (hC1:16*shortHUnitTrace fixedRadialH≤C)(hC2:4*shortRUnitTrace fixedRadialD+correctedScalarConstant≤C)
    (hcap:C*c0≤1/4)
    (hLT:∀ n≤K,∀ σ:Mask ι,OrdinaryMixedStateSpinLT (ProbeIndex σ) (ι→Fin q) n q KL):
    (1/2:ℝ)*(∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι)-
      uniformStabilityConstant C c0 (hardyConstant (conditionalCapConstant KL 516*physicalCapConstant) q (1/64))*
        (α+α^2)*(Fintype.card ι:ℝ)*(∫ X,jointFockMass K ψ X ∂particleVolume ι)≤
      ∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι := by
  let R:=realFockPart ψ
  let I:=imaginaryFockPart ψ
  have hrs(n:ℕ)(hn:n≤K):ContDiff ℝ 1 (R n):=real_fock_part_C1 ψ n (hs n hn)
  have hrc(n:ℕ)(hn:n≤K):HasCompactSupport (R n):=spin_projection_compact _ _ (hc n hn)
  have his(n:ℕ)(hn:n≤K):ContDiff ℝ 1 (I n):=imaginary_fock_part_C1 ψ n (hs n hn)
  have hic(n:ℕ)(hn:n≤K):HasCompactSupport (I n):=spin_projection_compact _ _ (hc n hn)
  have HR:=actual_finite_spin_neutral_frohlich_all_smooth_homogeneous K R hrs hrc
    (fun n hn=>real_part_fermionic _ (hPauli n hn)) (fun n hn=>spin_projection_bosonic _ _ (hB n hn))
    KL c0 α C hKL hq hc0 hα hC1 hC2 hcap hLT
  have HI:=actual_finite_spin_neutral_frohlich_all_smooth_homogeneous K I his hic
    (fun n hn=>imaginary_part_fermionic _ (hPauli n hn)) (fun n hn=>spin_projection_bosonic _ _ (hB n hn))
    KL c0 α C hKL hq hc0 hα hC1 hC2 hcap hLT
  rw [complex_fock_physical_integral_split K ψ hs hc α]
  simp_rw [complex_fock_mass_split K ψ hs hc,complex_fock_kinetic_split K ψ hs hc]
  rw [integral_add (core_mass_integrable K R hrs hrc) (core_mass_integrable K I his hic),
    integral_add (core_kinetic_integrable K R hrs hrc) (core_kinetic_integrable K I his hic)]
  linarith only [HR,HI]

end NeutralFrohlichFock
