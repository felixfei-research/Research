import FrohlichActualShiftedGraphForm
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _

theorem actual_complex_I_real_inner {q:ℕ}(x y:ComplexSpinTensor ι q):
    ⟪Complex.I•x,Complex.I•y⟫_ℝ=⟪x,y⟫_ℝ:=by
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,inner_smul_left,inner_smul_right]
  congr 1
  simp only [Complex.star_def,Complex.conj_I]
  calc
    _=-(Complex.I*Complex.I)*⟪x,y⟫_ℂ:=by ring
    _=_:=by rw [Complex.I_mul_I];ring

theorem actual_sector_energy_phase {q n:ℕ}(u:Sector n→ComplexSpinTensor ι q):
    sectorEnergy (fun z=>Complex.I•u z)=sectorEnergy u:=by
  unfold sectorEnergy
  simp only [norm_smul,Complex.norm_I,one_mul]

theorem actual_fock_field_phase {q:ℕ}(K:ℕ)(u:∀n,Sector n→ComplexSpinTensor ι q)(y:PhysSpace):
    finiteFieldDensity K (fun n z=>Complex.I•u n z) y=finiteFieldDensity K u y:=by
  unfold finiteFieldDensity sectorFieldDensity
  simp_rw [actual_complex_I_real_inner]

theorem actual_fock_original_phase {q:ℕ}(K:ℕ)(u:∀ n,(ι→PhysSpace)×Sector n→ComplexSpinTensor ι q)
    (hu:∀n,ContDiff ℝ 1 (u n))(X:ι→PhysSpace)(α:ℝ):
    originalPhysicalForm K (fun n p=>Complex.I•u n p) X α=originalPhysicalForm K u X α:=by
  have he(i:ι)(l:Fin 3)(n:ℕ)(z:Sector n):
      coreElectronicPartial (fun n p=>Complex.I•u n p) X i l n z=
        Complex.I•coreElectronicPartial u X i l n z:=by
    unfold coreElectronicPartial jointPartial
    change (fderiv ℝ (Complex.I•u n) (X,z)) _=_
    rw [fderiv_const_smul]
    · rfl
    · exact (hu n).differentiable le_rfl _
  have hkin:physicalLocalKinetic K (coreElectronicPartial (fun n p=>Complex.I•u n p) X)=
      physicalLocalKinetic K (coreElectronicPartial u X):=by
    unfold physicalLocalKinetic finiteFockEnergy
    simp_rw [show ∀ i l n,coreElectronicPartial (fun n p=>Complex.I•u n p) X i l n=
      (fun z=>Complex.I•coreElectronicPartial u X i l n z) from fun i l n=>funext (he i l n),
      actual_sector_energy_phase]
  unfold originalPhysicalForm
  rw [hkin]
  simp only [unshiftedNumberActual,finiteDensityJoint,jointFockMass,finiteFockEnergy]
  simp_rw [actual_sector_energy_phase,actual_fock_field_phase]

theorem actual_shifted_test_phase {q:ℕ}(K:ℕ)(F:∀n,PhysicalSectorTest ι q n)(α:ℝ):
    shiftedTestForm K (fun n=>complexPhysicalScaleTest Complex.I (F n)) α=shiftedTestForm K F α:=by
  unfold shiftedTestForm shiftedCorePhysicalForm integratedOriginalForm integratedCoreMass sectorTestValues
  change (∫ X,originalPhysicalForm K (fun n p=>Complex.I•(F n).value p) X α ∂particleVolume ι)+
      _*(∫ X,jointFockMass K (fun n p=>Complex.I•(F n).value p) X ∂particleVolume ι)=_
  simp_rw [actual_fock_original_phase K (fun n=>(F n).value) (fun n=>(F n).smooth)]
  unfold jointFockMass finiteFockEnergy
  simp_rw [actual_sector_energy_phase]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_shifted_test_phase
