import FrohlichActualLabelObservables
/-! Exact invariant adjacent-sector field and physical closed-core
energy. Therefore the genuine spectral bottom depends only on the
number of electrons, not on their finite indexing type. -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {I J:Type*}[Fintype I][DecidableEq I][Fintype J][DecidableEq J]{q n:ℕ}
local instance (U:Type*)[Fintype U][DecidableEq U](q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor U q):=InnerProductSpace.rclikeToReal ℂ _

theorem label_spin_inner_real (e:I≃J)(x y:ComplexSpinTensor I q):
    inner ℝ (labelSpinIso e q x) (labelSpinIso e q y)=inner ℝ x y:=by
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,(labelSpinIso e q).inner_map_map]

theorem relabel_field_density (e:I≃J)(F:PhysicalSectorTest I q n)(V:PhysicalSectorTest I q (n+1))
    (X:J→PhysSpace)(y:PhysSpace):
    sectDensityJoint (relabelPhysicalTest e F).value (relabelPhysicalTest e V).value (X,y)=
      sectDensityJoint F.value V.value (X∘e,y):=by
  unfold sectDensityJoint sectorFieldDensity
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  change inner ℝ (labelSpinIso e q (F.value (labelJointChart e n (X,t))))
    (labelSpinIso e q (V.value (labelJointChart e (n+1) (X,Fin.cons y t))))=_
  rw [label_spin_inner_real,label_joint_chart_apply,label_joint_chart_apply]

theorem relabel_field_exact (e:I≃J)(F:PhysicalSectorTest I q n)(V:PhysicalSectorTest I q (n+1)):
    actualSectorFieldExpectation (relabelPhysicalTest e F) (relabelPhysicalTest e V)=actualSectorFieldExpectation F V:=by
  unfold actualSectorFieldExpectation
  congr 1
  unfold clusterVertexIntegral
  simp_rw [relabel_field_density]
  let C:=labelElectronMeasurable e
  have hp(X:J→PhysSpace):C X=X∘e:=by
    funext i
    simpa [C,labelElectronMeasurable] using MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:I=>PhysSpace) e.symm X (e i)
  have H(X:J→PhysSpace):(∑j:J,∫y,physicalCoulombField (X j) y*sectDensityJoint F.value V.value (X∘e,y))=
      ∑i:I,∫y,physicalCoulombField ((C X) i) y*sectDensityJoint F.value V.value (C X,y):=by
    rw [hp]
    exact (Equiv.sum_comp e (fun j=>∫y,physicalCoulombField (X j) y*sectDensityJoint F.value V.value (X∘e,y))).symm
  simp_rw [H]
  exact (label_electron_measurable_preserving e).integral_comp C.measurableEmbedding
    (fun X=>∑i:I,∫y,physicalCoulombField (X i) y*sectDensityJoint F.value V.value (X,y))

theorem relabel_zero_test (e:I≃J):
    relabelPhysicalTest e (zeroPhysicalSectorTest I q n)=zeroPhysicalSectorTest J q n:=by
  apply sector_test_ext_value
  funext p
  change labelSpinIso e q ((zeroPhysicalSectorTest I q n).value (labelJointChart e n p))=0
  simp [zeroPhysicalSectorTest]

theorem relabel_truncate_test (e:I≃J)(K:ℕ)(F:∀n,PhysicalSectorTest I q n)(n:ℕ):
    truncatePhysicalSectorTest K (fun n=>relabelPhysicalTest e (F n)) n=
      relabelPhysicalTest e (truncatePhysicalSectorTest K F n):=by
  by_cases h:n<K
  · simp [truncatePhysicalSectorTest,h]
  · simp [truncatePhysicalSectorTest,h,relabel_zero_test]

theorem relabel_core_mass (e:I≃J)(K:ℕ)(F:∀n,PhysicalSectorTest I q n):
    actualCoreMass K (fun n=>relabelPhysicalTest e (F n))=actualCoreMass K F:=by
  unfold actualCoreMass
  simp_rw [relabel_mass_exact]

theorem relabel_closed_core_energy (e:I≃J)(K:ℕ)(F:∀n,PhysicalSectorTest I q n)(α:ℝ)(hα:0≤α):
    actualClosedCoreEnergy K (fun n=>relabelPhysicalTest e (F n)) α hα=
      actualClosedCoreEnergy K F α hα:=by
  unfold actualClosedCoreEnergy
  rw [actual_closed_core_energy_exact,actual_closed_core_energy_exact]
  unfold actualCoreKinetic actualCoreNumber actualFiniteField actualCoreRepulsion
  simp_rw [relabel_kinetic_exact,relabel_mass_exact,relabel_truncate_test,relabel_field_exact,relabel_repulsion_exact]

variable [Nonempty I][Nonempty J]
theorem relabel_core_rayleigh_subset (e:I≃J)(α:ℝ)(hα:0≤α):
    actualCompactFockRayleighValues I q α hα⊆actualCompactFockRayleighValues J q α hα:=by
  intro r hr
  obtain ⟨K,F,hM,hr⟩:=hr
  let G:=fun n=>relabelPhysicalTest e (F n)
  have hMass:physicalFockGraphMass (physicalFockTruncatedGraph K G)=physicalFockGraphMass (physicalFockTruncatedGraph K F):=by
    rw [actual_core_mass_exact,actual_core_mass_exact,relabel_core_mass]
  refine ⟨K,G,hMass.symm ▸ hM,?_⟩
  change r=actualClosedCoreEnergy K G α hα / physicalFockGraphMass (physicalFockTruncatedGraph K G)
  rw [hMass,relabel_closed_core_energy]
  exact hr

theorem relabel_core_rayleigh_exact (e:I≃J)(α:ℝ)(hα:0≤α):
    actualCompactFockRayleighValues I q α hα=actualCompactFockRayleighValues J q α hα:=
  Set.Subset.antisymm (relabel_core_rayleigh_subset e α hα) (relabel_core_rayleigh_subset e.symm α hα)

theorem relabel_spectral_bottom_exact (e:I≃J)(α:ℝ)(hα:0≤α):
    actualNeutralSpectralBottom I q α hα=actualNeutralSpectralBottom J q α hα:=by
  unfold actualNeutralSpectralBottom
  rw [relabel_core_rayleigh_exact e α hα]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.relabel_field_exact
#print axioms NeutralFrohlichFock.relabel_closed_core_energy
#print axioms NeutralFrohlichFock.relabel_spectral_bottom_exact
