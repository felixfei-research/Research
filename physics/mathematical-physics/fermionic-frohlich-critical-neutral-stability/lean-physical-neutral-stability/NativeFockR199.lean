import NativeFockR197
noncomputable section
set_option maxHeartbeats 2200000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _

theorem physical_test_spin_momentum_slice_mass {q n:ℕ}
    (F:PhysicalSectorTest ι q n)(hF:ContDiff ℝ SmoothOrder F.value)(X:ι→PhysSpace)(s:ι→Fin q):
    (∫p:Sector n,‖physicalTestMomentumRaw F hF X p s‖^2 ∂ν n)=∫z:Sector n,‖F.value (X,z) s‖^2 ∂ν n:=by
  let f:=physicalTestSpinSliceSchwartz F hF s X
  let e:=physicalPhononFlatEquiv n
  change (∫p:Sector n,‖physicalMomentumSchwartz f (e p)‖^2 ∂ν n)=_
  rw [(physical_phonon_flat_preserving n).integral_comp e.measurableEmbedding (fun p:FlatPhonon n=>‖physicalMomentumSchwartz f p‖^2),physical_momentum_schwartz_sq]
  rw [←(physical_phonon_flat_preserving n).integral_comp e.measurableEmbedding (fun p:FlatPhonon n=>‖f p‖^2)]
  apply integral_congr_ae
  filter_upwards with z
  change ‖F.value (X,e.symm (e z)) s‖^2=_
  rw [MeasurableEquiv.symm_apply_apply]

theorem physical_test_spin_momentum_slice_integrable {q n:ℕ}
    (F:PhysicalSectorTest ι q n)(hF:ContDiff ℝ SmoothOrder F.value)(X:ι→PhysSpace)(s:ι→Fin q):
    Integrable (fun p:Sector n=>‖physicalTestMomentumRaw F hF X p s‖^2) (ν n):=by
  let f:=physicalMomentumSchwartz (physicalTestSpinSliceSchwartz F hF s X)
  exact (physical_phonon_flat_preserving n).integrable_comp_of_integrable ((f.memLp 2).integrable_norm_pow (by norm_num))

theorem physical_test_spin_position_slice_integrable {q n:ℕ}
    (F:PhysicalSectorTest ι q n)(hF:ContDiff ℝ SmoothOrder F.value)(X:ι→PhysSpace)(s:ι→Fin q):
    Integrable (fun p:Sector n=>‖F.value (X,p) s‖^2) (ν n):=by
  let f:=physicalTestSpinSliceSchwartz F hF s X
  apply ((physical_phonon_flat_preserving n).integrable_comp_of_integrable ((f.memLp 2).integrable_norm_pow (by norm_num))).congr
  filter_upwards with p
  change ‖F.value (X,(physicalPhononFlatEquiv n).symm (physicalPhononFlatEquiv n p)) s‖^2=_
  rw [MeasurableEquiv.symm_apply_apply]

def physicalMomentumMassSlice {q n:ℕ}(f:PhysicalSectorL2 ι q n)(X:ι→PhysSpace):ℝ:=
  ∫p:Sector n,‖f (X,p)‖^2 ∂ν n

theorem physical_test_momentum_mass_slice_ae {q n:ℕ}(F:PhysicalSectorTest ι q n)
    (hF:ContDiff ℝ SmoothOrder F.value):
    ∀ᵐ X ∂particleVolume ι,physicalMomentumMassSlice (physicalSectorSpinMomentumFourier F.graph.1) X=
      sectorEnergy (fun z=>F.value (X,z)):=by
  have H:∀ᵐ z ∂(particleVolume ι).prod (ν n),∀s:ι→Fin q,
       physicalSectorSpinMomentumFourier F.graph.1 z s=physicalTestMomentumRaw F hF z.1 z.2 s:=
    physical_test_momentum_raw_ae F hF
  filter_upwards [Measure.ae_ae_of_ae_prod H] with X hX
  unfold physicalMomentumMassSlice sectorEnergy
  have hL:(∫p:Sector n,‖physicalSectorSpinMomentumFourier F.graph.1 (X,p)‖^2 ∂ν n)=
      ∫p:Sector n,∑s:ι→Fin q,‖physicalTestMomentumRaw F hF X p s‖^2 ∂ν n:=by
    apply integral_congr_ae
    filter_upwards [hX] with p hp
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro s _
    rw [hp s]
  rw [hL,integral_finset_sum]
  · simp_rw [physical_test_spin_momentum_slice_mass F hF X,EuclideanSpace.norm_sq_eq]
    rw [integral_finset_sum]
    intro s _
    exact physical_test_spin_position_slice_integrable F hF X s
  · intro s _
    exact physical_test_spin_momentum_slice_integrable F hF X s

def physicalMomentumIntegratedMass {q n:ℕ}(f:PhysicalSectorL2 ι q n):ℝ:=
  ∫X,physicalMomentumMassSlice f X ∂particleVolume ι

def physicalMomentumIntegratedRepulsion {q n:ℕ}(f:PhysicalSectorL2 ι q n):ℝ:=
  ∫X,repulsionWeight X*physicalMomentumMassSlice f X ∂particleVolume ι

theorem physical_test_momentum_mass_exact {q:ℕ}(F:∀n,PhysicalSectorTest ι q n)
    (hF:∀n,ContDiff ℝ SmoothOrder (F n).value)(n:ℕ):
    physicalMomentumIntegratedMass (physicalSectorSpinMomentumFourier (F n).graph.1)=
      integratedSectorMass (sectorTestValues F) n:=by
  unfold physicalMomentumIntegratedMass integratedSectorMass
  apply integral_congr_ae
  filter_upwards [physical_test_momentum_mass_slice_ae (F n) (hF n)] with X hX
  exact hX

theorem physical_test_momentum_repulsion_exact {q:ℕ}(F:∀n,PhysicalSectorTest ι q n)
    (hF:∀n,ContDiff ℝ SmoothOrder (F n).value)(n:ℕ):
    physicalMomentumIntegratedRepulsion (physicalSectorSpinMomentumFourier (F n).graph.1)=
      integratedSectorRepulsion (sectorTestValues F) n:=by
  unfold physicalMomentumIntegratedRepulsion integratedSectorRepulsion
  apply integral_congr_ae
  filter_upwards [physical_test_momentum_mass_slice_ae (F n) (hF n)] with X hX
  rw [hX]
  rfl

end NeutralFrohlichFock
