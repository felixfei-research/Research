import NativeFockR175
import NativeFockR176
import NativeFockR177
noncomputable section
set_option maxHeartbeats 2300000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _
local instance :InnerProductSpace ℝ ℂ:=InnerProductSpace.rclikeToReal ℂ _
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure ι n):=physical_sector_measure_haar n
local instance (n:ℕ):(physicalSectorMeasure ι n).Regular:=physical_sector_measure_regular n
local instance:Measure.IsAddHaarMeasure (particleVolume ι):=by rw [particleVolume_eq_volume];infer_instance
local instance:Measure.Regular (particleVolume ι):=Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

theorem physical_joint_flat_translate_comm {n:ℕ}(v:ι→PhysSpace)(z:PhysicalJointSpace ι n):
    physicalJointFlatEquiv ι n (z+(v,0))=physicalJointTranslate v (physicalJointFlatEquiv ι n z):=by
  apply Prod.ext
  · rfl
  · change physicalPhononFlatEquiv n (z.2+0)=physicalPhononFlatEquiv n z.2+0
    rw [add_zero,add_zero]

theorem physical_scalar_translate_chart {n:ℕ}(v:ι→PhysSpace)
    (f:JointComplexL2 (ι→PhysSpace) (FlatPhonon n) (particleVolume ι)):
    physicalTranslateLp (physicalSectorMeasure ι n) (v,0) (physicalJointFlatScalarChart (ι:=ι) n f)=
      physicalJointFlatScalarChart (ι:=ι) n (physicalJointTranslateLp (particleVolume ι) v f):=by
  let C:=physicalJointFlatScalarChart (ι:=ι) n
  let P:=physicalTranslateLp (E:=ℂ) (physicalSectorMeasure ι n) (v,0)
  let e:=physicalJointFlatEquiv ι n
  let Q:=physicalJointTranslateLp (V:=FlatPhonon n) (particleVolume ι) v
  let q:=physicalJointTranslate (V:=FlatPhonon n) v
  have hC:∀ᵐ z ∂physicalSectorMeasure ι n,C f z=f (e z):=Lp.coeFn_compMeasurePreserving f (physical_joint_flat_preserving ι n)
  have hQ:∀ᵐ z ∂(particleVolume ι).prod (volume:Measure (FlatPhonon n)),Q f z=f (q z):=
    Lp.coeFn_compMeasurePreserving f (physical_joint_translate_preserving (particleVolume ι) v)
  have hC':∀ᵐ z ∂physicalSectorMeasure ι n,C f (z+(v,0))=f (e (z+(v,0))):=
    (measurePreserving_add_right (physicalSectorMeasure ι n) (v,0)).quasiMeasurePreserving.ae_eq_comp hC
  have hQ':∀ᵐ z ∂physicalSectorMeasure ι n,Q f (e z)=f (q (e z)):=
    (physical_joint_flat_preserving ι n).quasiMeasurePreserving.ae_eq_comp hQ
  apply Lp.ext
  filter_upwards [hC',hQ',Lp.coeFn_compMeasurePreserving (C f) (measurePreserving_add_right (physicalSectorMeasure ι n) (v,0)),
    Lp.coeFn_compMeasurePreserving (Q f) (physical_joint_flat_preserving ι n)] with z hc hq hp he
  change P (C f) z=C (Q f) z
  change P (C f) z=C f (z+(v,0)) at hp
  change C (Q f) z=Q f (e z) at he
  rw [hp,hc,he,hq,physical_joint_flat_translate_comm]

theorem physical_scalar_momentum_translate_comm {n:ℕ}(v:ι→PhysSpace)(g:Lp ℂ 2 (physicalSectorMeasure ι n)):
    physicalSectorScalarMomentumFourier (ι:=ι) n (physicalTranslateLp (physicalSectorMeasure ι n) (v,0) g)=
      physicalTranslateLp (physicalSectorMeasure ι n) (v,0) (physicalSectorScalarMomentumFourier (ι:=ι) n g):=by
  let C:=physicalJointFlatScalarChart (ι:=ι) n
  let U:=physicalMomentumPartialUnitary (ι→PhysSpace) (FlatPhonon n) (particleVolume ι)
  let Q:=physicalJointTranslateLp (V:=FlatPhonon n) (particleVolume ι) v
  let P:=physicalTranslateLp (E:=ℂ) (physicalSectorMeasure ι n) (v,0)
  obtain ⟨f,rfl⟩:=C.surjective g
  change C (U (C.symm (P (C f))))=P (C (U (C.symm (C f))))
  rw [physical_scalar_translate_chart,LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply,
    physical_scalar_translate_chart,physical_momentum_translate_comm]

theorem physical_spin_translate_scalar {q n:ℕ}(s:ι→Fin q)(v:PhysicalJointSpace ι n)(g:PhysicalSectorL2 ι q n):
    physicalSpinLp s (physicalTranslateLp (physicalSectorMeasure ι n) v g)=
      physicalTranslateLp (physicalSectorMeasure ι n) v (physicalSpinLp s g):=by
  let T:=physicalTranslateLp (E:=ComplexSpinTensor ι q) (physicalSectorMeasure ι n) v
  let S:=physicalTranslateLp (E:=ℂ) (physicalSectorMeasure ι n) v
  have h0:=physical_spin_Lp_ae s g
  have h1:∀ᵐ z ∂physicalSectorMeasure ι n,physicalSpinLp s g (z+v)=g (z+v) s:=
    (measurePreserving_add_right (physicalSectorMeasure ι n) v).quasiMeasurePreserving.ae_eq_comp h0
  apply Lp.ext
  filter_upwards [h1,physical_spin_Lp_ae s (T g),
    Lp.coeFn_compMeasurePreserving g (measurePreserving_add_right (physicalSectorMeasure ι n) v),
    Lp.coeFn_compMeasurePreserving (physicalSpinLp s g) (measurePreserving_add_right (physicalSectorMeasure ι n) v)] with z h1 h2 h3 h4
  change T g z=g (z+v) at h3
  change S (physicalSpinLp s g) z=physicalSpinLp s g (z+v) at h4
  rw [h2,h3,h4,h1]

theorem physical_spin_momentum_translate_comm {q n:ℕ}(v:ι→PhysSpace)(g:PhysicalSectorL2 ι q n):
    physicalSectorSpinMomentumFourier (physicalTranslateLp (physicalSectorMeasure ι n) (v,0) g)=
      physicalTranslateLp (physicalSectorMeasure ι n) (v,0) (physicalSectorSpinMomentumFourier g):=by
  apply physical_spin_readouts_injective
  intro s
  rw [physical_sector_spin_momentum_fourier_unitary_readout,physical_spin_translate_scalar,physical_spin_translate_scalar,
    physical_sector_spin_momentum_fourier_unitary_readout,physical_scalar_momentum_translate_comm]

theorem physical_spin_momentum_DQ_comm {q n:ℕ}(v:ι→PhysSpace)(m:ℕ)(g:PhysicalSectorL2 ι q n):
    physicalSectorSpinMomentumFourier (physicalDiffQ (physicalSectorMeasure ι n) (v,0) m g)=
      physicalDiffQ (physicalSectorMeasure ι n) (v,0) m (physicalSectorSpinMomentumFourier g):=by
  let U:= (physicalSectorSpinMomentumFourier (ι:=ι) (q:=q) (n:=n)).toLinearIsometry.restrictScalars ℝ
  change U (physicalDiffQ (physicalSectorMeasure ι n) (v,0) m g)=_
  unfold physicalDiffQ
  rw [map_smul,map_sub]
  rw [show physicalDiffStep m • (v,(0:Sector n))=(physicalDiffStep m•v,0) by simp]
  change (physicalDiffStep m)⁻¹ • (physicalSectorSpinMomentumFourier
    (physicalTranslateLp (physicalSectorMeasure ι n) (physicalDiffStep m•v,0) g)-physicalSectorSpinMomentumFourier g)=_
  rw [physical_spin_momentum_translate_comm]

end NeutralFrohlichFock
