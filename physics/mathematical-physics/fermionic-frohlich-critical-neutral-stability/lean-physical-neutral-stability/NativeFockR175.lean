import NativeFockR174
noncomputable section
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance:Measure.IsAddHaarMeasure (particleVolume ι):=by rw [particleVolume_eq_volume];infer_instance
local instance:Measure.Regular (particleVolume ι):=Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

def physicalElectronPermLinear (π:Equiv.Perm ι):(ι→PhysSpace)≃L[ℝ](ι→PhysSpace):=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _:ι=>PhysSpace) π.symm

def physicalFlatPhononPerm {n:ℕ}(τ:Equiv.Perm (Fin n)):FlatPhonon n≃ₗᵢ[ℝ]FlatPhonon n:=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (τ.symm.prodCongr (Equiv.refl (Fin 3)))

theorem physical_electron_perm_linear_apply (π:Equiv.Perm ι)(x:ι→PhysSpace)(i:ι):
    physicalElectronPermLinear π x i=x (π i):=by
  change (ContinuousLinearEquiv.piCongrLeft ℝ (fun _:ι=>PhysSpace) π.symm x) i=_
  change (Equiv.piCongrLeft (fun _:ι=>PhysSpace) π.symm) x i=x (π i)
  simpa using MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:ι=>PhysSpace) π.symm x (π i)

theorem physical_flat_phonon_perm_apply {n:ℕ}(τ:Equiv.Perm (Fin n))(x:FlatPhonon n)(j:Fin n)(k:Fin 3):
    physicalFlatPhononPerm τ x (j,k)=x (τ j,k):=by
  unfold physicalFlatPhononPerm
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [Equiv.piCongrLeft']

theorem physical_electron_perm_measure (π:Equiv.Perm ι):
    MeasurePreserving (physicalElectronPermLinear π) (particleVolume ι) (particleVolume ι):=by
  rw [particleVolume_eq_volume]
  have H:(physicalElectronPermLinear π : (ι→PhysSpace)→(ι→PhysSpace))=
      MeasurableEquiv.piCongrLeft (fun _:ι=>PhysSpace) π.symm:=by
    funext x i
    rw [physical_electron_perm_linear_apply]
    simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:ι=>PhysSpace) π.symm x (π i)).symm
  rw [H]
  exact volume_measurePreserving_piCongrLeft (fun _:ι=>PhysSpace) π.symm

theorem physical_joint_flat_perm_comm {n:ℕ}(π:Equiv.Perm ι)(τ:Equiv.Perm (Fin n))(z:PhysicalJointSpace ι n):
    physicalJointFlatEquiv ι n (physicalJointPermEquiv π τ z)=
      physicalJointLinearChart (physicalElectronPermLinear π) (physicalFlatPhononPerm τ) (physicalJointFlatEquiv ι n z):=by
  rw [physical_joint_perm_equiv_apply]
  apply Prod.ext
  · funext i
    change z.1 (π i)=physicalElectronPermLinear π z.1 i
    rw [physical_electron_perm_linear_apply]
  · ext p
    obtain ⟨j,k⟩:=p
    change physicalPhononFlatEquiv n (fun i=>z.2 (τ i)) (j,k)=physicalFlatPhononPerm τ (physicalPhononFlatEquiv n z.2) (j,k)
    rw [physical_flat_phonon_perm_apply,physical_phonon_flat_apply,physical_phonon_flat_apply]

def physicalScalarPermLp {n:ℕ}(π:Equiv.Perm ι)(τ:Equiv.Perm (Fin n)):
    Lp ℂ 2 (physicalSectorMeasure ι n)→ₗᵢ[ℂ]Lp ℂ 2 (physicalSectorMeasure ι n):=
  Lp.compMeasurePreservingₗᵢ ℂ (physicalJointPermEquiv π τ) (physical_joint_perm_preserving π τ)

theorem physical_scalar_perm_chart {n:ℕ}(π:Equiv.Perm ι)(τ:Equiv.Perm (Fin n))
    (f:JointComplexL2 (ι→PhysSpace) (FlatPhonon n) (particleVolume ι)):
    physicalScalarPermLp π τ (physicalJointFlatScalarChart (ι:=ι) n f)=
      physicalJointFlatScalarChart (ι:=ι) n
        (physicalJointChartPullback (particleVolume ι) (physicalElectronPermLinear π) (physicalFlatPhononPerm τ) (physical_electron_perm_measure π) f):=by
  let C:=physicalJointFlatScalarChart (ι:=ι) n
  let P:=physicalScalarPermLp π τ
  let e:=physicalJointFlatEquiv ι n
  let p:=physicalJointPermEquiv π τ
  let A:=physicalElectronPermLinear π
  let B:=physicalFlatPhononPerm τ
  let Q:=physicalJointChartPullback (particleVolume ι) A B (physical_electron_perm_measure π)
  let q:=physicalJointLinearChart A B
  have hC:∀ᵐ z ∂physicalSectorMeasure ι n,C f z=f (e z):=Lp.coeFn_compMeasurePreserving f (physical_joint_flat_preserving ι n)
  have hQ:∀ᵐ z ∂(particleVolume ι).prod (volume:Measure (FlatPhonon n)),Q f z=f (q z):=
    Lp.coeFn_compMeasurePreserving f (physical_joint_linear_chart_preserving (particleVolume ι) A B (physical_electron_perm_measure π))
  have hC':∀ᵐ z ∂physicalSectorMeasure ι n,C f (p z)=f (e (p z)):=
    (physical_joint_perm_preserving π τ).quasiMeasurePreserving.ae_eq_comp hC
  have hQ':∀ᵐ z ∂physicalSectorMeasure ι n,Q f (e z)=f (q (e z)):=
    (physical_joint_flat_preserving ι n).quasiMeasurePreserving.ae_eq_comp hQ
  apply Lp.ext
  filter_upwards [hC',hQ',Lp.coeFn_compMeasurePreserving (C f) (physical_joint_perm_preserving π τ),
    Lp.coeFn_compMeasurePreserving (Q f) (physical_joint_flat_preserving ι n)] with z hc hq hp he
  change P (C f) z=C (Q f) z
  change P (C f) z=C f (p z) at hp
  change C (Q f) z=Q f (e z) at he
  rw [hp,hc,he,hq,physical_joint_flat_perm_comm]

theorem physical_scalar_momentum_perm_comm {n:ℕ}(π:Equiv.Perm ι)(τ:Equiv.Perm (Fin n))
    (g:Lp ℂ 2 (physicalSectorMeasure ι n)):
    physicalSectorScalarMomentumFourier (ι:=ι) n (physicalScalarPermLp π τ g)=
      physicalScalarPermLp π τ (physicalSectorScalarMomentumFourier (ι:=ι) n g):=by
  let C:=physicalJointFlatScalarChart (ι:=ι) n
  let U:=physicalMomentumPartialUnitary (ι→PhysSpace) (FlatPhonon n) (particleVolume ι)
  let Q:=physicalJointChartPullback (particleVolume ι) (physicalElectronPermLinear π) (physicalFlatPhononPerm τ) (physical_electron_perm_measure π)
  let P:=physicalScalarPermLp π τ
  obtain ⟨f,rfl⟩:=C.surjective g
  change C (U (C.symm (P (C f))))=P (C (U (C.symm (C f))))
  rw [physical_scalar_perm_chart,LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply,
    physical_scalar_perm_chart,physical_momentum_chart_comm]

theorem physical_spin_perm_scalar {q n:ℕ}(s:ι→Fin q)(π:Equiv.Perm ι)(τ:Equiv.Perm (Fin n))
    (g:PhysicalSectorL2 ι q n):
    physicalSpinLp s (physicalPullbackLp π τ g)=physicalScalarPermLp π τ (physicalSpinLp s g):=by
  have h0:=physical_spin_Lp_ae s g
  have h1:∀ᵐ z ∂physicalSectorMeasure ι n,physicalSpinLp s g (physicalJointPermEquiv π τ z)=
      g (physicalJointPermEquiv π τ z) s:=(physical_joint_perm_preserving π τ).quasiMeasurePreserving.ae_eq_comp h0
  apply Lp.ext
  filter_upwards [h1,physical_spin_pullback_ae s π τ g,Lp.coeFn_compMeasurePreserving (physicalSpinLp s g) (physical_joint_perm_preserving π τ)] with z h1 h2 h3
  change physicalScalarPermLp π τ (physicalSpinLp s g) z=physicalSpinLp s g (physicalJointPermEquiv π τ z) at h3
  rw [h2,h3,h1,physical_joint_perm_equiv_apply]

theorem physical_spin_momentum_perm_comm {q n:ℕ}(π:Equiv.Perm ι)(τ:Equiv.Perm (Fin n))
    (g:PhysicalSectorL2 ι q n):
    physicalSectorSpinMomentumFourier (physicalPullbackLp π τ g)=physicalPullbackLp π τ (physicalSectorSpinMomentumFourier g):=by
  apply physical_spin_readouts_injective
  intro s
  rw [physical_sector_spin_momentum_fourier_unitary_readout,physical_spin_perm_scalar,physical_spin_perm_scalar,
    physical_sector_spin_momentum_fourier_unitary_readout,physical_scalar_momentum_perm_comm]

theorem physical_momentum_preserves_fermion {q n:ℕ}(g:PhysicalSectorL2 ι q n)(h:physicalAEFermionic g):
    physicalAEFermionic (physicalSectorSpinMomentumFourier g):=by
  apply (physical_AE_fermion_iff_Lp _).mpr
  intro i j hij s
  rw [←physical_spin_momentum_perm_comm,physical_sector_spin_momentum_fourier_unitary_readout]
  rw [(physical_AE_fermion_iff_Lp g).mp h i j hij s,map_neg,physical_sector_spin_momentum_fourier_unitary_readout]

theorem physical_momentum_preserves_boson {q n:ℕ}(g:PhysicalSectorL2 ι q n)(h:physicalAEBosonic g):
    physicalAEBosonic (physicalSectorSpinMomentumFourier g):=by
  apply (physical_AE_boson_iff_Lp _).mpr
  intro τ s
  rw [←physical_spin_momentum_perm_comm,physical_sector_spin_momentum_fourier_unitary_readout]
  rw [(physical_AE_boson_iff_Lp g).mp h τ s,physical_sector_spin_momentum_fourier_unitary_readout]

end NeutralFrohlichFock
