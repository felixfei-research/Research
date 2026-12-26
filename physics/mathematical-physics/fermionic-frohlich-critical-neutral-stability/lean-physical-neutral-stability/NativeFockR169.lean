import NativeFockR161
import NativeFockR168
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]

abbrev FlatPhonon (n:ℕ):=EuclideanSpace ℝ (Fin n×Fin 3)

def physicalPhononCoordinates (n:ℕ):Sector n≃ᵐ(Fin n→Fin 3→ℝ):=
  MeasurableEquiv.piCongrRight (fun _:Fin n=>EuclideanSpace.measurableEquiv (Fin 3))

theorem physical_phonon_coordinates_preserving (n:ℕ):
    MeasurePreserving (physicalPhononCoordinates n) volume volume:=by
  refine ⟨(physicalPhononCoordinates n).measurable,?_⟩
  rw [volume_pi,volume_pi]
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [(physicalPhononCoordinates n).measurableEmbedding.map_apply]
  have H:(physicalPhononCoordinates n)⁻¹' (univ.pi s)=
      univ.pi (fun i=>(EuclideanSpace.measurableEquiv (Fin 3))⁻¹' s i):=by
    ext x
    simp only [mem_preimage,Set.mem_pi,mem_univ,true_implies]
    rfl
  rw [H,Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [←(EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).map_eq,
    (EuclideanSpace.measurableEquiv (Fin 3)).measurableEmbedding.map_apply]

theorem physical_uncurry_preserving (n:ℕ):
    MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin 3) ℝ).symm volume volume:=by
  let e:=(MeasurableEquiv.curry (Fin n) (Fin 3) ℝ).symm
  refine ⟨e.measurable,?_⟩
  rw [volume_pi,volume_pi]
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [e.measurableEmbedding.map_apply]
  have H:e⁻¹' (univ.pi s)=univ.pi (fun i=>univ.pi (fun j=>s (i,j))):=by
    ext x
    simp only [mem_preimage,Set.mem_pi,mem_univ,true_implies]
    exact Prod.forall
  rw [H,Measure.pi_pi,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Measure.pi_pi]

def physicalPhononFlatEquiv (n:ℕ):Sector n≃ᵐFlatPhonon n:=
  (physicalPhononCoordinates n).trans ((MeasurableEquiv.curry (Fin n) (Fin 3) ℝ).symm.trans
    (EuclideanSpace.measurableEquiv (Fin n×Fin 3)).symm)

theorem physical_phonon_flat_preserving (n:ℕ):MeasurePreserving (physicalPhononFlatEquiv n) (ν n) volume:=by
  unfold ν
  rw [particleVolume_eq_volume]
  exact (physical_phonon_coordinates_preserving n).trans ((physical_uncurry_preserving n).trans
    ((EuclideanSpace.volume_preserving_measurableEquiv (Fin n×Fin 3)).symm))

theorem physical_phonon_flat_apply (n:ℕ)(z:Sector n)(j:Fin n)(k:Fin 3):
    physicalPhononFlatEquiv n z (j,k)=z j k:=rfl

theorem physical_phonon_flat_inner (n:ℕ)(z w:Sector n):
    inner ℝ (physicalPhononFlatEquiv n z) (physicalPhononFlatEquiv n w)=∑ j:Fin n,inner ℝ (z j) (w j):=by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [PiLp.inner_apply]
  rfl

def physicalJointFlatEquiv (ι:Type*)[Fintype ι](n:ℕ):PhysicalJointSpace ι n≃ᵐ((ι→PhysSpace)×FlatPhonon n):=
  (MeasurableEquiv.refl _).prodCongr (physicalPhononFlatEquiv n)

theorem physical_joint_flat_preserving (ι:Type*)[Fintype ι](n:ℕ):
    MeasurePreserving (physicalJointFlatEquiv ι n) (physicalSectorMeasure ι n) ((particleVolume ι).prod volume):=
  (MeasurePreserving.id (particleVolume ι)).prod (physical_phonon_flat_preserving n)

/-- Change of chart on L² by a measure-preserving measurable equivalence,
with the inverse pulled back along the inverse chart. -/
def physicalMeasureEquivL2 {A B:Type*}[MeasurableSpace A][MeasurableSpace B]
    {μ:Measure A}{η:Measure B}(e:A≃ᵐB)(he:MeasurePreserving e μ η):
    Lp ℂ 2 η≃ₗᵢ[ℂ]Lp ℂ 2 μ:=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e he) (by
    intro g
    let h: Lp ℂ 2 η:=Lp.compMeasurePreserving e.symm (he.symm e) g
    refine ⟨h,?_⟩
    apply Lp.ext
    have hA:∀ᵐ x ∂η,h x=g (e.symm x):=Lp.coeFn_compMeasurePreserving g (he.symm e)
    have hB:∀ᵐ x ∂μ,h (e x)=g (e.symm (e x)):=he.quasiMeasurePreserving.ae_eq_comp hA
    filter_upwards [hB,Lp.coeFn_compMeasurePreserving h he] with x hx hy
    change (Lp.compMeasurePreservingₗᵢ ℂ e he) h x=g x
    change (Lp.compMeasurePreservingₗᵢ ℂ e he) h x=h (e x) at hy
    rw [hy,hx,e.symm_apply_apply])

def physicalJointFlatScalarChart (n:ℕ):
    JointComplexL2 (ι→PhysSpace) (FlatPhonon n) (particleVolume ι)≃ₗᵢ[ℂ]Lp ℂ 2 (physicalSectorMeasure ι n):=
  physicalMeasureEquivL2 (physicalJointFlatEquiv ι n) (physical_joint_flat_preserving ι n)

local instance:Measure.IsAddHaarMeasure (particleVolume ι):=by rw [particleVolume_eq_volume];infer_instance
local instance:Measure.Regular (particleVolume ι):=Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

/-- Scalar phonon Fourier transform on the actual physical joint
electron-position/phonon-coordinate L² sector (exp(-2π i z·ξ)).
The electron positions remain untransformed. -/
def physicalSectorScalarFourier (n:ℕ):Lp ℂ 2 (physicalSectorMeasure ι n)≃ₗᵢ[ℂ]Lp ℂ 2 (physicalSectorMeasure ι n):=
  ((physicalJointFlatScalarChart (ι:=ι) n).symm.trans
    (physicalPartialLpUnitary (ι→PhysSpace) (FlatPhonon n) (particleVolume ι))).trans
      (physicalJointFlatScalarChart (ι:=ι) n)

theorem physical_sector_scalar_fourier_flat_ae (n:ℕ)
    (f:physicalCompactSchwartz (ι→PhysSpace) (FlatPhonon n)):
    physicalSectorScalarFourier (ι:=ι) n
      (physicalJointFlatScalarChart (ι:=ι) n (physicalCompactToLp _ _ (particleVolume ι) f))=ᵐ[physicalSectorMeasure ι n]
        (fun z=>physicalPartialFourier f.1 (physicalJointFlatEquiv ι n z)):=by
  let U:=physicalPartialLpUnitary (ι→PhysSpace) (FlatPhonon n) (particleVolume ι)
  let C:=physicalJointFlatScalarChart (ι:=ι) n
  let F:=physicalCompactToLp _ _ (particleVolume ι) f
  change C (U (C.symm (C F)))=ᵐ[physicalSectorMeasure ι n] _
  rw [LinearIsometryEquiv.symm_apply_apply]
  have h0:=physical_partial_Lp_unitary_compact_ae (ι→PhysSpace) (FlatPhonon n) (particleVolume ι) f
  have h1:∀ᵐ z ∂physicalSectorMeasure ι n,U F (physicalJointFlatEquiv ι n z)=
      physicalPartialFourier f.1 (physicalJointFlatEquiv ι n z):=
    (physical_joint_flat_preserving ι n).quasiMeasurePreserving.ae_eq_comp h0
  filter_upwards [h1,Lp.coeFn_compMeasurePreserving (U F) (physical_joint_flat_preserving ι n)] with z hz hC
  change C (U F) z=U F (physicalJointFlatEquiv ι n z) at hC
  rw [hC,hz]

end NeutralFrohlichFock
