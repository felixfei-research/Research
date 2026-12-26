import NativeFockR190
import NativeFockR187
import NativeFockR180
noncomputable section
set_option maxHeartbeats 2200000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev SmoothOrder:WithTop ENat:=↑(⊤:ENat)

theorem physical_phonon_flat_inverse_apply (n:ℕ)(z:FlatPhonon n)(j:Fin n)(k:Fin 3):
    (physicalPhononFlatEquiv n).symm z j k=z (j,k):=rfl

theorem physical_phonon_flat_smooth (n:ℕ):
    ContDiff ℝ SmoothOrder (physicalPhononFlatEquiv n):=by
  apply contDiff_piLp' (p:=2)
  rintro ⟨j,k⟩
  exact ((EuclideanSpace.proj k : PhysSpace→L[ℝ]ℝ).contDiff).comp
    (contDiff_apply ℝ PhysSpace j)

theorem physical_phonon_flat_inverse_smooth (n:ℕ):
    ContDiff ℝ SmoothOrder (physicalPhononFlatEquiv n).symm:=by
  apply contDiff_pi.mpr
  intro j
  apply contDiff_piLp' (p:=2)
  intro k
  exact (EuclideanSpace.proj (j,k) : FlatPhonon n→L[ℝ]ℝ).contDiff

theorem physical_joint_flat_smooth (n:ℕ):
    ContDiff ℝ SmoothOrder (physicalJointFlatEquiv ι n):=
  contDiff_fst.prodMk ((physical_phonon_flat_smooth n).comp contDiff_snd)

theorem physical_joint_flat_inverse_smooth (n:ℕ):
    ContDiff ℝ SmoothOrder (physicalJointFlatEquiv ι n).symm:=
  contDiff_fst.prodMk ((physical_phonon_flat_inverse_smooth n).comp contDiff_snd)

theorem physical_joint_flat_pullback_compact {n:ℕ}(u:PhysicalJointSpace ι n→ℂ)(hc:HasCompactSupport u):
    HasCompactSupport (u ∘ (physicalJointFlatEquiv ι n).symm):=by
  let e:=physicalJointFlatEquiv ι n
  apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image (physical_joint_flat_smooth (ι:=ι) n).continuous)
  intro x hx
  exact ⟨e.symm x,subset_tsupport _ hx,e.apply_symm_apply x⟩

theorem physical_smooth_slice_compact {V W:Type*}[TopologicalSpace V][TopologicalSpace W][T2Space W]
    (f:V×W→ℂ)(hc:HasCompactSupport f)(x:V):HasCompactSupport (fun y=>f (x,y)):=by
  apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_snd)
  intro y hy
  exact ⟨(x,y),subset_tsupport _ hy,rfl⟩

theorem physical_flat_slice_compact {n:ℕ}(u:PhysicalJointSpace ι n→ℂ)(hc:HasCompactSupport u)(X:ι→PhysSpace):
    HasCompactSupport (fun z:FlatPhonon n=>u (X,(physicalPhononFlatEquiv n).symm z)):=by
  exact physical_smooth_slice_compact _ (physical_joint_flat_pullback_compact u hc) X

def physicalFlatSliceSchwartz {n:ℕ}(u:PhysicalJointSpace ι n→ℂ)(hu:ContDiff ℝ SmoothOrder u)(hc:HasCompactSupport u)(X:ι→PhysSpace):𝓢(FlatPhonon n,ℂ):=
  (physical_flat_slice_compact u hc X).toSchwartzMap
    (hu.comp (contDiff_const.prodMk (physical_phonon_flat_inverse_smooth n)))

theorem physical_flat_slice_Schwartz_apply {n:ℕ}(u:PhysicalJointSpace ι n→ℂ)(hu:ContDiff ℝ SmoothOrder u)
    (hc:HasCompactSupport u)(X:ι→PhysSpace)(z:FlatPhonon n):
    physicalFlatSliceSchwartz u hu hc X z=u (X,(physicalPhononFlatEquiv n).symm z):=rfl

def physicalFlatCompactSchwartz {n:ℕ}(u:PhysicalJointSpace ι n→ℂ)(hu:ContDiff ℝ SmoothOrder u)(hc:HasCompactSupport u):
    physicalCompactSchwartz (ι→PhysSpace) (FlatPhonon n):=
  ⟨(physical_joint_flat_pullback_compact u hc).toSchwartzMap (hu.comp (physical_joint_flat_inverse_smooth n)),physical_joint_flat_pullback_compact u hc⟩

end NeutralFrohlichFock
