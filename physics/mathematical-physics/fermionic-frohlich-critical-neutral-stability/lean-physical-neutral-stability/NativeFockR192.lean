import NativeFockR191
noncomputable section
set_option maxHeartbeats 2200000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance:Measure.IsAddHaarMeasure (particleVolume ι):=by rw [particleVolume_eq_volume];infer_instance
local instance:Measure.Regular (particleVolume ι):=Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure ι n):=physical_sector_measure_haar n

theorem physical_scalar_flat_compact_toLp {n:ℕ}(u:PhysicalJointSpace ι n→ℂ)(hu:ContDiff ℝ SmoothOrder u)
    (hc:HasCompactSupport u)(hm:MemLp u 2 (physicalSectorMeasure ι n)):
    physicalJointFlatScalarChart (ι:=ι) n
      (physicalCompactToLp _ _ (particleVolume ι) (physicalFlatCompactSchwartz u hu hc))=hm.toLp u:=by
  let f:=physicalFlatCompactSchwartz u hu hc
  let F:=physicalCompactToLp _ _ (particleVolume ι) f
  let e:=physicalJointFlatEquiv ι n
  letI : Measure.IsAddHaarMeasure ((particleVolume ι).prod (volume:Measure (FlatPhonon n))) := Measure.prod.instIsAddHaarMeasure _ _
  letI : IsFiniteMeasureOnCompacts ((particleVolume ι).prod (volume:Measure (FlatPhonon n))) := Measure.prod.instIsFiniteMeasureOnCompacts _ _
  letI : Measure.Regular ((particleVolume ι).prod (volume:Measure (FlatPhonon n))) := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have hF:F=ᵐ[(particleVolume ι).prod (volume:Measure (FlatPhonon n))]f.1:=
    (f.1.memLp 2 ((particleVolume ι).prod volume)).coeFn_toLp
  have hFe:= (physical_joint_flat_preserving ι n).quasiMeasurePreserving.ae_eq_comp hF
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving F (physical_joint_flat_preserving ι n),hFe,hm.coeFn_toLp] with z h1 h2 h3
  change physicalJointFlatScalarChart (ι:=ι) n F z=F (e z) at h1
  change physicalJointFlatScalarChart (ι:=ι) n F z=hm.toLp u z
  change F (e z)=f.1 (e z) at h2
  rw [h1,h2,h3]
  change u (e.symm (e z))=u z
  rw [e.symm_apply_apply]

/-- The physical sector L² transform agrees with the genuine fixed-electron
Schwartz momentum transform of every smooth compact physical scalar test. -/
theorem physical_scalar_compact_momentum_ae {n:ℕ}(u:PhysicalJointSpace ι n→ℂ)(hu:ContDiff ℝ SmoothOrder u)
    (hc:HasCompactSupport u)(hm:MemLp u 2 (physicalSectorMeasure ι n)):
    physicalSectorScalarMomentumFourier (ι:=ι) n (hm.toLp u)=ᵐ[physicalSectorMeasure ι n]
      (fun z=>physicalMomentumSchwartz (physicalFlatSliceSchwartz u hu hc z.1) (physicalPhononFlatEquiv n z.2)):=by
  rw [←physical_scalar_flat_compact_toLp u hu hc hm]
  filter_upwards [physical_sector_momentum_flat_ae n (physicalFlatCompactSchwartz u hu hc)] with z hz
  rw [hz,physical_momentum_schwartz_apply,physical_momentum_transform_phase]
  rfl

theorem physical_test_spin_component_smooth {q n:ℕ}(F:PhysicalSectorTest ι q n)(hF:ContDiff ℝ SmoothOrder F.value)(s:ι→Fin q):
    ContDiff ℝ SmoothOrder (fun z=>F.value z s):=
  ((EuclideanSpace.proj s : ComplexSpinTensor ι q→L[ℂ]ℂ).restrictScalars ℝ).contDiff.comp hF

theorem physical_test_spin_component_compact {q n:ℕ}(F:PhysicalSectorTest ι q n)(s:ι→Fin q):
    HasCompactSupport (fun z=>F.value z s):=by
  exact F.compact.comp_left (g:=fun a:ComplexSpinTensor ι q=>a s) rfl

def physicalTestSpinSliceSchwartz {q n:ℕ}(F:PhysicalSectorTest ι q n)(hF:ContDiff ℝ SmoothOrder F.value)
    (s:ι→Fin q)(X:ι→PhysSpace):𝓢(FlatPhonon n,ℂ):=
  physicalFlatSliceSchwartz (fun z=>F.value z s) (physical_test_spin_component_smooth F hF s)
    (physical_test_spin_component_compact F s) X

theorem physical_spin_test_momentum_ae {q n:ℕ}(F:PhysicalSectorTest ι q n)(hF:ContDiff ℝ SmoothOrder F.value):
    ∀ᵐ z ∂physicalSectorMeasure ι n,∀s:ι→Fin q,
       physicalSectorSpinMomentumFourier F.graph.1 z s=
        physicalMomentumSchwartz (physicalTestSpinSliceSchwartz F hF s z.1) (physicalPhononFlatEquiv n z.2):=by
  apply ae_all_iff.mpr
  intro s
  let u:=fun z=>F.value z s
  have hm:MemLp u 2 (physicalSectorMeasure ι n):=(EuclideanSpace.proj s : ComplexSpinTensor ι q→L[ℂ]ℂ).comp_memLp' (physical_sector_test_memLp F).1
  have hE:physicalSpinLp s F.graph.1=hm.toLp u:=by
    apply Lp.ext
    filter_upwards [physical_spin_Lp_ae s F.graph.1,(physical_sector_test_memLp F).1.coeFn_toLp,hm.coeFn_toLp] with z h1 h2 h3
    rw [h1,h3]
    change ((physical_sector_test_memLp F).1.toLp F.value) z s=F.value z s
    rw [h2]
  have hA:=physical_scalar_compact_momentum_ae u (physical_test_spin_component_smooth F hF s)
    (physical_test_spin_component_compact F s) hm
  filter_upwards [physical_spin_Lp_ae s (physicalSectorSpinMomentumFourier F.graph.1),hA] with z h1 h2
  rw [←h1,physical_sector_spin_momentum_fourier_unitary_readout,hE,h2]
  rfl

end NeutralFrohlichFock
