import NativeFockR194
import NativeFockR192
noncomputable section
set_option maxHeartbeats 2300000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def physicalTestMomentumRaw {q n:ℕ}(F:PhysicalSectorTest ι q n)(hF:ContDiff ℝ SmoothOrder F.value)
    (X:ι→PhysSpace)(z:Sector n)(s:ι→Fin q):ℂ:=
  physicalMomentumSchwartz (physicalTestSpinSliceSchwartz F hF s X) (physicalPhononFlatEquiv n z)

theorem physical_test_momentum_raw_ae {q n:ℕ}(F:PhysicalSectorTest ι q n)(hF:ContDiff ℝ SmoothOrder F.value):
    ∀ᵐ z ∂physicalSectorMeasure ι n,∀s:ι→Fin q,
      physicalSectorSpinMomentumFourier F.graph.1 z s=physicalTestMomentumRaw F hF z.1 z.2 s:=
  physical_spin_test_momentum_ae F hF

theorem physical_test_spin_slice_compact {q n:ℕ}(F:PhysicalSectorTest ι q n)(hF:ContDiff ℝ SmoothOrder F.value)
    (X:ι→PhysSpace)(s:ι→Fin q):HasCompactSupport (physicalTestSpinSliceSchwartz F hF s X):=
  physical_flat_slice_compact _ (physical_test_spin_component_compact F s) X

theorem physical_scalar_slice_slot_read {q n:ℕ}(F:PhysicalSectorTest ι q (n+1))(hF:ContDiff ℝ SmoothOrder F.value)
    (X:ι→PhysSpace)(s:ι→Fin q)(y:PhysSpace)(z:FlatPhonon n):
    physicalTestSpinSliceSchwartz F hF s X ((physicalFlatSlot n).symm (y,z))=
      F.value (X,Fin.cons y ((physicalPhononFlatEquiv n).symm z)) s:=by
  rw [physical_flat_slot_inverse_apply]
  change F.value (X,(physicalPhononFlatEquiv (n+1)).symm (physicalPhononFlatEquiv (n+1) _)) s=_
  rw [MeasurableEquiv.symm_apply_apply]

/-- Fixed electron configuration, fixed spin component, and actual n and
n+1 physical phonon sectors: the singular Coulomb form equals its correctly
normalized momentum annihilation integral with all spectator modes. -/
theorem physical_test_adjacent_sector_momentum {q n:ℕ}
    (F:PhysicalSectorTest ι q n)(G:PhysicalSectorTest ι q (n+1))
    (hF:ContDiff ℝ SmoothOrder F.value)(hG:ContDiff ℝ SmoothOrder G.value)
    (X:ι→PhysSpace)(s:ι→Fin q)(a:PhysSpace):
    (∫y:PhysSpace,physicalCoulombField a y•(∫z:Sector n,starRingEnd ℂ (F.value (X,z) s)*
        G.value (X,Fin.cons y z) s ∂ν n))=
      ∫k:PhysSpace,starRingEnd ℂ (physicalMomentumCoulombKernel a k)*
        (∫p:Sector n,starRingEnd ℂ (physicalTestMomentumRaw F hF X p s)*
          physicalTestMomentumRaw G hG X (Fin.cons k p) s ∂ν n):=by
  let u:=physicalTestSpinSliceSchwartz F hF s X
  let g:=physicalTestSpinSliceSchwartz G hG s X
  let e:=physicalPhononFlatEquiv n
  let v:=g ∘ (physicalFlatSlot n).symm
  have hg:=physical_test_spin_slice_compact G hG X s
  have hv:ContDiff ℝ SmoothOrder v:=g.smooth'.comp (physical_flat_slot_inverse_smooth n)
  have hc:HasCompactSupport v:=physical_flat_slot_pullback_compact g hg
  have H:=physical_coulomb_actual_adjacent_slice a u v hv hc
  have hIter(k:PhysSpace)(p:FlatPhonon n):
      physicalMomentumSchwartz (physicalSpectatorMomentumSchwartz v hv hc k) p=
        physicalMomentumSchwartz g ((physicalFlatSlot n).symm (k,p)):=
    physical_flat_slot_momentum_iterated g hg k p
  simp_rw [hIter] at H
  have hP(y:PhysSpace):(∫z:Sector n,starRingEnd ℂ (F.value (X,z) s)*G.value (X,Fin.cons y z) s ∂ν n)=
      ∫z:FlatPhonon n,starRingEnd ℂ (u z)*v (y,z):=by
    rw [←(physical_phonon_flat_preserving n).integral_comp e.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards with z
    unfold v
    change starRingEnd ℂ (F.value (X,z) s)*G.value (X,Fin.cons y z) s=
      starRingEnd ℂ (u (e z))*g ((physicalFlatSlot n).symm (y,e z))
    rw [physical_scalar_slice_slot_read]
    change _=starRingEnd ℂ (F.value (X,e.symm (e z)) s)*G.value (X,Fin.cons y (e.symm (e z))) s
    rw [MeasurableEquiv.symm_apply_apply]
  have hK(k:PhysSpace):(∫p:Sector n,starRingEnd ℂ (physicalTestMomentumRaw F hF X p s)*
        physicalTestMomentumRaw G hG X (Fin.cons k p) s ∂ν n)=
      ∫p:FlatPhonon n,starRingEnd ℂ (physicalMomentumSchwartz u p)*
        physicalMomentumSchwartz g ((physicalFlatSlot n).symm (k,p)):=by
    rw [←(physical_phonon_flat_preserving n).integral_comp e.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards with p
    unfold physicalTestMomentumRaw
    rw [physical_flat_slot_inverse_apply,MeasurableEquiv.symm_apply_apply]
  simp_rw [hP,hK]
  exact H

end NeutralFrohlichFock
