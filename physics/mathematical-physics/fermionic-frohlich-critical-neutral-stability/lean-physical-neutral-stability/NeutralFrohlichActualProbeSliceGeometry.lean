import NeutralFrohlichActualScalarMaskDensity

/-! Actual frozen-anchor probe slices of smooth compactly supported
physical states. The chart is differentiable, and projection of the
original state support bounds both coordinates of every frozen slice. -/
noncomputable section
open Set MeasureTheory
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev OtherProbe (σ : Mask ι) (i : ProbeIndex σ) := {j : ProbeIndex σ // j≠i}

theorem joinMaskProbe_other (σ : Mask ι) (i : ProbeIndex σ)
    (z : (AnchorIndex σ→PhysSpace) × (PhysSpace × (OtherProbe σ i→PhysSpace)))
    (j : OtherProbe σ i) : joinMaskProbe σ i z j.1.1 = z.2.2 j := by
  change joinMask σ (z.1,(splitOne i).symm z.2) j.1.1 = _
  rw [joinMask_probe σ _ j.1]
  change (splitOne i).symm z.2 j.1 = _
  rw [←splitOne_other i ((splitOne i).symm z.2) j,MeasurableEquiv.apply_symm_apply]

theorem joinMaskProbe_contDiff (σ : Mask ι) (i : ProbeIndex σ) :
    ContDiff ℝ 1 (joinMaskProbe σ i :
      ((AnchorIndex σ→PhysSpace) × (PhysSpace × (OtherProbe σ i→PhysSpace)))→(ι→PhysSpace)) := by
  rw [contDiff_pi]
  intro j
  let A := (AnchorIndex σ→PhysSpace) × (PhysSpace × (OtherProbe σ i→PhysSpace))
  by_cases hj : j∈anchorSet σ
  · have he : (fun z : A => joinMaskProbe σ i z j) = fun z => z.1 (⟨j,hj⟩ : AnchorIndex σ) :=
      funext fun z => joinMaskProbe_anchor σ i z ⟨j,hj⟩
    rw [he]
    exact (contDiff_apply ℝ PhysSpace (⟨j,hj⟩ : AnchorIndex σ)).comp contDiff_fst
  · let k : ProbeIndex σ := ⟨j,hj⟩
    by_cases hk : k=i
    · have hj' : j=i.1 := congrArg Subtype.val hk
      have he : (fun z : A => joinMaskProbe σ i z j) = fun z => z.2.1 := by
        funext z
        rw [hj']
        exact joinMaskProbe_coord σ i z
      rw [he]
      exact contDiff_fst.comp contDiff_snd
    · have he : (fun z : A => joinMaskProbe σ i z j) =
          fun z => z.2.2 (⟨k,hk⟩ : OtherProbe σ i) :=
        funext fun z => joinMaskProbe_other σ i z ⟨k,hk⟩
      rw [he]
      exact (contDiff_apply ℝ PhysSpace (⟨k,hk⟩ : OtherProbe σ i)).comp
        (contDiff_snd.comp contDiff_snd)

def frozenProbeState (σ : Mask ι) (i : ProbeIndex σ) (ψ : (ι→PhysSpace)→E)
    (z : AnchorIndex σ→PhysSpace) (p : PhysSpace × (OtherProbe σ i→PhysSpace)) : E :=
  ψ (joinMaskProbe σ i (z,p))

theorem frozenProbeState_contDiff (σ : Mask ι) (i : ProbeIndex σ) (ψ : (ι→PhysSpace)→E)
    (z : AnchorIndex σ→PhysSpace) (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (frozenProbeState σ i ψ z) :=
  hψ.comp ((joinMaskProbe_contDiff σ i).comp (contDiff_const.prodMk contDiff_id))

theorem frozenProbeState_compact (σ : Mask ι) (i : ProbeIndex σ) (ψ : (ι→PhysSpace)→E)
    (z : AnchorIndex σ→PhysSpace) (hψ : HasCompactSupport ψ) :
    HasCompactSupport (frozenProbeState σ i ψ z) := by
  let π : (ι→PhysSpace) → PhysSpace × (OtherProbe σ i→PhysSpace) :=
    fun X => (X i.1,fun j => X j.1.1)
  have hπ : Continuous π := (continuous_apply i.1).prodMk (continuous_pi fun j => continuous_apply j.1.1)
  refine HasCompactSupport.of_support_subset_isCompact (hψ.image hπ) ?_
  intro p hp
  refine ⟨joinMaskProbe σ i (z,p),subset_tsupport _ hp,?_⟩
  apply Prod.ext
  · exact joinMaskProbe_coord σ i (z,p)
  · funext j
    exact joinMaskProbe_other σ i (z,p) j

theorem frozenProbeScalarSlice_continuous (σ : Mask ι) (i : ProbeIndex σ) (ψ : (ι→PhysSpace)→E)
    (z : AnchorIndex σ→PhysSpace) (y : PhysSpace) (hψ : ContDiff ℝ 1 ψ) :
    Continuous (fun t => frozenProbeState σ i ψ z (y,t)) :=
  (frozenProbeState_contDiff σ i ψ z hψ).continuous.comp (continuous_const.prodMk continuous_id)

theorem frozenProbeScalarSlice_compact (σ : Mask ι) (i : ProbeIndex σ) (ψ : (ι→PhysSpace)→E)
    (z : AnchorIndex σ→PhysSpace) (y : PhysSpace) (hψ : HasCompactSupport ψ) :
    HasCompactSupport (fun t => frozenProbeState σ i ψ z (y,t)) := by
  have h := frozenProbeState_compact σ i ψ z hψ
  refine HasCompactSupport.of_support_subset_isCompact (h.image continuous_snd) ?_
  intro t ht
  exact ⟨(y,t),subset_tsupport _ ht,rfl⟩

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.joinMaskProbe_other
#print axioms NeutralFrohlichGram.joinMaskProbe_contDiff
#print axioms NeutralFrohlichGram.frozenProbeState_contDiff
#print axioms NeutralFrohlichGram.frozenProbeState_compact
#print axioms NeutralFrohlichGram.frozenProbeScalarSlice_continuous
#print axioms NeutralFrohlichGram.frozenProbeScalarSlice_compact
