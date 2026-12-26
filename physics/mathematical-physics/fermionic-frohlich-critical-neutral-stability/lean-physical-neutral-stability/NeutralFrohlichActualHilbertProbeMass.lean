import NeutralFrohlichActualHilbertProbeSlice

/-! Actual conditional mass normalization and vanishing support for
the common L² profiles. All probe densities come from the same physical
state, not independently chosen scalar marginal functions. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem frozenMaskState_continuous (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (z : AnchorIndex σ→PhysSpace) (hψ : ContDiff ℝ 1 ψ) :
    Continuous (fun t : ProbeIndex σ→PhysSpace => ψ (joinMask σ (z,t))) := by
  apply hψ.continuous.comp
  apply continuous_pi
  intro j
  by_cases hj : j∈anchorSet σ
  · have h : (fun t : ProbeIndex σ→PhysSpace => joinMask σ (z,t) j) =
        fun _ => z (⟨j,hj⟩ : AnchorIndex σ) :=
      funext fun t => joinMask_anchor σ (z,t) ⟨j,hj⟩
    rw [h]
    exact continuous_const
  · have h : (fun t : ProbeIndex σ→PhysSpace => joinMask σ (z,t) j) =
        fun t => t (⟨j,hj⟩ : ProbeIndex σ) :=
      funext fun t => joinMask_probe σ (z,t) ⟨j,hj⟩
    rw [h]
    exact continuous_apply (⟨j,hj⟩ : ProbeIndex σ)

theorem frozenMaskState_compact (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (z : AnchorIndex σ→PhysSpace) (hc : HasCompactSupport ψ) :
    HasCompactSupport (fun t : ProbeIndex σ→PhysSpace => ψ (joinMask σ (z,t))) := by
  let π : (ι→PhysSpace) → (ProbeIndex σ→PhysSpace) := fun X j => X j.1
  have hπ : Continuous π := continuous_pi fun j => continuous_apply j.1
  refine HasCompactSupport.of_support_subset_isCompact (hc.image hπ) ?_
  intro t ht
  refine ⟨joinMask σ (z,t),subset_tsupport _ ht,?_⟩
  funext j
  exact joinMask_probe σ (z,t) j

theorem frozenMaskState_mass_integrable (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (z : AnchorIndex σ→PhysSpace) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun t : ProbeIndex σ→PhysSpace => ‖ψ (joinMask σ (z,t))‖^2) (particleVolume (ProbeIndex σ)) := by
  rw [particleVolume_eq_volume]
  exact ((frozenMaskState_continuous σ ψ z hψ).norm.pow 2).integrable_of_hasCompactSupport
    (by
      refine HasCompactSupport.of_support_subset_isCompact (frozenMaskState_compact σ ψ z hc) ?_
      intro t ht
      apply subset_tsupport
      intro hz
      exact ht (by simp [hz]))

theorem actualHilbertProbe_total_mass (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (z : AnchorIndex σ→PhysSpace) :
    (∫ y,aggregateMass (actualHilbertProbe σ ψ hψ hc z) y) =
      (Fintype.card (ProbeIndex σ):ℝ)*scalarAnchorMass σ ψ z := by
  simp_rw [actualHilbertProbe_aggregate_mass]
  exact probe_total_mass σ ψ z (frozenMaskState_mass_integrable σ ψ z hψ hc)

theorem actualHilbertProbe_compact (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (z : AnchorIndex σ→PhysSpace) (i : ProbeIndex σ) :
    HasCompactSupport (actualHilbertProbe σ ψ hψ hc z i) := by
  let π : (ι→PhysSpace) → PhysSpace := fun X => X i.1
  refine HasCompactSupport.of_support_subset_isCompact (hc.image (continuous_apply i.1)) ?_
  intro y hy
  by_contra h
  have hz (t : OtherProbe σ i→PhysSpace) : ψ (joinMaskProbe σ i (z,(y,t)))=0 := by
    by_contra hn
    apply h
    refine ⟨joinMaskProbe σ i (z,(y,t)),subset_tsupport _ hn,?_⟩
    exact joinMaskProbe_coord σ i (z,(y,t))
  have hm:=actualHilbertProbe_mass σ ψ hψ hc z i y
  simp only [scalarProbeMarginal,hz,norm_zero,zero_pow (by decide : 2≠0),integral_zero] at hm
  have hnorm : ‖actualHilbertProbe σ ψ hψ hc z i y‖=0 := by nlinarith [norm_nonneg (actualHilbertProbe σ ψ hψ hc z i y)]
  exact hy (norm_eq_zero.mp hnorm)

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.frozenMaskState_mass_integrable
#print axioms NeutralFrohlichGram.actualHilbertProbe_total_mass
#print axioms NeutralFrohlichGram.actualHilbertProbe_compact
