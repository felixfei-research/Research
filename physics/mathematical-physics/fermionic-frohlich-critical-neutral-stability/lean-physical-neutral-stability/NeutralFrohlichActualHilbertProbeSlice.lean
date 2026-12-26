import NeutralFrohlichActualProbeSliceGeometry
import Mathlib.MeasureTheory.Function.L2Space

/-! The actual Hilbert L²-valued conditional profiles, all in the same
Hilbert space after reindexing the other free particles. Their squared
norms are exactly the scalar state marginals, including empty fibres.
No equality of abstract and scalar particle densities is assumed. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι κ E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem particleVolume_eq_volume (κ : Type*) [Fintype κ] :
    particleVolume κ = (volume : Measure (κ→PhysSpace)) := by
  rw [volume_pi]

def otherProbeEquiv (σ : Mask ι) (i : ProbeIndex σ) :
    Fin (Fintype.card (ProbeIndex σ)-1) ≃ OtherProbe σ i :=
  Fintype.equivOfCardEq (by
    have h := Fintype.card_subtype_compl (fun j : ProbeIndex σ => j=i)
    letI : Unique { x : ProbeIndex σ // x=i } :=
      ⟨⟨⟨i,rfl⟩⟩,fun j => Subtype.ext j.2⟩
    have hs : Fintype.card { x : ProbeIndex σ // x=i } = 1 := Fintype.card_unique
    rw [hs] at h
    simpa using h.symm)

def commonOtherChart (σ : Mask ι) (i : ProbeIndex σ) :
    (Fin (Fintype.card (ProbeIndex σ)-1)→PhysSpace) ≃ᵐ (OtherProbe σ i→PhysSpace) :=
  MeasurableEquiv.piCongrLeft (fun _ => PhysSpace) (otherProbeEquiv σ i)

theorem commonOtherChart_volume (σ : Mask ι) (i : ProbeIndex σ) :
    MeasurePreserving (commonOtherChart σ i) volume (particleVolume (OtherProbe σ i)) := by
  rw [particleVolume_eq_volume]
  exact volume_measurePreserving_piCongrLeft _ (otherProbeEquiv σ i)

theorem commonOtherChart_continuous (σ : Mask ι) (i : ProbeIndex σ) :
    Continuous (commonOtherChart σ i) := by
  apply continuous_pi
  intro j
  have he : (fun t : Fin (Fintype.card (ProbeIndex σ)-1)→PhysSpace =>
      commonOtherChart σ i t j) = fun t => t ((otherProbeEquiv σ i).symm j) := by
    funext t
    rw [← (otherProbeEquiv σ i).apply_symm_apply j, commonOtherChart,
      MeasurableEquiv.piCongrLeft_apply_apply]
    simp
  rw [he]
  exact continuous_apply ((otherProbeEquiv σ i).symm j)

theorem commonOtherChart_inv_continuous (σ : Mask ι) (i : ProbeIndex σ) :
    Continuous (commonOtherChart σ i).symm :=
  continuous_pi fun j => continuous_apply (otherProbeEquiv σ i j)

def commonProbeSlice (σ : Mask ι) (i : ProbeIndex σ) (ψ : (ι→PhysSpace)→E)
    (z : AnchorIndex σ→PhysSpace) (y : PhysSpace)
    (t : Fin (Fintype.card (ProbeIndex σ)-1)→PhysSpace) : E :=
  frozenProbeState σ i ψ z (y,commonOtherChart σ i t)

theorem commonProbeSlice_memLp (σ : Mask ι) (i : ProbeIndex σ) (ψ : (ι→PhysSpace)→E)
    (z : AnchorIndex σ→PhysSpace) (y : PhysSpace)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    MemLp (commonProbeSlice σ i ψ z y) 2 volume := by
  have h0 := frozenProbeScalarSlice_continuous σ i ψ z y hψ
  have h1 := frozenProbeScalarSlice_compact σ i ψ z y hc
  have h2 : Continuous (commonProbeSlice σ i ψ z y) :=
    h0.comp (commonOtherChart_continuous σ i)
  have h3 : HasCompactSupport (commonProbeSlice σ i ψ z y) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (h1.image (commonOtherChart_inv_continuous σ i)) ?_
    intro t ht
    refine ⟨commonOtherChart σ i t,subset_tsupport _ ht,?_⟩
    exact MeasurableEquiv.symm_apply_apply _ _
  exact h2.memLp_of_hasCompactSupport h3

abbrev CommonProbeHilbert (σ : Mask ι) (E : Type*) [NormedAddCommGroup E] :=
    Lp E 2 (volume : Measure (Fin (Fintype.card (ProbeIndex σ)-1)→PhysSpace))

def actualHilbertProbe (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (z : AnchorIndex σ→PhysSpace)
    (i : ProbeIndex σ) (y : PhysSpace) : CommonProbeHilbert σ E :=
  (commonProbeSlice_memLp σ i ψ z y hψ hc).toLp _

theorem lp_sq_norm_actual_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : α→E) (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖^2 = ∫ x,‖g x‖^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [real_inner_self_eq_norm_sq,hx]

theorem actualHilbertProbe_mass (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (z : AnchorIndex σ→PhysSpace)
    (i : ProbeIndex σ) (y : PhysSpace) :
    ‖actualHilbertProbe σ ψ hψ hc z i y‖^2 = scalarProbeMarginal σ i ψ z y := by
  unfold actualHilbertProbe
  rw [lp_sq_norm_actual_integral]
  exact (commonOtherChart_volume σ i).integral_comp (commonOtherChart σ i).measurableEmbedding
    (fun t : OtherProbe σ i→PhysSpace => ‖frozenProbeState σ i ψ z (y,t)‖^2)

theorem actualHilbertProbe_aggregate_mass (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (z : AnchorIndex σ→PhysSpace)
    (y : PhysSpace) :
    aggregateMass (actualHilbertProbe σ ψ hψ hc z) y = scalarMaskDensity σ ψ z y := by
  simp_rw [aggregateMass,physicalMassDensity,actualHilbertProbe_mass,scalarMaskDensity]

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.otherProbeEquiv
#print axioms NeutralFrohlichGram.commonOtherChart_volume
#print axioms NeutralFrohlichGram.commonProbeSlice_memLp
#print axioms NeutralFrohlichGram.lp_sq_norm_actual_integral
#print axioms NeutralFrohlichGram.actualHilbertProbe_mass
#print axioms NeutralFrohlichGram.actualHilbertProbe_aggregate_mass
