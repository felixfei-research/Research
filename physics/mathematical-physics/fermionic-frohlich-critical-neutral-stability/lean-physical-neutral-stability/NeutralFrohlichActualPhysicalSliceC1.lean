import NeutralFrohlichActualL2SliceC1

/-! Instantiate the general strong L² slice theorem at the literal
particle chart and common rest-coordinate relabeling. These are the
actual Hilbert profiles used by raw aggregate Hardy normalization. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem commonOtherChart_contDiff (σ : Mask ι) (i : ProbeIndex σ) :
    ContDiff ℝ 1 (commonOtherChart σ i :
      (Fin (Fintype.card (ProbeIndex σ)-1)→PhysSpace)→(OtherProbe σ i→PhysSpace)) := by
  rw [contDiff_pi]
  intro j
  have he : (fun t : Fin (Fintype.card (ProbeIndex σ)-1)→PhysSpace =>
      commonOtherChart σ i t j) = fun t => t ((otherProbeEquiv σ i).symm j) := by
    funext t
    rw [← (otherProbeEquiv σ i).apply_symm_apply j, commonOtherChart,
      MeasurableEquiv.piCongrLeft_apply_apply]
    simp
  rw [he]
  exact contDiff_apply ℝ PhysSpace ((otherProbeEquiv σ i).symm j)

abbrev CommonOtherSpace (σ : Mask ι) := Fin (Fintype.card (ProbeIndex σ)-1)→PhysSpace

def commonProbeJoint (σ : Mask ι) (i : ProbeIndex σ) (ψ : (ι→PhysSpace)→E)
    (z : AnchorIndex σ→PhysSpace) (p : PhysSpace × CommonOtherSpace σ) : E :=
  commonProbeSlice σ i ψ z p.1 p.2

theorem commonProbeJoint_contDiff (σ : Mask ι) (i : ProbeIndex σ) (ψ : (ι→PhysSpace)→E)
    (z : AnchorIndex σ→PhysSpace) (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (commonProbeJoint σ i ψ z) := by
  exact (frozenProbeState_contDiff σ i ψ z hψ).comp
    (contDiff_fst.prodMk ((commonOtherChart_contDiff σ i).comp contDiff_snd))

theorem commonProbeJoint_compact (σ : Mask ι) (i : ProbeIndex σ) (ψ : (ι→PhysSpace)→E)
    (z : AnchorIndex σ→PhysSpace) (hc : HasCompactSupport ψ) :
    HasCompactSupport (commonProbeJoint σ i ψ z) := by
  have h := frozenProbeState_compact σ i ψ z hc
  let e : PhysSpace × (OtherProbe σ i→PhysSpace) → PhysSpace × CommonOtherSpace σ :=
    fun p => (p.1,(commonOtherChart σ i).symm p.2)
  have he : Continuous e := continuous_fst.prodMk ((commonOtherChart_inv_continuous σ i).comp continuous_snd)
  refine HasCompactSupport.of_support_subset_isCompact (h.image he) ?_
  intro p hp
  refine ⟨(p.1,commonOtherChart σ i p.2),subset_tsupport _ hp,?_⟩
  simp [e]

theorem actualHilbertProbe_eq_jointSlice (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (z : AnchorIndex σ→PhysSpace)
    (i : ProbeIndex σ) :
    actualHilbertProbe σ ψ hψ hc z i =
      jointSliceL2 (μ:=volume) (commonProbeJoint σ i ψ z)
        (commonProbeJoint_contDiff σ i ψ z hψ).continuous (commonProbeJoint_compact σ i ψ z hc) := by
  funext y
  rfl

theorem actualHilbertProbe_contDiff (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (z : AnchorIndex σ→PhysSpace)
    (i : ProbeIndex σ) :
    ContDiff ℝ 1 (actualHilbertProbe σ ψ hψ hc z i) := by
  rw [actualHilbertProbe_eq_jointSlice]
  exact jointSliceL2_contDiff _ (commonProbeJoint_contDiff σ i ψ z hψ) (commonProbeJoint_compact σ i ψ z hc)

theorem actualHilbertProbe_fderiv (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (z : AnchorIndex σ→PhysSpace)
    (i : ProbeIndex σ) (y : PhysSpace) :
    fderiv ℝ (actualHilbertProbe σ ψ hψ hc z i) y =
      jointDerivativeCLM (μ:=volume) (commonProbeJoint σ i ψ z)
        (commonProbeJoint_contDiff σ i ψ z hψ) (commonProbeJoint_compact σ i ψ z hc) y := by
  rw [actualHilbertProbe_eq_jointSlice]
  exact (jointSliceL2_hasFDerivAt (μ:=volume) _ (commonProbeJoint_contDiff σ i ψ z hψ)
    (commonProbeJoint_compact σ i ψ z hc) y).fderiv

theorem actualHilbertProbe_direction_mass (σ : Mask ι) (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (z : AnchorIndex σ→PhysSpace)
    (i : ProbeIndex σ) (y u : PhysSpace) :
    ‖fderiv ℝ (actualHilbertProbe σ ψ hψ hc z i) y u‖^2 =
      ∫ t,‖jointPartial (commonProbeJoint σ i ψ z) y u t‖^2 := by
  rw [actualHilbertProbe_fderiv]
  exact jointDerivativeCLM_norm _ _ _ y u

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.commonProbeJoint_contDiff
#print axioms NeutralFrohlichGram.commonProbeJoint_compact
#print axioms NeutralFrohlichGram.actualHilbertProbe_contDiff
#print axioms NeutralFrohlichGram.actualHilbertProbe_fderiv
#print axioms NeutralFrohlichGram.actualHilbertProbe_direction_mass
