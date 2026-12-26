import NeutralFrohlichActualProductMarginals

/-! Actual finite particle configuration coordinates split by the
Bernoulli mask and then one probe. All product charts are constructed
and proved Lebesgue-measure-preserving, including empty anchor sets.
No chart-measure-preservation premise for the finite configuration
space is needed. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

abbrev particleVolume (κ : Type*) [Fintype κ] : Measure (κ→PhysSpace) :=
  Measure.pi (fun _ : κ => (volume : Measure PhysSpace))

abbrev AnchorIndex (σ : Mask ι) := {j // j∈anchorSet σ}
abbrev ProbeIndex (σ : Mask ι) := {j // j∉anchorSet σ}

def joinMask (σ : Mask ι) :
    ((AnchorIndex σ→PhysSpace) × (ProbeIndex σ→PhysSpace)) ≃ᵐ (ι→PhysSpace) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => PhysSpace) (fun j => j∈anchorSet σ)).symm

theorem joinMask_volume (σ : Mask ι) :
    MeasurePreserving (joinMask σ)
      ((particleVolume (AnchorIndex σ)).prod (particleVolume (ProbeIndex σ)))
      (particleVolume ι) := by
  convert (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => (volume : Measure PhysSpace))
    (fun j => j∈anchorSet σ)).symm _ using 2 <;> try rfl
  · try unfold particleVolume
    congr 1
    exact Subsingleton.elim _ _

theorem joinMask_anchor (σ : Mask ι)
    (z : (AnchorIndex σ→PhysSpace) × (ProbeIndex σ→PhysSpace)) (j : AnchorIndex σ) :
    joinMask σ z j.1 = z.1 j := by
  change (if h : j.1∈anchorSet σ then z.1 ⟨j.1,h⟩ else z.2 ⟨j.1,h⟩) = _
  simp [j.2]

theorem joinMask_probe (σ : Mask ι)
    (z : (AnchorIndex σ→PhysSpace) × (ProbeIndex σ→PhysSpace)) (j : ProbeIndex σ) :
    joinMask σ z j.1 = z.2 j := by
  change (if h : j.1∈anchorSet σ then z.1 ⟨j.1,h⟩ else z.2 ⟨j.1,h⟩) = _
  simp [j.2]

private def singletonUnique (j : κ) : Unique {k : κ // k=j} where
  default := ⟨j,rfl⟩
  uniq k := Subtype.ext k.2

/-- Put the distinguished probe coordinate first, all remaining
probe coordinates second. -/
def splitOne (j : κ) :
    (κ→PhysSpace) ≃ᵐ (PhysSpace × ({k : κ // k≠j}→PhysSpace)) :=
  letI : Unique {k : κ // k=j} := singletonUnique j
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => PhysSpace) (fun k => k=j)).trans
    ((MeasurableEquiv.funUnique {k : κ // k=j} PhysSpace).prodCongr (MeasurableEquiv.refl _))

private theorem prodCongr_preserving {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {μa : Measure α} {μb : Measure β} {μc : Measure γ} {μd : Measure δ}
    [SFinite μa] [SFinite μc]
    (e : α ≃ᵐ β) (f : γ ≃ᵐ δ)
    (he : MeasurePreserving e μa μb) (hf : MeasurePreserving f μc μd) :
    MeasurePreserving (e.prodCongr f) (μa.prod μc) (μb.prod μd) := by
  refine ⟨(e.prodCongr f).measurable,?_⟩
  change Measure.map (Prod.map e f) _ = _
  rw [←Measure.map_prod_map _ _ e.measurable f.measurable,he.map_eq,hf.map_eq]

theorem splitOne_volume (j : κ) :
    MeasurePreserving (splitOne j) (particleVolume κ)
      ((volume : Measure PhysSpace).prod (particleVolume {k : κ // k≠j})) := by
  letI : Unique {k : κ // k=j} := singletonUnique j
  apply (prodCongr_preserving (MeasurableEquiv.funUnique {k : κ // k=j} PhysSpace)
    (MeasurableEquiv.refl _) (measurePreserving_funUnique (volume : Measure PhysSpace) _)
    (MeasurePreserving.id (particleVolume {k : κ // k≠j}))).comp
  convert (measurePreserving_piEquivPiSubtypeProd (fun _ : κ => (volume : Measure PhysSpace)) (fun k => k=j)) using 2 <;> try rfl
  · try unfold particleVolume
    congr 1
    exact Subsingleton.elim _ _

omit [Fintype κ] in
theorem splitOne_first (j : κ) (x : κ→PhysSpace) : (splitOne j x).1 = x j := rfl

omit [Fintype κ] in
theorem splitOne_symm_first (j : κ) (y : PhysSpace × ({k : κ // k≠j}→PhysSpace)) :
    (splitOne j).symm y j = y.1 := by
  rw [←splitOne_first j ((splitOne j).symm y),MeasurableEquiv.apply_symm_apply]

def joinMaskProbe (σ : Mask ι) (i : ProbeIndex σ) :
    ((AnchorIndex σ→PhysSpace) × (PhysSpace × ({j : ProbeIndex σ // j≠i}→PhysSpace))) ≃ᵐ
      (ι→PhysSpace) :=
  ((MeasurableEquiv.refl _).prodCongr (splitOne i).symm).trans (joinMask σ)

theorem joinMaskProbe_volume (σ : Mask ι) (i : ProbeIndex σ) :
    MeasurePreserving (joinMaskProbe σ i)
      ((particleVolume (AnchorIndex σ)).prod
        ((volume : Measure PhysSpace).prod
          (particleVolume {j : ProbeIndex σ // j≠i})))
      (particleVolume ι) := by
  exact (joinMask_volume σ).comp
    (prodCongr_preserving (MeasurableEquiv.refl _) (splitOne i).symm
      (MeasurePreserving.id (particleVolume (AnchorIndex σ))) ((splitOne_volume i).symm _))

theorem joinMaskProbe_anchor (σ : Mask ι) (i : ProbeIndex σ)
    (z : (AnchorIndex σ→PhysSpace) × (PhysSpace × ({j : ProbeIndex σ // j≠i}→PhysSpace)))
    (j : AnchorIndex σ) :
    joinMaskProbe σ i z j.1 = z.1 j :=
  joinMask_anchor σ (z.1,(splitOne i).symm z.2) j

theorem joinMaskProbe_coord (σ : Mask ι) (i : ProbeIndex σ)
    (z : (AnchorIndex σ→PhysSpace) × (PhysSpace × ({j : ProbeIndex σ // j≠i}→PhysSpace))) :
    joinMaskProbe σ i z i.1 = z.2.1 := by
  change joinMask σ (z.1,(splitOne i).symm z.2) i.1 = _
  rw [joinMask_probe σ _ i]
  exact splitOne_symm_first i z.2
end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.joinMask_volume
#print axioms NeutralFrohlichGram.joinMask_anchor
#print axioms NeutralFrohlichGram.joinMask_probe
#print axioms NeutralFrohlichGram.splitOne_volume
#print axioms NeutralFrohlichGram.splitOne_symm_first
#print axioms NeutralFrohlichGram.joinMaskProbe_volume
#print axioms NeutralFrohlichGram.joinMaskProbe_anchor
#print axioms NeutralFrohlichGram.joinMaskProbe_coord

