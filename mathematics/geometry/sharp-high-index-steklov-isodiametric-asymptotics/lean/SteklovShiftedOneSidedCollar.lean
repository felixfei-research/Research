import SteklovOneSidedDStrip
import SteklovShiftedFlatWitness

/-!
Place the actual one-sided sine span on an arbitrary real collar
interval. All three zero cut faces and true top-trace rank survive
the literal physical translation.
-/
noncomputable section
open Set MeasureTheory
open scoped Interval
namespace SharpSteklov

theorem actual_shifted_one_sided_D_collar_count {l r h t : ℝ} (hlr : l < r) (hh : 0 < h) :
    ∃ W : Submodule ℝ PlanarTest, FiniteDimensional ℝ W ∧
      ((r-l)*(t-1/(2*h))/Real.pi-1 ≤ (Module.finrank ℝ W : ℝ)) ∧
      (∀ u ∈ W, ContDiff ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2) ∧
        (∀ y, u l y=0 ∧ u r y=0) ∧ (∀ x, u x (-h)=0)) ∧
      (∀ u ∈ W, u ≠ 0 → flatCellBulk l r h u-t*flatCellBoundaryTrace l r h u < 0) ∧
      (∀ u ∈ W, u ≠ 0 → ∃ x ∈ Icc l r, u x h ≠ 0) := by
  obtain ⟨S,hFin,_,hCount,hSm,hNeg,hTrace⟩ :=
    actual_one_sided_D_collar_count (t := t) (sub_pos.mpr hlr) hh
  letI : FiniteDimensional ℝ S := hFin
  let F := (translatedStripTrial l).comp S.subtype
  have hI : Function.Injective F := (translatedStripTrial_injective l).comp Subtype.val_injective
  refine ⟨LinearMap.range F,inferInstance,?_,?_,?_,?_⟩
  · rwa [LinearMap.finrank_range_of_inj hI]
  · rintro _ ⟨v,rfl⟩
    obtain ⟨hSmooth,hEnds,hBottom⟩ := hSm v v.property
    refine ⟨translatedStripTrial_smooth l v hSmooth,fun y => ?_,fun x => hBottom (x-l)⟩
    change (v : PlanarTest) (l-l) y=0 ∧ (v : PlanarTest) (r-l) y=0
    simpa only [sub_self] using hEnds y
  · rintro _ ⟨v,rfl⟩ hV
    have hV' : (v : PlanarTest) ≠ 0 := fun h => hV (by rw [show v=0 from Subtype.ext h,map_zero])
    change flatCellBulk l r h (translatedStripTrial l v)-
      t*flatCellBoundaryTrace l r h (translatedStripTrial l v) < 0
    rw [translatedStrip_bulk,translatedStrip_trace hlr.le _ (hSm v v.property).1.continuous]
    exact hNeg v v.property hV'
  · rintro _ ⟨v,rfl⟩ hV
    have hV' : (v : PlanarTest) ≠ 0 := fun h => hV (by rw [show v=0 from Subtype.ext h,map_zero])
    obtain ⟨x,hx,hTop⟩ := hTrace v v.property hV'
    have hI : l+x ∈ Icc l r := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    refine ⟨l+x,hI,?_⟩
    change (v : PlanarTest) (l+x-l) h ≠ 0
    simpa only [add_comm l x,add_sub_cancel_right] using hTop

#print axioms actual_shifted_one_sided_D_collar_count
end SharpSteklov
