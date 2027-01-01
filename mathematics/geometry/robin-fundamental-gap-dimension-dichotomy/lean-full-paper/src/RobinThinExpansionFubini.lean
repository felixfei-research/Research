import RobinThinSliceRegions
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinThin RobinSmoothing
set_option maxHeartbeats 900000
def thinAxialInterval (D : ℝ) : Set ℝ := {x | |x|<D/2}
def thinProjectedSliceReadout (k : ℕ) (D ε t : ℝ) (F : Point (k+3)→ℝ) (x : ℝ) : ℝ :=
  (thinAxialInterval D).indicator (fun x=>∫ y in crossCutBox k (ε+max t 0)
    (thinSliceA D ε x+(2-Real.sqrt 2)*max t 0),F (axialJoin (k+1) x y)) x
theorem thin_expansion_fubini (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (t : ℝ)
    {F : Point (k+3)→ℝ} (hF : Continuous F) :
    Integrable (thinProjectedSliceReadout k D ε t F) ∧
    (∫ z in (thinProjectedExpansion k D ε hD hε t).carrier,F z)=∫ x,thinProjectedSliceReadout k D ε t F x := by
  let P:=thinProjectedExpansion k D ε hD hε t
  let G:=P.carrier.indicator F
  have hI : Integrable G := by
    dsimp [G]
    rw [integrable_indicator_iff P.open_carrier.measurableSet]
    exact (cont_memLp_bounded_region P.compactClosure subset_closure P.open_carrier.measurableSet hF).integrable (by norm_num)
  let E:=RobinCapsule.splitCoordinates (k+1)
  let J:=fun p : ℝ×Point (k+2)=>G (E.symm p)
  have hJ : Integrable J ((volume : Measure ℝ).prod (volume : Measure (Point (k+2)))) := by
    exact (RobinCapsule.splitCoordinates_preserves (k+1)).symm.integrable_comp_of_integrable hI
  have hE : ∫ p,J p ∂((volume : Measure ℝ).prod (volume : Measure (Point (k+2)))) = ∫ z,G z :=
    (RobinCapsule.splitCoordinates_preserves (k+1)).symm.integral_comp E.symm.measurableEmbedding G
  have hR (x : ℝ) : (∫ y,J (x,y))=thinProjectedSliceReadout k D ε t F x := by
    unfold thinProjectedSliceReadout
    by_cases hx : x∈thinAxialInterval D
    · rw [indicator_of_mem hx,←integral_indicator]
      apply integral_congr_ae
      filter_upwards with y
      change G (E.symm (x,y))=_
      rw [←axial_join_eq (k+1) x y]
      dsimp [G]
      by_cases hy : y∈crossCutBox k (ε+max t 0) (thinSliceA D ε x+(2-Real.sqrt 2)*max t 0)
      · rw [indicator_of_mem hy,indicator_of_mem ((thin_expanded_slice k hD hε t x y).2 ⟨hx,hy⟩)]
      · rw [indicator_of_notMem hy,indicator_of_notMem (fun hh=>hy ((thin_expanded_slice k hD hε t x y).1 hh).2)]
      rw [←cross_cut_box_region_carrier k _ _ (thin_slice_params hD hε hx t).1 (thin_slice_params hD hε hx t).2.2]
      exact (crossCutBoxRegion k _ _ (thin_slice_params hD hε hx t).1 (thin_slice_params hD hε hx t).2.2).open_carrier.measurableSet
    · rw [indicator_of_notMem hx]
      have hz (y : Point (k+2)) : J (x,y)=0 := by
        change G (E.symm (x,y))=0
        rw [←axial_join_eq (k+1) x y]
        dsimp [G]
        exact indicator_of_notMem (fun hh=>hx ((thin_expanded_slice k hD hε t x y).1 hh).1) _
      simp [hz]
  refine ⟨hJ.integral_prod_left.congr (ae_of_all _ hR),?_⟩
  rw [←integral_indicator P.open_carrier.measurableSet]
  change (∫ z,G z)=_
  rw [←hE,integral_prod _ hJ]
  exact integral_congr_ae (ae_of_all _ hR)
#print axioms thin_expansion_fubini
end RobinFull
