import RobinThinCoareaUpper
import RobinScalePhysicalForm
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace Pointwise
namespace RobinFull
open RobinThin
set_option maxHeartbeats 1000000
theorem centered_region_ext {d : ℕ} {K L : CenteredRegion d} (h : K.region=L.region) (hc : K.center=L.center) : K=L := by
  cases K
  cases L
  cases h
  cases hc
  rfl
def thinSliceCentered (k : ℕ) (D ε x : ℝ) (hD : 0<D) (hε : 0<ε) (hx : |x|<D/2) : CenteredRegion (k+2) :=
  ⟨thinSliceRegion k D ε x hD hε hx 0,0,thin_slice_origin k hD hε hx 0⟩
theorem thin_slice_centered_scale (k : ℕ) {D ε x : ℝ} (hD : 0<D) (hε : 0<ε) (hx : |x|<D/2) :
    thinSliceCentered k D ε x hD hε hx=scaledCentered (crossCutCentered k (shape D x) (shape_bounds hD hx.le).2) ε hε := by
  have he : (thinSliceCentered k D ε x hD hε hx).region=
      (scaledCentered (crossCutCentered k (shape D x) (shape_bounds hD hx.le).2) ε hε).region := by
    apply (show ∀ {A B : Region (k+2)}, A.carrier=B.carrier→A=B from by
      intro A B h; cases A; cases B; cases h; rfl)
    change (thinSliceRegion k D ε x hD hε hx 0).carrier=ε•crossCut k (shape D x)
    rw [thinSliceRegion,cross_cut_box_region_carrier]
    simp only [max_self,mul_zero,add_zero,thinSliceA]
    rw [cross_cut_box_scaled k hε,mul_div_cancel_left₀ _ hε.ne']
  exact centered_region_ext he (by simp [thinSliceCentered,scaledCentered,crossCutCentered])

#print axioms centered_region_ext
#print axioms thin_slice_centered_scale
end RobinFull
