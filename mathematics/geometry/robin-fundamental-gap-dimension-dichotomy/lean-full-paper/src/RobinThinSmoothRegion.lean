import RobinThinPhysicalRegion
import RobinSmoothIdentifications
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open RobinThin RobinSmoothing
set_option maxHeartbeats 850000
def thinRawSmoothSet (k : ℕ) (D ε : ℝ) (n : ℕ) : Set (Point (k+3)) :=
  (thinCoordinates k) ⁻¹' approximant k D ε n
theorem thin_raw_smooth_origin (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (n : ℕ) :
    (0:Point (k+3))∈thinRawSmoothSet k D ε n := by
  change thinCoordinates k 0∈approximant k D ε n
  rw [map_zero]
  exact approximant_at_origin k hD hε n
theorem thin_raw_smooth_subset (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (n : ℕ) :
    thinRawSmoothSet k D ε n⊆thinPhysicalSet k D ε := by
  intro z hz
  exact (approximant_sandwich k hD hε n).2 hz
theorem thin_raw_smooth_open (k : ℕ) (D ε : ℝ) (n : ℕ) : IsOpen (thinRawSmoothSet k D ε n) :=
  (expBody_open (thinWallFamily k D ε) (steepness k D ε n)).preimage (thinCoordinates k).continuous_of_finiteDimensional
theorem thin_raw_smooth_convex (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (n : ℕ) :
    Convex ℝ (thinRawSmoothSet k D ε n) := by
  have hp:= (steepness_bounds k hD hε n).1
  simpa [thinRawSmoothSet,approximant, expBody] using ((expWalls_strictConvex (thinWallFamily k D ε) hp).convexOn.convex_lt 1).linear_preimage (thinCoordinates k)
def thinRawSmoothRegion (k : ℕ) (D ε : ℝ) (hD : 0<D) (hε : 0<ε) (n : ℕ) : Region (k+3) :=
  ⟨thinRawSmoothSet k D ε n,thin_raw_smooth_open k D ε n,
    (thinPhysicalRegion k D ε hD hε).bounded.subset (thin_raw_smooth_subset k hD hε n),
    thin_raw_smooth_convex k hD hε n,⟨0,thin_raw_smooth_origin k hD hε n⟩⟩
theorem thin_raw_smooth_sandwich (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (n : ℕ) :
    (fun z : Point (k+3)=>shrink n•z) '' thinPhysicalSet k D ε⊆thinRawSmoothSet k D ε n := by
  rintro z ⟨v,hv,rfl⟩
  change thinCoordinates k (shrink n•v)∈approximant k D ε n
  rw [map_smul]
  exact (approximant_sandwich k hD hε n).1 ⟨thinCoordinates k v,hv,rfl⟩
theorem thin_coordinates_injective (k : ℕ) : Function.Injective (thinCoordinates k) :=
  (RobinCapsule.splitCoordinates (k+1)).injective
theorem thin_coordinates_norm_sq (k : ℕ) (z : Point (k+3)) :
    ‖(thinCoordinates k z).2‖^2+(thinCoordinates k z).1^2=‖z‖^2 :=
  RobinCapsule.splitCoordinates_norm (k+1) z
#print axioms thin_raw_smooth_origin
#print axioms thin_raw_smooth_subset
#print axioms thin_raw_smooth_open
#print axioms thin_raw_smooth_convex
#print axioms thin_raw_smooth_sandwich
#print axioms thin_coordinates_injective
#print axioms thin_coordinates_norm_sq
end RobinFull
