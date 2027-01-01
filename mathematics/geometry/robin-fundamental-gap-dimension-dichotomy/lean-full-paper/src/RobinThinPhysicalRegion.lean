import RobinCrossCutPressure
import RobinThinDiameter
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinThin
set_option maxHeartbeats 900000
def thinCoordinates (k : ℕ) : Point (k+3)→ₗ[ℝ] ThinPoint k where
  toFun z := RobinCapsule.splitCoordinates (k+1) z
  map_add' x y := by
    apply Prod.ext
    · rfl
    · ext i
      change (x+y) ((0:Fin (k+3)).succAbove i)=x ((0:Fin (k+3)).succAbove i)+y ((0:Fin (k+3)).succAbove i)
      rfl
  map_smul' a x := by
    apply Prod.ext
    · rfl
    · ext i
      change (a•x) ((0:Fin (k+3)).succAbove i)=a*x ((0:Fin (k+3)).succAbove i)
      rfl
def thinPhysicalSet (k : ℕ) (D ε : ℝ) : Set (Point (k+3)) :=
  (thinCoordinates k) ⁻¹' thinCutCube k D ε
theorem thin_physical_set_open (k : ℕ) (D ε : ℝ) : IsOpen (thinPhysicalSet k D ε) :=
  (thinCutCube_isOpen k D ε).preimage (thinCoordinates k).continuous_of_finiteDimensional
theorem thin_physical_set_convex (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) : Convex ℝ (thinPhysicalSet k D ε) :=
  (thinCutCube_convex k hD hε).linear_preimage (thinCoordinates k)
theorem thin_physical_origin (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    (0 : Point (k+3))∈thinPhysicalSet k D ε := by
  change thinCoordinates k 0∈thinCutCube k D ε
  rw [map_zero]
  exact thinCutCube_origin k hD hε
theorem thin_physical_bound (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (z : Point (k+3)) (hz : z∈thinPhysicalSet k D ε) : ‖z‖≤D+(k+3)*ε := by
  let p:=thinCoordinates k z
  have hP : p∈thinCutCube k D ε:=hz
  have h0 : |p.1|<D/2 := hP.1
  have h1 (i : Fin (k+2)) : |p.2 i|<ε := hP.2.1 i
  have htail : ‖p.2‖^2≤(k+2:ℝ)*ε^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    have H := Finset.sum_le_sum (fun i (_:i∈(Finset.univ : Finset (Fin (k+2))))=>
      show (p.2 i)^2≤ε^2 from by nlinarith [abs_lt.mp (h1 i)])
    simpa using H
  have hnorm : ‖p.2‖^2+p.1^2=‖z‖^2 := RobinCapsule.splitCoordinates_norm (k+1) z
  have hc : 0≤(k:ℝ) := Nat.cast_nonneg k
  have hh : (k+2:ℝ)*ε^2≤((k+3:ℝ)*ε)^2 := by
    nlinarith [mul_nonneg hc (sq_nonneg ε),mul_nonneg (sq_nonneg (k:ℝ)) (sq_nonneg ε)]
  have hax : p.1^2≤D^2 := by nlinarith [abs_lt.mp h0]
  have Hsq : ‖z‖^2 ≤ (D+(k+3:ℝ)*ε)^2 := by
    nlinarith [mul_nonneg hc (mul_nonneg hD.le hε.le),mul_nonneg hD.le hε.le]
  exact le_of_sq_le_sq Hsq (by positivity)

def thinPhysicalRegion (k : ℕ) (D ε : ℝ) (hD : 0<D) (hε : 0<ε) : Region (k+3) :=
  ⟨thinPhysicalSet k D ε,thin_physical_set_open k D ε,
    (isBounded_closedBall (x:=0) (r:=D+(k+3)*ε)).subset (fun z hz=>by simpa [mem_closedBall,dist_zero_right] using thin_physical_bound k hD hε z hz),
    thin_physical_set_convex k hD hε,⟨0,thin_physical_origin k hD hε⟩⟩
def thinPhysicalCentered (k : ℕ) (D ε : ℝ) (hD : 0<D) (hε : 0<ε) : CenteredRegion (k+3) :=
  ⟨thinPhysicalRegion k D ε hD hε,0,thin_physical_origin k hD hε⟩
theorem thin_physical_slice (k : ℕ) {D ε x : ℝ} (hD : 0<D) (hε : 0<ε) (hx : |x|<D/2) (y : Point (k+2)) :
    axialJoin (k+1) x y∈thinPhysicalSet k D ε ↔ y∈crossCutBox k ε (ε*shape D x) := by
  change thinCoordinates k (axialJoin (k+1) x y)∈thinCutCube k D ε ↔ _
  have H : thinCoordinates k (axialJoin (k+1) x y)=(x,y) := axial_join_coordinates (k+1) x y
  rw [H]
  change (|x|<D/2 ∧ (∀ j,|y j|<ε) ∧ |y 0+y 1|<ε*(2-shape D x) ∧ |y 0-y 1|<ε*(2-shape D x)) ↔ _
  have he : ε*(2-shape D x)=2*ε-ε*shape D x := by ring
  rw [he]
  simp [hx,crossCutBox]
#print axioms thin_physical_set_open
#print axioms thin_physical_set_convex
#print axioms thin_physical_origin
#print axioms thin_physical_bound
#print axioms thin_physical_slice
end RobinFull
