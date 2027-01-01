import RobinThinPhysicalRegion
import RobinSmoothThin
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinThin RobinSmoothing
set_option maxHeartbeats 800000
def thinPhysicalWall (k : ℕ) (D ε : ℝ) (j : RobinSmoothing.Face k) : Point (k+3)→L[ℝ]ℝ :=
  (thinWallLinear k D ε j).comp (thinCoordinates k).toContinuousLinearMap
theorem thin_physical_wall_eq (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    thinPhysicalSet k D ε={z | ∀ j,thinPhysicalWall k D ε j z<thinWallOffset k D ε j} := by
  ext z
  change thinCoordinates k z∈thinCutCube k D ε ↔ _
  rw [←thin_real_polytope k hD hε]
  simp [RobinSmoothing.polytope,RobinSmoothing.wall,thinWallFamily,thinPhysicalWall,sub_lt_zero]
theorem thin_physical_wall_offset_pos (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (j : RobinSmoothing.Face k) : 0<thinWallOffset k D ε j := by
  rcases j with j|j
  · simp [thinWallOffset,hD]
  · rcases j with j|j <;> simp [thinWallOffset,hε]
theorem thin_physical_wall_tail (k : ℕ) (D ε : ℝ) (j : RobinSmoothing.Face k)
    (y : Point (k+2)) :
    thinPhysicalWall k D ε j (tailEmbed (k+1) y)=thinWallLinear k D ε j (0,y) := by
  change thinWallLinear k D ε j (thinCoordinates k (tailEmbed (k+1) y))=_
  have H := axial_join_coordinates (k+1) 0 y
  have H0 : EuclideanSpace.single (0:Fin (k+3)) (0:ℝ)=0 := by ext i; simp [EuclideanSpace.single_apply]
  simpa [axialJoin,thinCoordinates,H0] using congrArg (thinWallLinear k D ε j) H
theorem thin_projected_wall_eq (k : ℕ) (D ε : ℝ) (j : RobinSmoothing.Face k) :
    (thinPhysicalWall k D ε j).comp (tailEmbed (k+1))=
      match j with
      | .inl _=>0
      | .inr (.inl (i,s))=>crossWallL k (.inl (i,s))
      | .inr (.inr (s,t,_))=>crossWallL k (.inr (s,t)) := by
  ext y
  rw [ContinuousLinearMap.comp_apply,thin_physical_wall_tail]
  rcases j with j|j
  · simp [thinWallLinear]
  · rcases j with ⟨i,s⟩|⟨s,t,r⟩
    · simp [thinWallLinear,cross_wall_coord]
    · simp [thinWallLinear,cross_wall_diag]; ring
#print axioms thin_physical_wall_eq
#print axioms thin_physical_wall_offset_pos
#print axioms thin_physical_wall_tail
#print axioms thin_projected_wall_eq
end RobinFull
