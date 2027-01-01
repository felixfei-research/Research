import RobinThinPhysicalWalls
import RobinExpandedWallRegion
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinThin RobinSmoothing
set_option maxHeartbeats 900000
def thinProjectedV (k : ℕ) (D ε : ℝ) (j : RobinSmoothing.Face k) : ℝ :=
  ‖(thinPhysicalWall k D ε j).comp (tailEmbed (k+1))‖
theorem thin_projected_v_axial (k : ℕ) (D ε : ℝ) (s : Bool) :
    thinProjectedV k D ε (.inl s)=0 := by rw [thinProjectedV,thin_projected_wall_eq,norm_zero]
theorem thin_projected_v_coord (k : ℕ) (D ε : ℝ) (i : Fin (k+2)) (s : Bool) :
    thinProjectedV k D ε (.inr (.inl (i,s)))=1 := by rw [thinProjectedV,thin_projected_wall_eq,cross_wall_norm_coord]
theorem thin_projected_v_diag (k : ℕ) (D ε : ℝ) (s t r : Bool) :
    thinProjectedV k D ε (.inr (.inr (s,t,r)))=Real.sqrt 2 := by rw [thinProjectedV,thin_projected_wall_eq,cross_wall_norm_diag]
def thinProjectedExpansion (k : ℕ) (D ε : ℝ) (hD : 0<D) (hε : 0<ε) (t : ℝ) : Region (k+3) :=
  expandedWallRegion (thinPhysicalRegion k D ε hD hε) (thinPhysicalWall k D ε)
    (thinWallOffset k D ε) (thinProjectedV k D ε) (thin_physical_wall_offset_pos k hD hε)
    (fun j=>norm_nonneg _) (thin_physical_wall_eq k hD hε) t
theorem thin_expanded_slice (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (t x : ℝ) (y : Point (k+2)) :
    axialJoin (k+1) x y∈(thinProjectedExpansion k D ε hD hε t).carrier ↔
      |x|<D/2 ∧ y∈crossCutBox k (ε+max t 0) (ε*shape D x+(2-Real.sqrt 2)*max t 0) := by
  change (∀ j,thinPhysicalWall k D ε j (axialJoin (k+1) x y)<thinWallOffset k D ε j+max t 0*thinProjectedV k D ε j) ↔ _
  have H : thinCoordinates k (axialJoin (k+1) x y)=(x,y):=axial_join_coordinates (k+1) x y
  have H0 : (thinCoordinates k).toContinuousLinearMap (axialJoin (k+1) x y)=(x,y):=H
  simp only [thinPhysicalWall,ContinuousLinearMap.comp_apply,H0,Sum.forall,thinWallLinear,thinWallOffset,
    thin_projected_v_axial,thin_projected_v_coord,thin_projected_v_diag,smul_apply,smul_eq_mul,axial_apply,transverse_apply,
    add_apply,mul_zero,add_zero,mul_one,Prod.forall]
  rw [all_sign_lt_iff]
  have hy : (∀ (i : Fin (k+2)) (s : Bool),sign s*y i<ε+max t 0) ↔ ∀ i : Fin (k+2),|y i|<ε+max t 0 := by
    simp only [all_sign_lt_iff]
  rw [hy]
  have hτ : 0≤ε/(5*D):=by positivity
  have hz : (∀ (s τ σ : Bool),sign s*(y 0+sign τ*y 1)+(ε/(5*D)*sign σ)*x<2*ε+max t 0*Real.sqrt 2) ↔
      |y 0+y 1|<2*(ε+max t 0)-(ε*shape D x+(2-Real.sqrt 2)*max t 0) ∧
      |y 0-y 1|<2*(ε+max t 0)-(ε*shape D x+(2-Real.sqrt 2)*max t 0) := by
    have he : 2*ε+max t 0*Real.sqrt 2-ε/(5*D)*|x|=2*(ε+max t 0)-(ε*shape D x+(2-Real.sqrt 2)*max t 0) := by
      unfold shape
      ring
    rw [←he]
    constructor
    · intro h
      have hh (τ : Bool) := (cuts_with_signs x (y 0+sign τ*y 1) (2*ε+max t 0*Real.sqrt 2) (ε/(5*D)) hτ).mp (fun s σ=>h s τ σ)
      simpa [sign,sub_eq_add_neg] using And.intro (hh true) (hh false)
    · intro h s τ σ
      refine (cuts_with_signs x (y 0+sign τ*y 1) (2*ε+max t 0*Real.sqrt 2) (ε/(5*D)) hτ).mpr ?_ s σ
      cases τ
      · simpa [sign,sub_eq_add_neg] using h.2
      · simpa [sign] using h.1
  rw [hz]
  rfl
#print axioms thin_projected_v_axial
#print axioms thin_projected_v_coord
#print axioms thin_projected_v_diag
#print axioms thin_expanded_slice
end RobinFull
