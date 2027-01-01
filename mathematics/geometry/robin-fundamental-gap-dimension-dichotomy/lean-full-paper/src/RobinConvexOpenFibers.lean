import RobinPlaneFubini
import RobinSliceShiftLower
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 900000
def convexOpenFiber (K : Region 2) (x : ℝ) : Set ℝ := {y | planeCart x y∈K.carrier}
theorem convex_open_fiber_open (K : Region 2) (x : ℝ) : IsOpen (convexOpenFiber K x) :=
  K.open_carrier.preimage (continuous_planeCart_y x)
theorem convex_open_fiber_convex (K : Region 2) (x : ℝ) : Convex ℝ (convexOpenFiber K x) := by
  intro y hy z hz a b ha hb hab
  change planeCart x (a*y+b*z)∈K.carrier
  have h:=K.convex hy hz ha hb hab
  rw [←planeCart_affine,←add_mul,hab,one_mul] at h
  exact h
theorem convex_open_fiber_bounded (K : Region 2) (x : ℝ) : Bornology.IsBounded (convexOpenFiber K x) := by
  have H : convexOpenFiber K x⊆euclideanY '' K.carrier := by
    intro y hy
    exact ⟨planeCart x y,hy,rfl⟩
  exact (euclideanY_lipschitz.isBounded_image K.bounded).subset H
theorem convex_open_fiber_eq (K : Region 2) (x : ℝ) :
    convexOpenFiber K x=Ioo (sInf (convexOpenFiber K x)) (sSup (convexOpenFiber K x)) := by
  let S:=convexOpenFiber K x
  have hB := convex_open_fiber_bounded K x
  have hO := convex_open_fiber_open K x
  have hC := convex_open_fiber_convex K x
  by_cases hN : S.Nonempty
  · ext y
    constructor
    · intro hy
      have H:=Metric.mem_nhds_iff.mp (hO.mem_nhds hy)
      obtain ⟨r,hr,hrS⟩:=H
      have h1 : y-r/2∈S := hrS (by rw [mem_ball,Real.dist_eq];rw [show y-r/2-y= -(r/2) by ring,abs_neg,abs_of_pos (by positivity)];linarith)
      have h2 : y+r/2∈S := hrS (by rw [mem_ball,Real.dist_eq];rw [show y+r/2-y=r/2 by ring,abs_of_pos (by positivity)];linarith)
      exact ⟨(csInf_le hB.bddBelow h1).trans_lt (by linarith), (show y<y+r/2 by linarith).trans_le (le_csSup hB.bddAbove h2)⟩
    · intro hy
      obtain ⟨l,hl,hl'⟩:=exists_lt_of_csInf_lt hN hy.1
      obtain ⟨r,hr,hr'⟩:=exists_lt_of_lt_csSup hN hy.2
      have hDen : 0<r-l:=by linarith
      have h:=hC hl hr (div_nonneg (by linarith) hDen.le : 0≤(r-y)/(r-l))
        (div_nonneg (by linarith) hDen.le : 0≤(y-l)/(r-l))
        (show (r-y)/(r-l)+(y-l)/(r-l)=1 by field_simp [hDen.ne'];ring)
      change (r-y)/(r-l)*l+(y-l)/(r-l)*r∈S at h
      convert h using 1
      field_simp [hDen.ne'];ring
  · have hE : S=∅:=Set.not_nonempty_iff_eq_empty.mp hN
    change S=Ioo (sInf S) (sSup S)
    simp [hE]
#print axioms convex_open_fiber_open
#print axioms convex_open_fiber_convex
#print axioms convex_open_fiber_bounded
#print axioms convex_open_fiber_eq
end RobinFull
