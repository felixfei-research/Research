import EndoPrintedConnected
import Mathlib.Analysis.Calculus.ContDiff.Basic

open Set Filter MeasureTheory EndoSpray EndoJordan
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected

abbrev PlaneMass := Lp ℝ 2 (volume : Measure Plane)
abbrev PlaneGrad := Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume : Measure Plane)
abbrev GradGraph := PlaneMass × PlaneGrad

def actualGradient (f : Plane→ℝ) (x : Plane) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![fderiv ℝ f x (1,0),fderiv ℝ f x (0,1)]

def physicalDirCore (Ω : Set Plane) : Set GradGraph :=
  {u | ∃ f : Plane→ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f ∧ HasCompactSupport f ∧ tsupport f⊆Ω ∧
    ((u.1 : Plane→ℝ) =ᵐ[(volume : Measure Plane)] f) ∧
    ((u.2 : Plane→EuclideanSpace ℝ (Fin 2)) =ᵐ[(volume : Measure Plane)] actualGradient f)}

theorem physicalDirCore_mono {Ω Ξ : Set Plane} (h : Ω⊆Ξ) :
    physicalDirCore Ω ⊆ physicalDirCore Ξ := by
  rintro u ⟨f,hf,hK,hs,h0,h1⟩
  exact ⟨f,hf,hK,hs.trans h,h0,h1⟩

def physicalCutCore (D : ℝ) (q : ℕ) (A : ℕ→Bool) : Set GradGraph :=
  (⋃ i : RoomId q, physicalDirCore (openRoomAt D q A i)) ∪
  (⋃ i : PassageId q, physicalDirCore (openPassAt D q A i))

theorem actual_cut_core_extension (D : ℝ) (q : ℕ) (A : ℕ→Bool) :
    physicalCutCore D q A ⊆ physicalDirCore (assembledDomain D q A) := by
  intro u hu
  rcases hu with hu|hu
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    exact physicalDirCore_mono (openRoomAt_subdomain i) hi
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    apply physicalDirCore_mono _ hi
    unfold openPassAt
    rw [←closed_rect_inner_eq]
    exact interior_mono (closedPassAt_sub_closed D q A i)

#print axioms actual_cut_core_extension
end EndoConnected
