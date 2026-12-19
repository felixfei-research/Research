import MakPatchBoundary
open Finset Set
namespace MakWindow
variable {U V : Type*} [DecidableEq U] [DecidableEq V]

noncomputable def chartNeighbours (A : CostPatch U) (x : U) (S : ℝ) : Finset U := by
  classical
  exact A.vertices.filter (fun y => A.adjacent x y ∧ A.cost x y≤S)

theorem chartNeighbours_member (A : CostPatch U) (x y : U) (S : ℝ) :
    y∈chartNeighbours A x S ↔ y∈A.vertices ∧ A.adjacent x y ∧ A.cost x y≤S := by
  classical
  simp [chartNeighbours]

/-- Complete crossing rows inside an expanded matching ball agree at an
interior cutoff when the observed labels all avoid that cutoff. -/
theorem chart_neighborhood_maps (A : CostPatch U) (B : CostPatch V) (e : U ↪ V)
    (δ S : ℝ) (hδ : 0≤δ) (h : A.matches B e δ)
    (x : U) (hx : x∈A.vertices)
    (hGap : ∀ y∈B.vertices, B.adjacent (e x) y →
      δ < |B.cost (e x) y - S|) :
    (chartNeighbours A x S).map e = chartNeighbours B (e x) S := by
  ext y
  constructor
  · intro hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hy
    obtain ⟨hA,hAdj,hS⟩ := (chartNeighbours_member A x a S).mp ha
    have hB := h.1 (e a) |>.mpr ⟨_,hA,rfl⟩
    have hAdj' := (h.2 x hx a hA).1.mp hAdj
    have he := (h.2 x hx a hA).2 hAdj
    have hg := hGap _ hB hAdj'
    apply (chartNeighbours_member B (e x) (e a) S).mpr
    refine ⟨hB,hAdj',?_⟩
    by_contra hn
    have hlt := lt_of_not_ge hn
    rw [abs_of_pos (sub_pos.mpr hlt)] at hg
    have hh := (abs_le.mp he).1
    linarith
  · intro hy
    obtain ⟨hB,hAdj',hS'⟩ := (chartNeighbours_member B (e x) y S).mp hy
    obtain ⟨a,ha,rfl⟩ := (h.1 y).mp hB
    have hAdj := (h.2 x hx a ha).1.mpr hAdj'
    have he := (h.2 x hx a ha).2 hAdj
    have hg := hGap _ hB hAdj'
    rw [abs_of_nonpos (sub_nonpos.mpr hS')] at hg
    exact mem_map.mpr ⟨a,(chartNeighbours_member _ _ _ _).mpr
      ⟨ha,hAdj,by linarith [(abs_le.mp he).2]⟩,rfl⟩

theorem finite_chart_gap {A : CostPatch V} (x : V) (S : ℝ)
    (h : ∀ y∈A.vertices, A.adjacent x y → A.cost x y≠S) :
    ∃ δ > (0:ℝ), ∀ y∈A.vertices, A.adjacent x y → δ < |A.cost x y-S| := by
  classical
  let T := A.vertices.filter (A.adjacent x)
  by_cases hT : T.Nonempty
  · let d := fun y : V => |A.cost x y-S|
    obtain ⟨y,hy,hmin⟩ := exists_min_image T d hT
    have hf := mem_filter.mp hy
    have hd : 0<d y := abs_pos.mpr (sub_ne_zero.mpr (h y hf.1 hf.2))
    exact ⟨d y/2,by positivity,fun z hz hz' =>
      (half_lt_self hd).trans_le (hmin z (mem_filter.mpr ⟨hz,hz'⟩))⟩
  · refine ⟨1,by norm_num,fun y hy ha => ?_⟩
    exact (hT ⟨y,mem_filter.mpr ⟨hy,ha⟩⟩).elim

end MakWindow
