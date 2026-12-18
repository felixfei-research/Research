import Init.Data.Rat

namespace SylvesterPentagon
abbrev Point := Rat × Rat
def eps : Rat := 1 / 100
def vertices : List Point := [(0,0),(eps,0),(1,eps),(1,1),(0,1)]
def cross (p q : Point) : Rat := p.1 * q.2 - p.2 * q.1
def chain : List Point → Rat
  | p :: q :: rest => cross p q + chain (q :: rest)
  | _ => 0
def twiceArea (ps : List Point) : Rat := chain (ps ++ ps.take 1)
def area : Rat := twiceArea vertices / 2
def normalized : List Point := vertices.map (fun p => (p.1 / eps, eps * p.2 / area))
def lower : Rat := 1 - 3 / area * (eps + 1 / (4 * (area * area)))
theorem area_exact : area = 19901 / 20000 := by decide +kernel
theorem normalized_area : twiceArea normalized / 2 = 1 := by decide +kernel
theorem normalized_base : normalized.take 2 = [(0, 0), (1, 0)] := by decide +kernel
theorem lower_exact : lower = 1644157209101 / 7881787089701 := by decide +kernel
theorem difference_exact : lower - 5/36 = 19780724079131 / 283744335229236 := by decide +kernel
theorem witness : 5/36 < (1043 : Rat)/5000 ∧ (1043 : Rat)/5000 < lower := by decide +kernel
#print axioms area_exact
#print axioms normalized_area
#print axioms normalized_base
#print axioms lower_exact
#print axioms difference_exact
#print axioms witness
def subPoint (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)
def turn (p q r : Point) : Rat := cross (subPoint q p) (subPoint r p)
def edges (ps : List Point) : List (Point × Point) :=
  List.zip ps (ps.drop 1 ++ ps.take 1)

/-- All nonincident vertices lie strictly left of each directed boundary edge. -/
def strictlySupported (ps : List Point) : Bool :=
  (edges ps).all (fun (p,q) =>
    ps.all (fun r => decide (r = p ∨ r = q ∨ 0 < turn p q r)))

theorem original_support_edges : strictlySupported vertices = true := by decide +kernel
theorem normalized_support_edges : strictlySupported normalized = true := by decide +kernel
theorem normalized_vertices_above_floor :
    normalized.all (fun p => decide (0 ≤ p.2)) = true := by decide +kernel
theorem normalized_floor_only_endpoints :
    normalized.filter (fun p => decide (p.2 = 0)) = [(0, 0), (1, 0)] := by decide +kernel

theorem normalized_orientations (p q r : Point)
    (he : (p,q) ∈ edges normalized) (hr : r ∈ normalized)
    (hp : r ≠ p) (hq : r ≠ q) : 0 < turn p q r := by
  have h := List.all_eq_true.mp normalized_support_edges (p,q) he
  have ht := List.all_eq_true.mp h r hr
  exact (of_decide_eq_true ht).resolve_left hp |>.resolve_left hq

theorem normalized_vertex_floor_support (p : Point) (hp : p ∈ normalized) :
    0 ≤ p.2 ∧ (p.2 = 0 ↔ p = (0,0) ∨ p = (1,0)) := by
  have hs := List.all_eq_true.mp normalized_vertices_above_floor p hp
  refine ⟨of_decide_eq_true hs, ?_⟩
  constructor
  · intro h
    have hm : p ∈ normalized.filter (fun v => decide (v.2 = 0)) :=
      List.mem_filter.mpr ⟨hp, decide_eq_true h⟩
    simpa [normalized_floor_only_endpoints] using hm
  · rintro (rfl | rfl) <;> rfl

#print axioms normalized_orientations
#print axioms normalized_vertex_floor_support
#print axioms original_support_edges
#print axioms normalized_support_edges
#print axioms normalized_vertices_above_floor
#print axioms normalized_floor_only_endpoints
end SylvesterPentagon
