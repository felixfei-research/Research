import EndoJordanBody
import EndoTubeRectangle
noncomputable section
namespace EndoJordan
open Set Filter Metric
open scoped BigOperators Topology

theorem rect_regular {x y w h : ℝ} (hw : 0<w) (hh : 0<h) :
    closure (interior (rect x y w h)) = rect x y w h := by
  have e : closure (openRect x y w h) = rect x y w h := by
    unfold openRect rect
    rw [closure_prod_eq, closure_Ioo (lt_add_of_pos_right _ hw).ne,
      closure_Ioo (lt_add_of_pos_right _ hh).ne]
  have hin : openRect x y w h ⊆ interior (rect x y w h) := by
    apply interior_maximal _ (isOpen_Ioo.prod isOpen_Ioo)
    exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  exact le_antisymm (closure_minimal interior_subset (isClosed_rect _ _ _ _))
    (e.symm.trans_le (closure_mono hin))

theorem block_regular (D : ℝ) (q n : ℕ) (A : Bool) :
    closure (interior (assembledBlock D q n A)) = assembledBlock D q n A := by
  let K := assembledBlock D q n A
  apply le_antisymm (closure_minimal interior_subset (assembledBlock_isClosed _ _ _ _))
  have hrect (Q : Set Plane) (hQ : closure (interior Q)=Q) (hsub : Q⊆K) :
      Q⊆closure (interior K) := by
    rw [← hQ]
    exact closure_mono (interior_mono hsub)
  intro z hz
  unfold assembledBlock at hz
  rcases hz with ((hR|hH)|hV)|hI
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hR
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    exact hrect _ (rect_regular (roomWidth_pos _ _ _ _ _) (radius_pos _ _ _))
      (fun x hx => Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hx⟩⟩)))) hj
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hH
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    exact hrect _ (rect_regular (gap_pos _ _ _) (gap_pos _ _ _))
      (fun x hx => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hx⟩⟩)))) hj
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hV
    exact hrect _ (rect_regular (gap_pos _ _ _) (gap_pos _ _ _))
      (fun x hx => Or.inl (Or.inr (mem_iUnion.mpr ⟨i,hx⟩))) hi
  · have h : 0 < interGap D q n := mul_pos (radius_pos _ _ _) (Real.exp_pos _)
    exact hrect _ (rect_regular h h) (fun _ hx => Or.inr hx) hI

theorem assembledBlock_nonempty (D : ℝ) (q n : ℕ) (A : Bool) :
    (assembledBlock D q n A).Nonempty := by
  let x := originX D q n+boxX D q n
  let y := (min (radius D q n) (radius D q (n+1))-interGap D q n)/2
  have h : 0 < interGap D q n := mul_pos (radius_pos _ _ _) (Real.exp_pos _)
  refine ⟨(x,y),Or.inr ?_⟩
  change (x≤x ∧ x≤x+interGap D q n) ∧ (y≤y ∧ y≤y+interGap D q n)
  exact ⟨⟨le_rfl,by linarith⟩,⟨le_rfl,by linarith⟩⟩

def assembledDomain (D : ℝ) (q : ℕ) (A : ℕ→Bool) : Set Plane :=
   interior (assembledClosed D q A)

theorem assembledDomain_closure {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    closure (assembledDomain D q A) = assembledClosed D q A :=
  closed_incident_rooms_are_closure_of_open_core _ _ (fun n => assembledBlock_isClosed _ _ _ _)
    (assembled_tails_in_ball hD hD₂ q hq A) (fun n => block_regular _ _ _ _)
    (fun n => assembledBlock_nonempty _ _ _ _)

theorem actual_boundary_eq_removed_interior {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    frontier (assembledDomain D q A) = assembledClosed D q A \ assembledDomain D q A := by
  rw [frontier,assembledDomain_closure hD hD₂ q hq A]
  unfold assembledDomain
  rw [interior_interior]

#print axioms actual_boundary_eq_removed_interior
end EndoJordan
