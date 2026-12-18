import EndoJordanLocalBoundary
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Normed.Lp.ProdLp
noncomputable section
namespace EndoJordan
open Set Metric
open scoped Topology ENNReal BigOperators

def verticalLine (a : ℝ) : Set Plane := {z | z.1=a}
def horizontalLine (a : ℝ) : Set Plane := {z | z.2=a}

theorem vertical_isometry (a : ℝ) : Isometry (fun t : ℝ => (a,t)) := by
  apply Isometry.of_dist_eq
  intro x y
  simp [Prod.dist_eq]
theorem horizontal_isometry (a : ℝ) : Isometry (fun t : ℝ => (t,a)) := by
  apply Isometry.of_dist_eq
  intro x y
  simp [Prod.dist_eq]

theorem dimH_vertical (a : ℝ) : dimH (verticalLine a)=1 := by
  have H := (vertical_isometry a).dimH_image (univ : Set ℝ)
  rw [Real.dimH_univ] at H
  have hset : verticalLine a=(fun t : ℝ => (a,t)) '' univ := by
    ext z
    constructor
    · intro zH
      have eh : z.1=a := zH
      exact ⟨z.2,mem_univ _,Prod.ext eh.symm rfl⟩
    · rintro ⟨t,ht,rfl⟩
      rfl
  rw [hset,H]

theorem dimH_horizontal (a : ℝ) : dimH (horizontalLine a)=1 := by
  have H := (horizontal_isometry a).dimH_image (univ : Set ℝ)
  rw [Real.dimH_univ] at H
  have hset : horizontalLine a=(fun t : ℝ => (t,a)) '' univ := by
    ext z
    constructor
    · intro zH
      have eh : z.2=a := zH
      exact ⟨z.1,mem_univ _,Prod.ext rfl eh.symm⟩
    · rintro ⟨t,ht,rfl⟩
      rfl
  rw [hset,H]

theorem dimH_rectangle_frontier_le (x y w h : ℝ) : dimH (frontier (rect x y w h))≤1 := by
  have sub : frontier (rect x y w h) ⊆
      verticalLine x ∪ verticalLine (x+w) ∪ horizontalLine y ∪ horizontalLine (y+h) := by
    intro z hz
    rw [(isClosed_rect x y w h).frontier_eq] at hz
    simp only [rect,interior_prod_eq,interior_Icc,mem_diff,mem_prod,mem_Icc,mem_Ioo] at hz
    simp only [mem_union,verticalLine,horizontalLine,mem_setOf_eq]
    by_contra! h'
    exact hz.2 ⟨⟨lt_of_le_of_ne hz.1.1.1 h'.1.1.1.symm,
      lt_of_le_of_ne hz.1.1.2 h'.1.1.2⟩,
      ⟨lt_of_le_of_ne hz.1.2.1 h'.1.2.symm,lt_of_le_of_ne hz.1.2.2 h'.2⟩⟩
  exact (dimH_mono sub).trans (by simp [dimH_union,dimH_vertical,dimH_horizontal])

def edgeEnvelope (D : ℝ) (q n : ℕ) (A : Bool) : Set Plane :=
   (⋃ (i : Fin (rows q n)) (j : Fin (2*rows q n)), frontier (room D q n A i.val j.val)) ∪
   (⋃ (i : Fin (rows q n)) (j : Fin (2*rows q n-1)), frontier (horizontalPassage D q n A i.val j.val)) ∪
   (⋃ i : Fin (rows q n-1), frontier (verticalPassage D q n A i.val)) ∪ frontier (interPassage D q n)

theorem dimH_edgeEnvelope (D : ℝ) (q n : ℕ) (A : Bool) :
    dimH (edgeEnvelope D q n A) ≤ 1 := by
  simp only [edgeEnvelope,dimH_union,dimH_iUnion,max_le_iff,iSup_le_iff]
  exact ⟨⟨⟨fun i j => dimH_rectangle_frontier_le _ _ _ _,
    fun i j => dimH_rectangle_frontier_le _ _ _ _⟩,
    fun i => dimH_rectangle_frontier_le _ _ _ _⟩,dimH_rectangle_frontier_le _ _ _ _⟩

theorem actual_boundary_in_edges {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    frontier (assembledDomain D q A) ⊆ {terminalPoint D q} ∪ ⋃ n,edgeEnvelope D q n (A n) := by
  intro z hz
  rw [actual_boundary_eq_removed_interior hD hD₂ q hq A] at hz
  rcases hz.1 with hp|hu
  · exact Or.inl hp
  obtain ⟨n,hn⟩ := mem_iUnion.mp hu
  apply Or.inr
  apply mem_iUnion.mpr
  refine ⟨n,?_⟩
  have E (Q : Set Plane) (hc : IsClosed Q) (hs : Q⊆assembledBlock D q n (A n)) (hzQ : z∈Q) :
      z∈frontier Q := by
    rw [hc.frontier_eq]
    exact ⟨hzQ,fun h => hz.2 (interior_mono
      (hs.trans (fun y hy => Or.inr (mem_iUnion.mpr ⟨n,hy⟩))) h)⟩
  rcases hn with ((hR|hH)|hV)|hI
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hR
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    exact Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,E _ (isClosed_rect _ _ _ _)
      (fun _ hy => Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hy⟩⟩)))) hj⟩⟩)))
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hH
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,E _ (isClosed_rect _ _ _ _)
      (fun _ hy => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hy⟩⟩)))) hj⟩⟩)))
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hV
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i,E _ (isClosed_rect _ _ _ _)
      (fun _ hy => Or.inl (Or.inr (mem_iUnion.mpr ⟨i,hy⟩))) hi⟩))
  · exact Or.inr (E _ (isClosed_rect _ _ _ _) (fun _ hy => Or.inr hy) hI)

theorem body_nonnegative_x {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool) :
    assembledClosed D q A ⊆ Ici 0 ×ˢ (univ : Set ℝ) := by
  have H (n : ℕ) : 0≤boxX D q n+interGap D q n :=
    add_nonneg (boxX_pos _ _ _).le (mul_nonneg (radius_pos _ _ _).le (Real.exp_pos _).le)
  intro z hz
  refine ⟨?_,mem_univ _⟩
  rcases hz with hz|hz
  · have ez : z=terminalPoint D q := hz
    rw [ez]
    exact tsum_nonneg H
  · obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    have hb := assembledBlock_contained D hD q n (A n) hn
    exact (Finset.sum_nonneg fun i _ => H i).trans hb.1.1

theorem initial_vertical_edge {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    (fun t : ℝ => (0,t)) '' Ioo 0 (radius D q 0) ⊆ frontier (assembledDomain D q A) := by
  rintro z ⟨t,ht,rfl⟩
  rw [actual_boundary_eq_removed_interior hD hD₂ q hq A]
  have hR : 0<rows q 0 := by simp [rows]
  let i : Fin (rows q 0) := ⟨0,hR⟩
  let j : Fin (2*rows q 0) := ⟨0,by omega⟩
  refine ⟨Or.inr (mem_iUnion.mpr ⟨0,Or.inl (Or.inl (Or.inl
    (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,?_⟩⟩)))⟩),?_⟩
  · simp [i,j,room,rect,colX,originX,rowY,(roomWidth_pos D q 0 (A 0) 0).le,ht.1.le,ht.2.le]
  · intro h
    have H := interior_mono (body_nonnegative_x (by linarith) q A) h
    rw [interior_prod_eq,interior_Ici,interior_univ] at H
    have hz : (0:ℝ)<0 := H.1
    exact (lt_irrefl _) hz

theorem actual_boundary_dim_one {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    dimH (frontier (assembledDomain D q A)) = 1 := by
  apply le_antisymm
  · exact (dimH_mono (actual_boundary_in_edges hD hD₂ q hq A)).trans (by
      simp only [dimH_union,dimH_singleton,dimH_iUnion,max_le_iff,zero_le,iSup_le_iff,true_and]
      exact fun n => dimH_edgeEnvelope D q n (A n))
  · have H := dimH_mono (initial_vertical_edge hD hD₂ q hq A)
    rw [(vertical_isometry 0).dimH_image] at H
    have h : (interior (Ioo (0:ℝ) (radius D q 0))).Nonempty := by
      rw [isOpen_Ioo.interior_eq]
      exact nonempty_Ioo.mpr (radius_pos _ _ _)
    have eq := Real.dimH_of_nonempty_interior h
    rw [Module.finrank_self] at eq
    simpa [eq] using H

theorem euclidean_actual_boundary_dim_one {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    dimH ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm '' frontier (assembledDomain D q A)) = 1 := by
  rw [ContinuousLinearEquiv.dimH_image,actual_boundary_dim_one hD hD₂ q hq A]

#print axioms euclidean_actual_boundary_dim_one
end EndoJordan
