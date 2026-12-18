import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Set
open scoped BigOperators
namespace SylvesterTriangle
abbrev Plane := ℝ × ℝ
variable {ι : Type*} [Fintype ι]
noncomputable def combine (v : ι → Plane) : (ι → ℝ) →ₗ[ℝ] Plane :=
  ∑ i : ι, (LinearMap.proj (R := ℝ) i).smulRight (v i)
theorem combine_apply (v : ι → Plane) (w : ι → ℝ) :
    combine v w = ∑ i, w i • v i := by simp [combine, LinearMap.sum_apply]
theorem hull_range_simplex (v : ι → Plane) :
    convexHull ℝ (range v) = combine v '' stdSimplex ℝ ι := by
  classical
  rw [← convexHull_basis_eq_stdSimplex, LinearMap.image_convexHull, ← range_comp]
  congr 1
  ext p
  simp only [mem_range, Function.comp_apply]
  constructor <;> rintro ⟨i, rfl⟩ <;> refine ⟨i, ?_⟩
  · simp [combine_apply]
  · simp [combine_apply]

theorem closed_mem_moving_hull {X : Type*} [TopologicalSpace X]
    (p : X → Plane) (v : X → ι → Plane) (hp : Continuous p)
    (hv : ∀ i, Continuous fun x => v x i) :
    IsClosed {x | p x ∈ convexHull ℝ (range (v x))} := by
  let S := { q : X × ↥(stdSimplex ℝ ι) | p q.1 = combine (v q.1) q.2.val }
  have hS : IsClosed S := by
    apply isClosed_eq (hp.comp continuous_fst)
    simp only [combine_apply]
    apply continuous_finset_sum
    intro i _
    exact (((continuous_apply i).comp continuous_subtype_val).comp continuous_snd).smul
      ((hv i).comp continuous_fst)
  have he : {x | p x ∈ convexHull ℝ (range (v x))} = Prod.fst '' S := by
    ext x
    simp only [mem_setOf_eq, hull_range_simplex, mem_image]
    constructor
    · rintro ⟨w, hw, he⟩
      exact ⟨(x, ⟨w, hw⟩), he.symm, rfl⟩
    · rintro ⟨⟨y, w⟩, he, rfl⟩
      exact ⟨w.val, w.property, he.symm⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hS

theorem movingInterior_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (p : X → Plane) (v : X → ι → Plane) (hp : Continuous p)
    (hv : ∀ i, Continuous fun x => v x i) :
    MeasurableSet {x | p x ∈ interior (convexHull ℝ (range (v x)))} := by
  classical
  let D : ℕ → Plane := TopologicalSpace.denseSeq Plane
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq Plane
  let R : ℕ → ℝ := fun n => 1/((n : ℝ)+1)
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  let Test (n k : ℕ) : Set X :=
    if D k ∈ Metric.ball (0 : Plane) (R n) then
      {x | p x + D k ∈ convexHull ℝ (range (v x))} else univ
  have hTest (n k : ℕ) : MeasurableSet (Test n k) := by
    dsimp only [Test]
    split
    · exact (closed_mem_moving_hull _ v (hp.add continuous_const) hv).measurableSet
    · exact MeasurableSet.univ
  have hset : {x | p x ∈ interior (convexHull ℝ (range (v x)))} =
      ⋃ n, ⋂ k, Test n k := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
      obtain ⟨n, hn⟩ := exists_nat_gt (1/ε)
      have hrε : R n < ε := by
        dsimp [R]
        apply (div_lt_iff₀ (by positivity)).2
        have hh := (div_lt_iff₀ hε).1 hn
        nlinarith
      refine ⟨n, fun k => ?_⟩
      by_cases hd : D k ∈ Metric.ball (0 : Plane) (R n)
      · simp only [Test, if_pos hd, mem_setOf_eq]
        apply hball
        rw [Metric.mem_ball] at hd ⊢
        have de : dist (p x + D k) (p x) = dist (D k) 0 := by
          simp [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left]
        rw [de]
        exact hd.trans hrε
      · rw [show Test n k = univ from if_neg hd]
        exact mem_univ x
    · rintro ⟨n, h⟩
      apply mem_interior_iff_mem_nhds.mpr
      apply Metric.mem_nhds_iff.mpr
      refine ⟨R n, hR n, fun y hy => ?_⟩
      let W := convexHull ℝ (range (v x))
      let C := {a : Plane | p x+a ∈ W}
      have hc : IsClosed C := (finite_range (v x)).isClosed_convexHull.preimage
        (continuous_const.add continuous_id)
      let U := Metric.ball (0 : Plane) (R n)
      have hu : IsOpen U := Metric.isOpen_ball
      have hsub : U ∩ range D ⊆ C := by
        rintro a ⟨ha, ⟨k, rfl⟩⟩
        change p x + D k ∈ convexHull ℝ (range (v x))
        have hk := h k
        change D k ∈ Metric.ball (0 : Plane) (R n) at ha
        rwa [show Test n k = {x | p x + D k ∈ convexHull ℝ (range (v x))} from if_pos ha] at hk
      have hi : U ⊆ closure (U ∩ range D) := hD.open_subset_closure_inter hu
      have hZ : y-p x ∈ C := (closure_minimal hsub hc) (hi (by
        change dist (y-p x) 0 < R n
        change dist y (p x) < R n at hy
        simpa [Prod.dist_eq, Real.dist_eq] using hy))
      change p x+(y-p x) ∈ W at hZ
      simpa [add_comm (p x) (y-p x)] using hZ
  rw [hset]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun k => hTest n k

def anchoredVertices {m : ℕ} (A B : Plane) (x : Fin m → Plane) :
    (Fin 2 ⊕ Fin m) → Plane :=
  Sum.elim (fun i => if i = 0 then A else B) x

theorem anchoredVertices_range {m : ℕ} (A B : Plane) (x : Fin m → Plane) :
    range (anchoredVertices A B x) = {A, B} ∪ range x := by
  ext y
  constructor
  · rintro ⟨i|i,rfl⟩
    · by_cases hi : i=0 <;> simp [anchoredVertices,hi]
    · exact Or.inr ⟨i,rfl⟩
  · rintro (hy|⟨i,rfl⟩)
    · rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hy : y=A ∨ y=B) with rfl|rfl
      · exact ⟨Sum.inl 0,by simp [anchoredVertices]⟩
      · exact ⟨Sum.inl 1,by simp [anchoredVertices]⟩
    · exact ⟨Sum.inr i,rfl⟩

def success {m : ℕ} (A B : Plane) : Set (Fin m → Plane) :=
  {x | ∀ i, x i ∈ frontier (convexHull ℝ ({A,B} ∪ range x))}

theorem success_measurable {m : ℕ} (A B : Plane) : MeasurableSet (success (m:=m) A B) := by
  have e : success (m:=m) A B =
      ⋂ i : Fin m, {x | x i ∈ interior (convexHull ℝ (range (anchoredVertices A B x)))}ᶜ := by
    ext x
    simp only [success, mem_setOf_eq, mem_iInter, mem_compl_iff, anchoredVertices_range]
    constructor
    · intro h i hi
      exact (h i).2 hi
    · intro h i
      exact ⟨subset_closure (subset_convexHull ℝ _ (Or.inr ⟨i,rfl⟩)), h i⟩
  rw [e]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.compl
  apply movingInterior_measurable _ _ (continuous_apply i)
  rintro (j|j)
  · exact continuous_const
  · exact continuous_apply j
end SylvesterTriangle
