import HardyBallMain

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal
namespace HardyChaos

structure TimeBlock (Spatial : Type*) where
  start : ℝ
  stop : ℝ
  test : Spatial

def TimeBlock.timeSet {Spatial : Type*} (b : TimeBlock Spatial) : Set ℝ := Ioc b.start b.stop

structure WhiteTimeIncrements (Spatial Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) (var : TimeBlock Spatial→ℝ≥0) where
  draw : TimeBlock Spatial→Ω→ℝ
  drawMeasurable : ∀ b,Measurable (draw b)
  gaussian : ∀ b,μ.map (draw b)=gaussianReal 0 (var b)
  disjointIndependent : ∀ {n : ℕ} (b : Fin n→TimeBlock Spatial),
    Pairwise (fun i j => Disjoint (b i).timeSet (b j).timeSet) →
    iIndepFun (fun j => draw (b j)) μ

theorem centered_gaussian_draw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω→ℝ} {v : ℝ≥0}
    (hm : Measurable f) (hl : μ.map f=gaussianReal 0 v) :
    Integrable f μ ∧ (∫ x,f x ∂μ)=0 := by
  have hi : Integrable (fun y : ℝ => y) (μ.map f) := by
    rw [hl]
    exact memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 (by norm_num))
  refine ⟨hi.comp_aemeasurable hm.aemeasurable,?_⟩
  have he := integral_map (μ:=μ) (f:=fun x : ℝ => x) hm.aemeasurable aestronglyMeasurable_id
  rw [hl,integral_id_gaussianReal] at he
  exact he.symm

structure ChronologicalWord (Spatial : Type*) where
  degree : ℕ
  coefficient : ℝ
  block : Fin degree→TimeBlock Spatial
  ordered : ∀ i j, i<j → (block i).stop≤(block j).start

theorem ChronologicalWord.disjoint {Spatial : Type*} (w : ChronologicalWord Spatial) :
    Pairwise (fun i j => Disjoint (w.block i).timeSet (w.block j).timeSet) := by
  intro i j h
  rcases lt_or_gt_of_ne h with h | h
  · refine Set.disjoint_left.mpr (fun t ht₁ ht₂ => ?_)
    exact (not_lt_of_ge (ht₁.2.trans (w.ordered i j h))) ht₂.1
  · refine Set.disjoint_left.mpr (fun t ht₁ ht₂ => ?_)
    exact (not_lt_of_ge (ht₂.2.trans (w.ordered j i h))) ht₁.1

noncomputable def ChronologicalWord.instantiate {Spatial Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ : Measure Ω₁} {ν : Measure Ω₂}
    {v : TimeBlock Spatial→ℝ≥0}
    (w : ChronologicalWord Spatial) (X : WhiteTimeIncrements Spatial Ω₁ μ v)
    (Y : WhiteTimeIncrements Spatial Ω₂ ν v) : OrderedStepTerm μ ν where
  degree := w.degree
  coefficient := w.coefficient
  left i := X.draw (w.block i)
  right i := Y.draw (w.block i)
  rightIndependent := Y.disjointIndependent w.block w.disjoint
  rightMeasurable i := Y.drawMeasurable (w.block i)
  rightIntegrable i := (centered_gaussian_draw (Y.drawMeasurable _) (Y.gaussian _)).1
  rightCentered i := (centered_gaussian_draw (Y.drawMeasurable _) (Y.gaussian _)).2

theorem physical_ordered_time_block_projection {Spatial Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {v : TimeBlock Spatial→ℝ≥0}
    {n : ℕ} (w : Fin n→ChronologicalWord Spatial)
    (X : WhiteTimeIncrements Spatial Ω₁ μ v) (Y : WhiteTimeIncrements Spatial Ω₂ ν v)
    (γ : ℝ)
    (hI : ∀ i,Integrable (((w i).instantiate X Y).mixed γ (Real.sqrt (1-γ^2))) (μ.prod ν)) :
    (fun z : Ω₁×Ω₂ => OrderedStepTerm.sumProjected (fun i => (w i).instantiate X Y) γ z.1)
    =ᵐ[μ.prod ν] (μ.prod ν)[OrderedStepTerm.sumMixed (fun i => (w i).instantiate X Y)
        γ (Real.sqrt (1-γ^2))|firstNoise] :=
  ordered_sum_condExp _ _ _ hI (fun i j => X.drawMeasurable _)

end HardyChaos
