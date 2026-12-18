import WilsonLaw

noncomputable section
namespace WilsonUpper
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure BoundedMeasurable (f : X → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

theorem BoundedMeasurable.integrable {f : X → ℝ} (hf : BoundedMeasurable f)
    (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C,hC⟩ := hf.bounded
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

theorem BoundedMeasurable.memLp {f : X → ℝ} (hf : BoundedMeasurable f)
    (μ : Measure X) [IsFiniteMeasure μ] : MemLp f 2 μ := by
  obtain ⟨C,hC⟩ := hf.bounded
  exact MemLp.of_bound hf.measurable.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

theorem BoundedMeasurable.comp {f : X → ℝ} {g : Y → X} (hf : BoundedMeasurable f)
    (hg : Measurable g) : BoundedMeasurable (f ∘ g) :=
  ⟨hf.measurable.comp hg,hf.bounded.imp (fun _ h y => h (g y))⟩

theorem BoundedMeasurable.sub {f g : X → ℝ} (hf : BoundedMeasurable f)
    (hg : BoundedMeasurable g) : BoundedMeasurable (fun x => f x-g x) := by
  obtain ⟨C,hC⟩ := hf.bounded
  obtain ⟨D,hD⟩ := hg.bounded
  exact ⟨hf.measurable.sub hg.measurable,⟨C+D,fun x => (norm_sub_le _ _).trans (add_le_add (hC _) (hD _))⟩⟩

theorem BoundedMeasurable.mul {f g : X → ℝ} (hf : BoundedMeasurable f)
    (hg : BoundedMeasurable g) : BoundedMeasurable (fun x => f x*g x) := by
  obtain ⟨C,hC⟩ := hf.bounded
  obtain ⟨D,hD⟩ := hg.bounded
  refine ⟨hf.measurable.mul hg.measurable, ⟨|C| * |D|,fun x => ?_⟩⟩
  rw [norm_mul]
  exact mul_le_mul ((hC x).trans (le_abs_self _)) ((hD x).trans (le_abs_self _))
    (norm_nonneg _) (abs_nonneg _)

theorem BoundedMeasurable.sq {f : X → ℝ} (hf : BoundedMeasurable f) :
    BoundedMeasurable (fun x => f x^2) := by
  simpa only [pow_two] using hf.mul hf

theorem BoundedMeasurable.const (c : ℝ) : BoundedMeasurable (fun _ : X => c) :=
  ⟨measurable_const,⟨‖c‖,fun _ => le_rfl⟩⟩

theorem BoundedMeasurable.integralRight {f : X × Y → ℝ} (hf : BoundedMeasurable f)
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    BoundedMeasurable (fun x => ∫ y, f (x,y) ∂ν) := by
  refine ⟨(hf.measurable.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable,?_⟩
  obtain ⟨C,hC⟩ := hf.bounded
  refine ⟨|C|,fun x => ?_⟩
  simpa using (norm_integral_le_of_norm_le_const (μ := ν) (C := |C|) (Filter.Eventually.of_forall
    (fun y => (hC (x,y)).trans (le_abs_self _))))

theorem BoundedMeasurable.integralLeft {f : X × Y → ℝ} (hf : BoundedMeasurable f)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    BoundedMeasurable (fun y => ∫ x, f (x,y) ∂μ) :=
  (hf.comp measurable_swap).integralRight μ

theorem variance_bound_anchor (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : BoundedMeasurable f) (c : ℝ) :
    variance f μ ≤ ∫ x, (f x-c)^2 ∂μ := by
  have hm := (hf.sub (BoundedMeasurable.const c)).measurable.aestronglyMeasurable (μ := μ)
  have H := variance_le_expectation_sq hm
  rw [show variance (fun x => f x-c) μ = variance f μ from by
    simpa [sub_eq_add_neg] using variance_add_const (μ := μ) (X := f)
      hf.measurable.aestronglyMeasurable (-c)] at H
  exact H

theorem mean_sq_le (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ)
    (hf : BoundedMeasurable f) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, (f x)^2 ∂μ := by
  have H := variance_nonneg f μ
  rw [variance_eq_sub (hf.memLp μ)] at H
  exact sub_nonneg.mp H

end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open MeasureTheory ProbabilityTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem variance_prod_le (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X × Y → ℝ) (hf : BoundedMeasurable f) :
    variance f (μ.prod ν) ≤
      (∫ x, variance (fun y => f (x,y)) ν ∂μ) +
      (∫ y, variance (fun x => f (x,y)) μ ∂ν) := by
  let m := fun x => ∫ y, f (x,y) ∂ν
  let n := fun y => ∫ x, f (x,y) ∂μ
  let M := ∫ p, f p ∂μ.prod ν
  have hm := hf.integralRight ν
  have hn := hf.integralLeft μ
  have hMargR : M = ∫ x, m x ∂μ := integral_prod f (hf.integrable _)
  have hMargL : M = ∫ y, n y ∂ν := integral_prod_symm f (hf.integrable _)
  have hSliceR (x : X) : BoundedMeasurable (fun y => f (x,y)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hSliceL (y : Y) : BoundedMeasurable (fun x => f (x,y)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  have hVr : (fun x => variance (fun y => f (x,y)) ν) =
      fun x => (∫ y, (f (x,y))^2 ∂ν) - (m x)^2 := by
    funext x
    rw [variance_eq_sub ((hSliceR x).memLp ν)]
    rfl
  have hTot : variance f (μ.prod ν) =
      (∫ x, variance (fun y => f (x,y)) ν ∂μ) + variance m μ := by
    rw [variance_eq_sub (hf.memLp _),variance_eq_sub (hm.memLp μ),hVr,
      integral_sub ((hf.sq.integralRight ν).integrable μ) (hm.sq.integrable μ),
      ← integral_prod (fun p => (f p)^2) (hf.sq.integrable _),← hMargR]
    simp only [M,Pi.pow_apply]
    ring
  let G := fun p : X × Y => f p-n p.2
  have hG : BoundedMeasurable G :=
    hf.sub (hn.comp measurable_snd)
  have hC (x : X) : (m x-M)^2 ≤ ∫ y, (G (x,y))^2 ∂ν := by
    have hM : (∫ y, G (x,y) ∂ν) = m x-M := by
      unfold G m
      rw [integral_sub ((hSliceR x).integrable ν) (hn.integrable ν),hMargL]
    rw [← hM]
    exact mean_sq_le ν _ (hG.comp (measurable_const.prodMk measurable_id))
  have hInt := integral_mono ((hm.sub (BoundedMeasurable.const M)).sq.integrable μ)
    ((hG.sq.integralRight ν).integrable μ) hC
  have hVarMarg : variance m μ ≤ ∫ y, variance (fun x => f (x,y)) μ ∂ν := by
    rw [variance_eq_integral hm.measurable.aemeasurable,← hMargR]
    refine hInt.trans_eq ?_
    rw [← integral_prod (fun p => (G p)^2) (hG.sq.integrable _),
      integral_prod_symm (fun p => (G p)^2) (hG.sq.integrable _)]
    congr 1
    funext y
    rw [variance_eq_integral (hSliceL y).measurable.aemeasurable]
  rw [hTot]
  exact add_le_add_left hVarMarg _
#print axioms variance_prod_le
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem BoundedMeasurable.varianceRight {f : X × Y → ℝ} (hf : BoundedMeasurable f)
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    BoundedMeasurable (fun x => variance (fun y => f (x,y)) ν) := by
  have H (x : X) :
      variance (fun y => f (x,y)) ν = (∫ y, (f (x,y))^2 ∂ν) - (∫ y, f (x,y) ∂ν)^2 :=
    variance_eq_sub ((hf.comp (measurable_const.prodMk measurable_id)).memLp ν)
  simp_rw [H]
  exact (hf.sq.integralRight ν).sub (hf.integralRight ν).sq

theorem BoundedMeasurable.varianceLeft {f : X × Y → ℝ} (hf : BoundedMeasurable f)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    BoundedMeasurable (fun y => variance (fun x => f (x,y)) μ) :=
  (hf.comp measurable_swap).varianceRight μ

theorem BoundedMeasurable.add {f g : X → ℝ} (hf : BoundedMeasurable f)
    (hg : BoundedMeasurable g) : BoundedMeasurable (fun x => f x+g x) := by
  obtain ⟨C,hC⟩ := hf.bounded
  obtain ⟨D,hD⟩ := hg.bounded
  exact ⟨hf.measurable.add hg.measurable,⟨C+D,fun x => (norm_add_le _ _).trans (add_le_add (hC _) (hD _))⟩⟩

theorem BoundedMeasurable.finset_sum {ι : Type*} (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, BoundedMeasurable (f i)) :
    BoundedMeasurable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (BoundedMeasurable.const (X := X) 0)
  | insert i s hi IH =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (IH (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

def angleProduct {n : ℕ} (β : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i => angleLaw (β i))

instance angleProduct_isProbability {n : ℕ} (β : Fin n → ℝ) :
    IsProbabilityMeasure (angleProduct β) := by
  letI (i : Fin n) : IsProbabilityMeasure (angleLaw (β i)) := angleLaw_isProbability (β i)
  unfold angleProduct
  infer_instance

/-- Values of the actual derivatives of every coordinate section of f. -/
structure CoordinateTests {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (D : Fin n → (Fin n → ℝ) → ℝ) : Prop where
  bounded_f : BoundedMeasurable f
  bounded_D : ∀ i, BoundedMeasurable (D i)
  section_cont : ∀ i x, Continuous (fun t => D i (Function.update x i t))
  section_deriv : ∀ i x t, HasDerivAt (fun s => f (Function.update x i s))
    (D i (Function.update x i t)) t

theorem angleProduct_poincare {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (f : (Fin n → ℝ) → ℝ) (D : Fin n → (Fin n → ℝ) → ℝ) (h : CoordinateTests f D) :
    variance f (angleProduct β) ≤ (Real.pi^2/2) *
      ∫ x, (∑ i, (D i x)^2) ∂angleProduct β := by
  induction n with
  | zero =>
      have hF : f = fun _ => f (fun i => Fin.elim0 i) := by
        funext x
        congr
        exact Subsingleton.elim _ _
      rw [hF,variance_eq_integral measurable_const.aemeasurable]
      simp
  | succ n IH =>
      letI (i : Fin (n+1)) : IsProbabilityMeasure (angleLaw (β i)) := angleLaw_isProbability (β i)
      let ν := angleProduct (fun i : Fin n => β i.succ)
      let μ := angleLaw (β 0)
      let C : ℝ := Real.pi^2/2
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
      have he (p : ℝ × (Fin n → ℝ)) : e p = @Fin.cons n (fun _ => ℝ) p.1 p.2 := by
        change @Fin.insertNth n (fun _ => ℝ) 0 p.1 p.2 = _
        exact Fin.insertNth_zero _ _
      have hp : MeasurePreserving e (μ.prod ν) (angleProduct β) :=
        (measurePreserving_piFinSuccAbove (fun i => angleLaw (β i)) 0).symm
      let F := fun p : ℝ × (Fin n → ℝ) => f (e p)
      have hF : BoundedMeasurable F := h.bounded_f.comp e.measurable
      have hR (a : ℝ) : variance (fun x => F (a,x)) ν ≤ C *
          ∫ x, (∑ i : Fin n, (D i.succ (e (a,x)))^2) ∂ν := by
        apply IH (fun i => β i.succ) (fun i => hβ i.succ)
        constructor
        · exact hF.comp (measurable_const.prodMk measurable_id)
        · intro i
          exact (h.bounded_D i.succ).comp (e.measurable.comp (measurable_const.prodMk measurable_id))
        · intro i x
          have V := h.section_cont i.succ (e (a,x))
          simpa only [he,← Fin.cons_update] using V
        · intro i x t
          have V := h.section_deriv i.succ (e (a,x)) t
          simpa only [he,← Fin.cons_update,F] using V
      have hL (x : Fin n → ℝ) : variance (fun a => F (a,x)) μ ≤ C *
          ∫ a, (D 0 (e (a,x)))^2 ∂μ := by
        apply vonMises_poincare (β 0) (hβ 0)
        · simpa only [he,Fin.update_cons_zero] using h.section_cont 0 (e (0,x))
        · intro t
          simpa only [he,Fin.update_cons_zero,F] using h.section_deriv 0 (e (0,x)) t
      have hD (i : Fin (n+1)) : BoundedMeasurable (fun p : ℝ × (Fin n → ℝ) => (D i (e p))^2) :=
        ((h.bounded_D i).comp e.measurable).sq
      let G := fun p : ℝ × (Fin n → ℝ) => ∑ i : Fin n, (D i.succ (e p))^2
      have hG : BoundedMeasurable G :=
        BoundedMeasurable.finset_sum _ _ (fun i _ => hD i.succ)
      have hRR := integral_mono ((hF.varianceRight ν).integrable μ)
        (((BoundedMeasurable.const C).mul (hG.integralRight ν)).integrable μ) hR
      have hLL := integral_mono ((hF.varianceLeft μ).integrable ν)
        (((BoundedMeasurable.const C).mul ((hD 0).integralLeft μ)).integrable ν) hL
      rw [integral_const_mul,← integral_prod G (hG.integrable _)] at hRR
      rw [integral_const_mul,← integral_prod_symm (fun p => (D 0 (e p))^2) ((hD 0).integrable _)] at hLL
      rw [← hp.variance_fun_comp h.bounded_f.measurable.aemeasurable,
        ← hp.integral_comp e.measurableEmbedding]
      change variance F (μ.prod ν) ≤ C*_
      rw [show (fun p : ℝ × (Fin n → ℝ) => ∑ i, (D i (e p))^2) =
        fun p => (D 0 (e p))^2 + G p from funext fun p => Fin.sum_univ_succ _,
        integral_add ((hD 0).integrable _) (hG.integrable _)]
      have hV := variance_prod_le μ ν F hF
      linarith

#print axioms angleProduct_poincare
end WilsonUpper
end
