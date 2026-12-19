import LifshitzExactCountMatch
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators
namespace LifshitzEnergy

variable {Ω : Type*} [MeasurableSpace Ω]

def boundaryStripEvent {ι κ : Type*} (B : Finset ι) (X : ι→Ω→ℝ)
    (J : Finset κ) (a b : κ→ℝ) (eps : ℝ) : Set Ω :=
  ⋃ j∈J, (⋃ p∈B, X p ⁻¹' Ioc (a j-eps) (a j+eps)) ∪
          (⋃ p∈B, X p ⁻¹' Ioc (b j-eps) (b j+eps))

lemma boundary_strip_measurable {ι κ : Type*} (B : Finset ι) {X : ι→Ω→ℝ}
    (hX : ∀ i,Measurable (X i)) (J : Finset κ) (a b : κ→ℝ) (eps : ℝ) :
    MeasurableSet (boundaryStripEvent B X J a b eps) := by
  apply MeasurableSet.biUnion J.finite_toSet.countable
  intro j _
  apply MeasurableSet.union <;> exact MeasurableSet.biUnion B.finite_toSet.countable
    (fun i _=>measurableSet_Ioc.preimage (hX i))

omit [MeasurableSpace Ω] in
lemma no_boundary_strip {ι κ : Type*} {B : Finset ι} {X : ι→Ω→ℝ}
    {J : Finset κ} {a b : κ→ℝ} {eps : ℝ} {ω : Ω}
    (hω : ω∉boundaryStripEvent B X J a b eps) {p : ι} (hp : p∈B) {j : κ} (hj : j∈J) :
    avoidsBoundary eps (a j) (X p ω) ∧ avoidsBoundary eps (b j) (X p ω) := by
  simp only [boundaryStripEvent,mem_iUnion,mem_union,mem_preimage,not_exists,not_or] at hω
  exact ⟨hω j hj |>.1 p hp,hω j hj |>.2 p hp⟩

lemma boundary_strip_prob_le {ι κ : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Finset ι) (X : ι→Ω→ℝ) (J : Finset κ) (a b : κ→ℝ) (eps : ℝ) :
    μ.real (boundaryStripEvent B X J a b eps)≤
      ∑ j∈J,((∑ p∈B,intervalMass μ (X p) (a j-eps) (a j+eps))+
        (∑ p∈B,intervalMass μ (X p) (b j-eps) (b j+eps))) := by
  refine (measureReal_biUnion_finset_le J _).trans (Finset.sum_le_sum fun j _=>?_ )
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · exact measureReal_biUnion_finset_le B _
  · exact measureReal_biUnion_finset_le B _

lemma bounded_expectation_agreement {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u v : Ω→ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu₀ : ∀ ω,u ω∈Icc (0:ℝ) 1) (hv₀ : ∀ ω,v ω∈Icc (0:ℝ) 1)
    {bad : Set Ω} (hbad : MeasurableSet bad) (hag : ∀ ω∉bad,u ω=v ω) :
    |(∫ ω,u ω ∂μ)-(∫ ω,v ω ∂μ)|≤μ.real bad := by
  have hI {f : Ω→ℝ} (hm : Measurable f) (hf : ∀ ω,f ω∈Icc (0:ℝ) 1) :
      Integrable f μ := Integrable.of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall (fun ω=>by simpa [Real.norm_eq_abs,abs_of_nonneg (hf ω).1] using (hf ω).2))
  rw [←integral_sub (hI hu hu₀) (hI hv hv₀),←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mono ((hI hu hu₀).sub (hI hv hv₀)).norm
    ((integrable_const (1:ℝ)).indicator hbad) (fun ω=>?_ )
  · rw [integral_indicator_const _ hbad,smul_eq_mul,mul_one] at h
    exact h
  · by_cases hω : ω∈bad
    · rw [indicator_of_mem hω,Pi.sub_apply,Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(hu₀ ω).1,(hv₀ ω).2], by linarith [(hu₀ ω).2,(hv₀ ω).1]⟩
    · rw [indicator_of_notMem hω,Pi.sub_apply,hag ω hω,sub_self,norm_zero]

/-- Transfer of the simultaneous interval counts from the independent
block minima to the full, ordered physical spectrum. A finite sum over
the first number-of-blocks indices includes every eligible true point
on the good event; this containment is a theorem, not a model input. -/
theorem actual_energy_laplace_transfer {ι κ : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ→Finset ι) (m : ℕ→ι→Ω→ℝ) (shifted E : ℕ→Ω→ℕ→ℝ)
    (src : ℕ→Ω→ℕ→ι) (G : ℕ→Set Ω)
    (hG : ∀ n,MeasurableSet (G n))
    (hGprob : Tendsto (fun n=>μ.real (G n)ᶜ) atTop (𝓝 0))
    (F₁ F₂ η σ δ : ℕ→ℝ)
    (hGood : ∀ n,∀ ω∈G n, GoodOrderedSpectrum (B n) (fun p=>m n p ω)
      (shifted n ω) (E n ω) (F₁ n) (F₂ n) (η n) (σ n) (src n ω))
    (N : ℝ→ℝ) (V : ℕ→ℝ) (hN : Monotone N) (hV : ∀ n,0≤V n)
    (hC : Tendsto (fun n=>unfolded N (V n) (F₁ n)) atTop atTop)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hMod : ∀ n,∀ e≤F₁ n,V n*(N (e+2*σ n)-N (e-2*σ n))≤δ n)
    (hm : ∀ n p,Measurable (m n p)) (hE : ∀ n j,Measurable (fun ω=>E n ω j))
    (hInt : ∀ x>0,Tendsto (fun n=>∑ p∈B n,blockUnfoldProb μ N (V n) x (m n p))
      atTop (𝓝 x))
    (J : Finset κ) (a b t : κ→ℝ)
    (ha : ∀ j∈J,0<a j) (hab : ∀ j∈J,a j≤b j) (ht : ∀ j∈J,0≤t j) :
    Tendsto (fun n=> |(∫ ω,Real.exp (-(∑ j∈Finset.range (B n).card,
      intervalTest J a b t (unfolded N (V n) (E n ω j)))) ∂μ)-
      (∫ ω,Real.exp (-(∑ p∈B n,intervalTest J a b t (unfolded N (V n) (m n p ω)))) ∂μ)|)
      atTop (𝓝 0) := by
  classical
  let X := fun n p ω=>unfolded N (V n) (m n p ω)
  let Y := fun n j ω=>unfolded N (V n) (E n ω j)
  let f := intervalTest J a b t
  have hU (n : ℕ) : Measurable (unfolded N (V n)) := measurable_const.mul hN.measurable
  have hXm (n : ℕ) (i : ι) : Measurable (X n i) := (hU n).comp (hm n i)
  have hYm (n j : ℕ) : Measurable (Y n j) := (hU n).comp (hE n j)
  let u := fun n ω=>Real.exp (-(∑ j∈Finset.range (B n).card,f (Y n j ω)))
  let v := fun n ω=>Real.exp (-(∑ i∈B n,f (X n i ω)))
  have hum n : Measurable (u n) := Real.continuous_exp.measurable.comp
    (Finset.measurable_sum _ (fun j _=>(intervalTest_measurable J a b t).comp (hYm n j))).neg
  have hvm n : Measurable (v n) := Real.continuous_exp.measurable.comp
    (Finset.measurable_sum _ (fun i _=>(intervalTest_measurable J a b t).comp (hXm n i))).neg
  have hue n ω : u n ω∈Icc (0:ℝ) 1 := ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Finset.sum_nonneg (fun _ _=>intervalTest_nonnegative J a b t ht _)))⟩
  have hve n ω : v n ω∈Icc (0:ℝ) 1 := ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Finset.sum_nonneg (fun _ _=>intervalTest_nonnegative J a b t ht _)))⟩
  let U := fun n=> |(∫ ω,u n ω ∂μ)-(∫ ω,v n ω ∂μ)|
  change Tendsto U atTop (𝓝 0)
  refine Metric.tendsto_nhds.mpr (fun e he=>?_ )
  let M := 1+∑ j∈J,|b j|
  have hM (j : κ) (hj : j∈J) : b j≤M := by
    have hh := Finset.single_le_sum (f:=fun j=>|b j|) (fun _ _=>abs_nonneg _) hj
    dsimp [M]; linarith [le_abs_self (b j)]
  have hmin (J : Finset κ) : (∀ j∈J,0<a j) → ∃ c>0, ∀ j∈J,c≤a j := by
    induction J using Finset.induction_on with
    | empty => intro _; exact ⟨1,by norm_num,by simp⟩
    | insert i J hi ih =>
      intro hp
      obtain ⟨c,hc,hj⟩ := ih (fun j hj=>hp j (Finset.mem_insert_of_mem hj))
      refine ⟨min c (a i),lt_min hc (hp i (Finset.mem_insert_self _ _)),?_⟩
      intro j hj'
      rcases Finset.mem_insert.mp hj' with rfl|hj'
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hj j hj')
  obtain ⟨c,hc,hcj⟩ := hmin J ha
  let eps := min (c/2) (e/(16*((J.card:ℝ)+1)))
  have heps : 0<eps := lt_min (by positivity) (by positivity)
  have hsmall : 4*eps*(J.card:ℝ)<e/2 := by
    have hh := (le_div_iff₀ (show 0<16*((J.card:ℝ)+1) by positivity)).mp
      (min_le_right (c/2) (e/(16*((J.card:ℝ)+1))))
    nlinarith only [hh,heps]
  have hcut (j : κ) (hj : j∈J) : 0<a j-eps := by
    have hh : eps≤c/2 := min_le_left _ _
    linarith [hcj j hj]
  have hI (x : ℝ) (hx : eps<x) :
      Tendsto (fun n=>∑ i∈B n,intervalMass μ (X n i) (x-eps) (x+eps)) atTop (𝓝 (2*eps)) := by
    have ha := hInt (x-eps) (by linarith)
    have hb := hInt (x+eps) (by linarith)
    have h := hb.sub ha
    rw [show x+eps-(x-eps)=2*eps by ring] at h
    apply h.congr'
    refine Eventually.of_forall fun n=>?_ 
    dsimp only
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _=>(intervalMass_difference μ (hXm n i) (by linarith)).symm
  let W := fun n=>∑ j∈J,((∑ p∈B n,intervalMass μ (X n p) (a j-eps) (a j+eps))+
        (∑ p∈B n,intervalMass μ (X n p) (b j-eps) (b j+eps)))
  have hW : Tendsto W atTop (𝓝 (4*eps*(J.card:ℝ))) := by
    have h := tendsto_finset_sum J (fun j hj=>(hI (a j) (by linarith [hcut j hj])).add
      (hI (b j) (by linarith [hcut j hj,hab j hj])))
    simpa only [Finset.sum_const,Finset.card, nsmul_eq_mul,mul_comm,←two_mul,show 2*(2*eps)=4*eps by ring] using h
  filter_upwards [(hGprob.add hW).eventually (gt_mem_nhds (by linarith : 0+4*eps*(J.card:ℝ)<e)),
    hC.eventually_gt_atTop M,hδ.eventually (gt_mem_nhds heps)] with n hn hcn hδn
  let bad := (G n)ᶜ ∪ boundaryStripEvent (B n) (X n) J a b eps
  have hbad : MeasurableSet bad := (hG n).compl.union (boundary_strip_measurable _ (hXm n) _ _ _ _)
  have hag (ω : Ω) (hω : ω∉bad) : u n ω=v n ω := by
    have hGoodω : ω∈G n := by
      by_contra h; exact hω (Or.inl h)
    have hstrip : ω∉boundaryStripEvent (B n) (X n) J a b eps := fun h=>hω (Or.inr h)
    have heq := actual_ordered_window_tests (hGood n ω hGoodω) hN (hV n) hδn
      (hMod n) J a b t (fun j hj=>(hM j hj).trans_lt hcn)
      (fun p hp j hj=>no_boundary_strip hstrip hp hj)
    have hh : -(∑ j∈Finset.range (B n).card,f (Y n j ω))=-(∑ i∈B n,f (X n i ω)) :=
      congrArg Neg.neg heq
    exact congrArg Real.exp hh
  have hdiff := bounded_expectation_agreement (μ:=μ) (hum n) (hvm n) (hue n) (hve n) hbad hag
  have hb := (measureReal_union_le (μ:=μ) (G n)ᶜ (boundaryStripEvent (B n) (X n) J a b eps)).trans
    (add_le_add_left (boundary_strip_prob_le μ (B n) (X n) J a b eps) _)
  rw [Real.dist_eq,sub_zero,abs_abs]
  exact (hdiff.trans hb).trans_lt hn

end LifshitzEnergy
