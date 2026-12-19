import LifshitzCountTransfer
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators
namespace LifshitzEnergy

variable {Ω : Type*} [MeasurableSpace Ω]

lemma finite_interval_tsum_measurable {κ : Type*} (Z : Ω→ℕ→ℝ)
    (hZ : ∀ i,Measurable (fun ω=>Z ω i))
    (hfin : ∀ ω y, {j | Z ω j≤y}.Finite)
    (J : Finset κ) (a b t : κ→ℝ) :
    Measurable (fun ω=>∑' j,intervalTest J a b t (Z ω j)) := by
  classical
  apply measurable_of_tendsto_metrizable
    (f:=fun n ω=>∑ i∈Finset.range n,intervalTest J a b t (Z ω i))
  · exact fun n=>Finset.measurable_sum _ fun i _=>(intervalTest_measurable J a b t).comp (hZ i)
  · apply tendsto_pi_nhds.mpr
    intro ω
    let y := 1+∑ j∈J,|b j|
    have hb (j : κ) (hj : j∈J) : b j≤y := by
      have hh := Finset.single_le_sum (f:=fun j=>|b j|) (fun _ _=>abs_nonneg _) hj
      dsimp [y]; linarith [le_abs_self (b j)]
    let T := (hfin ω y).toFinset
    have hz (i : ℕ) (hi : i∉T) : intervalTest J a b t (Z ω i)=0 := by
      have hp : y<Z ω i := lt_of_not_ge (fun hh=>hi ((hfin ω y).mem_toFinset.mpr hh))
      exact zero_interval_above_all _ _ _ _ (fun j hj=>(hb j hj).trans_lt hp)
    have hs : Summable (fun i=>intervalTest J a b t (Z ω i)) :=
      summable_of_ne_finset_zero (s:=T) hz
    exact hs.hasSum.tendsto_sum_nat

theorem full_energy_laplace_no_truncation {ι κ : Type*}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℕ→Finset ι) (m : ℕ→ι→Ω→ℝ)
    (shifted E : ℕ→Ω→ℕ→ℝ) (src : ℕ→Ω→ℕ→ι) (G : ℕ→Set Ω)
    (hG : ∀ n,MeasurableSet (G n))
    (hGprob : Tendsto (fun n=>μ.real (G n)ᶜ) atTop (𝓝 0))
    (F₁ F₂ η σ : ℕ→ℝ)
    (hGood : ∀ n,∀ ω∈G n, GoodOrderedSpectrum (B n) (fun p=>m n p ω)
      (shifted n ω) (E n ω) (F₁ n) (F₂ n) (η n) (σ n) (src n ω))
    (N : ℝ→ℝ) (V : ℕ→ℝ) (hN : Monotone N) (hV : ∀ n,0≤V n)
    (hC : Tendsto (fun n=>unfolded N (V n) (F₁ n)) atTop atTop)
    (hE : ∀ n j,Measurable (fun ω=>E n ω j))
    (hLocal : ∀ n ω y, {j | unfolded N (V n) (E n ω j)≤y}.Finite)
    (J : Finset κ) (a b t : κ→ℝ) (ht : ∀ j∈J,0≤t j) :
    Tendsto (fun n=> |(∫ ω,Real.exp (-(∑' j,intervalTest J a b t (unfolded N (V n) (E n ω j)))) ∂μ)-
      (∫ ω,Real.exp (-(∑ j∈Finset.range (B n).card,
      intervalTest J a b t (unfolded N (V n) (E n ω j)))) ∂μ)|) atTop (𝓝 0) := by
  classical
  let Y := fun n ω j=>unfolded N (V n) (E n ω j)
  let f := intervalTest J a b t
  let u := fun n ω=>Real.exp (-(∑' j,f (Y n ω j)))
  let v := fun n ω=>Real.exp (-(∑ j∈Finset.range (B n).card,f (Y n ω j)))
  have hUm (n j : ℕ) : Measurable (fun ω=>Y n ω j) :=
    (measurable_const.mul (hN.measurable.comp (hE n j)))
  have hu (n : ℕ) : Measurable (u n) :=
    Real.continuous_exp.measurable.comp (finite_interval_tsum_measurable (Y n) (hUm n) (hLocal n) J a b t).neg
  have hv (n : ℕ) : Measurable (v n) := Real.continuous_exp.measurable.comp
    (Finset.measurable_sum _ (fun j _=>(intervalTest_measurable J a b t).comp (hUm n j))).neg
  let c := 1+∑ j∈J,|b j|
  have hc (j : κ) (hj : j∈J) : b j≤c := by
    have hh := Finset.single_le_sum (f:=fun j=>|b j|) (fun _ _=>abs_nonneg _) hj
    dsimp [c]; linarith [le_abs_self (b j)]
  refine squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) ?_ hGprob
  filter_upwards [hC.eventually_gt_atTop c] with n hn
  apply bounded_expectation_agreement (μ:=μ) (hu n) (hv n)
  · exact fun ω=>⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (tsum_nonneg fun _=>intervalTest_nonnegative J a b t ht _))⟩
  · exact fun ω=>⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (Finset.sum_nonneg fun _ _=>intervalTest_nonnegative J a b t ht _))⟩
  · exact (hG n).compl
  · intro ω hω
    have hGω : ω∈G n := not_not.mp hω
    change Real.exp (-(∑' j,f (Y n ω j)))=Real.exp (-(∑ j∈Finset.range (B n).card,f (Y n ω j)))
    rw [tsum_eq_sum]
    intro j hj
    have hAbove : c<Y n ω j := by
      by_contra h
      exact hj (Finset.mem_range.mpr ((actual_low_points_finite_and_simple
        (hGood n ω hGω) hN (hV n) hn (le_of_not_gt h)).1))
    exact zero_interval_above_all _ _ _ _ (fun i hi=>(hc i hi).trans_lt hAbove)

theorem actual_simplicity_with_probability_tending_one {ι : Type*}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℕ→Finset ι) (m : ℕ→ι→Ω→ℝ)
    (shifted E : ℕ→Ω→ℕ→ℝ) (src : ℕ→Ω→ℕ→ι) (G : ℕ→Set Ω)
    (hGprob : Tendsto (fun n=>μ.real (G n)ᶜ) atTop (𝓝 0))
    (F₁ F₂ η σ : ℕ→ℝ)
    (hGood : ∀ n,∀ ω∈G n, GoodOrderedSpectrum (B n) (fun p=>m n p ω)
      (shifted n ω) (E n ω) (F₁ n) (F₂ n) (η n) (σ n) (src n ω))
    (N : ℝ→ℝ) (V : ℕ→ℝ) (hN : Monotone N) (hV : ∀ n,0≤V n)
    (hC : Tendsto (fun n=>unfolded N (V n) (F₁ n)) atTop atTop) (y : ℝ) :
    Tendsto (fun n=>μ.real {ω | ∃ j,unfolded N (V n) (E n ω j)≤y ∧
      ∃ i, i≠j ∧ E n ω i=E n ω j}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _=>measureReal_nonneg) ?_ hGprob
  filter_upwards [hC.eventually_gt_atTop y] with n hn
  apply measureReal_mono (h₂:=measure_ne_top μ _)
  intro ω hw hGω
  obtain ⟨j,hj,i,hi,he⟩ := hw
  exact hi ((actual_low_points_finite_and_simple (hGood n ω hGω) hN (hV n) hn hj).2 i he)

theorem no_true_unfolded_mass_lost_at_zero {ι : Type*}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℕ→Finset ι) (m : ℕ→ι→Ω→ℝ)
    (shifted E : ℕ→Ω→ℕ→ℝ) (src : ℕ→Ω→ℕ→ι) (G : ℕ→Set Ω)
    (hGprob : Tendsto (fun n=>μ.real (G n)ᶜ) atTop (𝓝 0))
    (F₁ F₂ η σ δ : ℕ→ℝ)
    (hGood : ∀ n,∀ ω∈G n, GoodOrderedSpectrum (B n) (fun p=>m n p ω)
      (shifted n ω) (E n ω) (F₁ n) (F₂ n) (η n) (σ n) (src n ω))
    (N : ℝ→ℝ) (V : ℕ→ℝ) (hN : Monotone N) (hV : ∀ n,0≤V n)
    (hC : Tendsto (fun n=>unfolded N (V n) (F₁ n)) atTop atTop)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hMod : ∀ n,∀ e≤F₁ n,V n*(N (e+2*σ n)-N (e-2*σ n))≤δ n)
    (hInt : ∀ x>0,Tendsto (fun n=>∑ p∈B n,blockUnfoldProb μ N (V n) x (m n p))
      atTop (𝓝 x)) :
    ∀ eps>0,∃ y>0,∀ᶠ n in atTop, μ.real {ω | ∃ j,unfolded N (V n) (E n ω j)≤y}<eps := by
  intro eps heps
  let y := eps/4
  have hy : 0<y := by dsimp [y]; positivity
  refine ⟨y,hy,?_⟩
  filter_upwards [hC.eventually_gt_atTop y,hδ.eventually (gt_mem_nhds hy),
    (hGprob.add (hInt (2*y) (by positivity))).eventually (gt_mem_nhds (by dsimp [y]; linarith : 0+2*y<eps))]
    with n hcut hd hb
  let low := ⋃ i∈B n,{ω | unfolded N (V n) (m n i ω)≤2*y}
  have hSub : {ω | ∃ j,unfolded N (V n) (E n ω j)≤y}⊆(G n)ᶜ ∪ low := by
    intro ω hω
    by_cases hg : ω∈G n
    · obtain ⟨j,hj⟩ := hω
      have hF : E n ω j≤F₁ n := by
        by_contra hn
        exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left (hN (le_of_not_ge hn)) (hV n)).trans hj)) hcut
      have hs := hGood n ω hg
      have hlow := (hs.lower j).trans hF
      have hError := abs_le.mp (ordered_true_unfolded_error hs hN (hV n) (hMod n) hlow)
      have hLabel := (actual_minmax_ordered_match hs hlow).1
      exact Or.inr (mem_iUnion.mpr ⟨src n ω j,mem_iUnion.mpr ⟨hLabel,by change unfolded N (V n) (m n (src n ω j) ω)≤2*y; linarith [hError.1]⟩⟩)
    · exact Or.inl hg
  exact ((measureReal_mono hSub).trans ((measureReal_union_le _ _).trans (add_le_add_left
    (measureReal_biUnion_finset_le (B n) _) _))).trans_lt hb

end LifshitzEnergy
