import LifshitzLaplaceProduct
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators
namespace LifshitzEnergy

noncomputable def intervalTest {κ : Type*} (J : Finset κ) (a b t : κ→ℝ) (x : ℝ) :=
  ∑ j∈J,(Ioc (a j) (b j)).indicator (fun _=>t j) x

lemma intervalTest_measurable {κ : Type*} (J : Finset κ) (a b t : κ→ℝ) :
    Measurable (intervalTest J a b t) :=
  Finset.measurable_sum _ fun _ _=>measurable_const.indicator measurableSet_Ioc

lemma intervalTest_nonnegative {κ : Type*} (J : Finset κ) (a b t : κ→ℝ)
    (ht : ∀ j∈J,0≤t j) (x : ℝ) : 0≤ intervalTest J a b t x := by
  unfold intervalTest
  apply Finset.sum_nonneg
  intro j hj
  by_cases h : x∈Ioc (a j) (b j)
  · rw [indicator_of_mem h]; exact ht j hj
  · rw [indicator_of_notMem h]

lemma intervalTest_rare_identity {κ : Type*} (J : Finset κ) (a b t : κ→ℝ)
    (hd : J.toSet.PairwiseDisjoint (fun j=>Ioc (a j) (b j))) (x : ℝ) :
    1-Real.exp (-intervalTest J a b t x)=intervalTest J a b (fun j=>1-Real.exp (-t j)) x := by
  classical
  by_cases h : ∃ j∈J,x∈Ioc (a j) (b j)
  · obtain ⟨j,hj,hx⟩ := h
    have hpoint (c : κ→ℝ) : intervalTest J a b c x=c j := by
      unfold intervalTest
      rw [Finset.sum_eq_single j]
      · exact indicator_of_mem hx _
      · intro i hi hij
        exact indicator_of_notMem (fun hiX=>Set.disjoint_left.mp (hd hi hj hij) hiX hx) _
      · exact fun h=>False.elim (h hj)
    rw [hpoint,hpoint]
  · have hpoint (c : κ→ℝ) : intervalTest J a b c x=0 :=
      Finset.sum_eq_zero fun i hi=>indicator_of_notMem (fun hx=>h ⟨i,hi,hx⟩) _
    rw [hpoint,hpoint]; simp

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def intervalMass (μ : Measure Ω) (X : Ω→ℝ) (a b : ℝ) :=
  μ.real (X ⁻¹' Ioc a b)

lemma intervalMass_difference (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω→ℝ} (hX : Measurable X) {a b : ℝ} (hab : a≤b) :
    intervalMass μ X a b=μ.real {w | X w≤b}-μ.real {w | X w≤a} := by
  have he : X ⁻¹' Ioc a b = {w | X w≤b} \ {w | X w≤a} := by ext w; simp [and_comm]
  unfold intervalMass
  rw [he]
  exact measureReal_diff (μ:=μ) (s₂:={w | X w≤a}) (s₁:={w | X w≤b})
    (fun w hw=>le_trans hw hab) (measurableSet_le hX measurable_const)

lemma intervalTest_expectation {κ : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Finset κ) (a b t : κ→ℝ) (hd : J.toSet.PairwiseDisjoint (fun j=>Ioc (a j) (b j)))
    {X : Ω→ℝ} (hX : Measurable X) :
    (∫ ω,1-Real.exp (-intervalTest J a b t (X ω)) ∂μ)=
      ∑ j∈J,(1-Real.exp (-t j))*intervalMass μ X (a j) (b j) := by
  simp_rw [intervalTest_rare_identity J a b t hd,intervalTest,←indicator_comp_right]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl (fun i _=>?_ )
    change (∫ ω,(X ⁻¹' Ioc (a i) (b i)).indicator (fun _=>1-Real.exp (-t i)) ω ∂μ)=_
    rw [integral_indicator_const _ (measurableSet_Ioc.preimage hX),smul_eq_mul,mul_comm]
    rfl
  · intro i _
    exact (integrable_const _).indicator (measurableSet_Ioc.preimage hX)

theorem physical_block_interval_laplace {ι κ : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ→Finset ι) (m : ℕ→ι→Ω→ℝ) (hm : ∀ n i,Measurable (m n i))
    (hIndep : ∀ n,iIndepFun (m n) μ)
    (N : ℝ→ℝ) (hN : Monotone N) (V : ℕ→ℝ) (hV : ∀ n,0≤V n)
    (hQ : ∀ y>0,Tendsto (fun n=>unfolded N (V n) (physicalQuantile N (V n) y)) atTop (𝓝 y))
    (hB : ∀ y>0,Tendsto (fun n=>∑ i∈B n,blockCutProb μ (m n i) (physicalQuantile N (V n) y))
      atTop (𝓝 y))
    (hMax : ∀ y>0, ∃ η : ℕ→ℝ,Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,0≤η n ∧ ∀ i∈B n,blockCutProb μ (m n i) (physicalQuantile N (V n) y)≤η n)
    (J : Finset κ) (a b t : κ→ℝ) (ha : ∀ j∈J,0<a j) (hab : ∀ j∈J,a j≤b j)
    (ht : ∀ j∈J,0≤t j) (hd : J.toSet.PairwiseDisjoint (fun j=>Ioc (a j) (b j))) :
    Tendsto (fun n=>∫ ω,Real.exp (-(∑ i∈B n,intervalTest J a b t (unfolded N (V n) (m n i ω)))) ∂μ)
      atTop (𝓝 (Real.exp (-(∑ j∈J,(1-Real.exp (-t j))*(b j-a j))))) := by
  classical
  let X := fun n i ω=>unfolded N (V n) (m n i ω)
  let f := intervalTest J a b t
  have hXu (n : ℕ) : Measurable (unfolded N (V n)) := measurable_const.mul hN.measurable
  have hXm (n : ℕ) (i : ι) : Measurable (X n i) := (hXu n).comp (hm n i)
  have hXi n : iIndepFun (X n) μ := (hIndep n).comp _ (fun _=>hXu n)
  let P := fun n i=>∫ ω,1-Real.exp (-f (X n i ω)) ∂μ
  let Y := 1+∑ j∈J,|b j|
  have hY : 0<Y := by dsimp [Y]; positivity
  have hCY (j : κ) (hj : j∈J) : b j≤Y := by
    have hh := Finset.single_le_sum (f:=fun j=>|b j|) (fun _ _=>abs_nonneg _) hj
    dsimp [Y]; linarith [le_abs_self (b j)]
  obtain ⟨η,hη,hMax⟩ := hMax (Y+1) (by positivity)
  have hsm : ∀ᶠ n in atTop,0≤η n ∧ ∀ i∈B n,0≤P n i ∧ P n i≤η n := by
    filter_upwards [hMax,(hQ (Y+1) (by positivity)).eventually (lt_mem_nhds (by linarith : Y<Y+1))]
      with n hn hq
    refine ⟨hn.1,fun i hi=>⟨integral_nonneg (fun ω=>sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (intervalTest_nonnegative J a b t ht _)))),?_⟩⟩
    let C := {ω : Ω | X n i ω≤Y}
    have hC : MeasurableSet C := measurableSet_le (hXm n i) measurable_const
    have hI : Integrable (fun ω=>1-Real.exp (-f (X n i ω))) μ :=
      Integrable.of_bound (measurable_const.sub
        (Real.continuous_exp.measurable.comp ((intervalTest_measurable J a b t).comp (hXm n i)).neg)).aestronglyMeasurable 1 (Eventually.of_forall fun ω=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (intervalTest_nonnegative J a b t ht _))))]
        linarith [Real.exp_pos (-(f (X n i ω)))])
    have hpt (ω : Ω) : 1-Real.exp (-f (X n i ω))≤C.indicator (fun _=>(1:ℝ)) ω := by
      by_cases hh : ω∈C
      · rw [indicator_of_mem hh]; linarith [Real.exp_pos (-(f (X n i ω)))]
      · rw [indicator_of_notMem hh]
        have hz : f (X n i ω)=0 := Finset.sum_eq_zero fun j hj=>
          indicator_of_notMem (fun he=>hh (he.2.trans (hCY j hj))) _
        rw [hz]; simp
    have hCmp := integral_mono hI ((integrable_const _).indicator hC) hpt
    rw [integral_indicator_const _ hC,smul_eq_mul,mul_one] at hCmp
    refine hCmp.trans ?_
    exact (measureReal_mono (s₁:=C)
      (s₂:={ω | m n i ω≤physicalQuantile N (V n) (Y+1)})
      (fun ω hω=>(unfolded_bracket hN (hV n) (lo:=m n i ω) (y:=Y) hω hq).2 hω)).trans (hn.2 i hi)
  have hSi (j : κ) (hj : j∈J) :
      Tendsto (fun n=>∑ i∈B n,intervalMass μ (X n i) (a j) (b j)) atTop (𝓝 (b j-a j)) := by
    have hQ' y hy := physical_block_intensity μ B m N hN V hV 1 zero_le_one hQ (fun _ hy=>by simpa using hB _ hy) (y:=y) hy
    have h := (hQ' _ ((ha j hj).trans_le (hab j hj))).sub (hQ' _ (ha j hj))
    simp only [mul_one] at h
    refine h.congr' (Eventually.of_forall fun n=>?_ )
    rw [←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _=>?_ )
    exact (intervalMass_difference μ (hXm n i) (hab j hj)).symm
  have hS' := tendsto_finset_sum J (fun j hj=>(hSi j hj).const_mul (1-Real.exp (-t j)))
  have hS : Tendsto (fun n=>∑ i∈B n,P n i) atTop (𝓝 (∑ j∈J,(1-Real.exp (-t j))*(b j-a j))) := by
    refine hS'.congr' (Eventually.of_forall fun n=>?_ )
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _=>(intervalTest_expectation μ J a b t hd (hXm n i)).symm)
  apply (rare_factors_poisson B P η hη hsm hS).congr'
  exact Eventually.of_forall fun n=>(finite_block_laplace_product (B n) (X n) (hXm n) (hXi n) f
    (intervalTest_measurable J a b t) (intervalTest_nonnegative J a b t ht)).symm

end LifshitzEnergy
