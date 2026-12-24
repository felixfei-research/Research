import LiebActualHarrimanOrbitalDerivativeContinuity

/-! Strong L² continuity of a genuine finite tensor product measured
on the original product configuration space. Exact norm factorization
by Fubini is used for each one-factor replacement, so no unbounded
pointwise product domination is assumed. -/
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_tensor_product_squared_integrable
    {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (f : ι→X→ℂ) (h : ∀ i,Integrable (fun x=>‖f i x‖^2) μ) :
    Integrable (fun x : ι→X=>‖∏ i,f i (x i)‖^2) (Measure.pi (fun _=>μ)) := by
  have h0 := Integrable.fintype_prod h
  simpa only [norm_prod,←Finset.prod_pow] using h0

theorem actual_tensor_product_squared_integral
    {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (f : ι→X→ℂ) :
    (∫ x : ι→X,‖∏ i,f i (x i)‖^2 ∂(Measure.pi (fun _=>μ)))=
      ∏ i,∫ x,‖f i x‖^2 ∂μ := by
  simp_rw [norm_prod,←Finset.prod_pow]
  exact integral_fintype_prod_eq_prod (fun i x=>‖f i x‖^2)

theorem actual_tensor_product_measurable
    {ι X : Type*} [Fintype ι] [MeasurableSpace X] (f : ι→X→ℂ) (h : ∀ i,Measurable (f i)) :
    Measurable (fun x : ι→X=>∏ i,f i (x i)) := by
  classical
  have hA (A : Finset ι) : Measurable (fun x : ι→X=>∏ i∈A,f i (x i)) := by
    induction A using Finset.induction_on with
    | empty => simpa using (measurable_const : Measurable (fun _ : ι→X=>(1:ℂ)))
    | @insert i A hi ih =>
      simpa only [Finset.prod_insert hi] using ((h i).comp (measurable_pi_apply i)).mul ih
  exact hA Finset.univ

theorem actual_complex_mass_toLp
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X→ℂ) (hf : MemLp f 2 μ) :
    (∫ x,‖f x‖^2 ∂μ)=‖hf.toLp f‖^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

theorem actual_complex_mass_continuity
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : ℕ→X→ℂ) (g : X→ℂ)
    (hf : ∀ n,MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n=>∫ x,‖f n x-g x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖f n x‖^2 ∂μ) atTop (𝓝 (∫ x,‖g x‖^2 ∂μ)) := by
  have hS := actual_toLp_strong_from_squared_integral μ f g hf hg h
  simp_rw [actual_complex_mass_toLp μ _ (hf _)]
  rw [actual_complex_mass_toLp μ g hg]
  exact hS.norm.pow 2

def tensorMixed {ι X : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι→X→ℂ) (A : Finset ι) (x : ι→X) : ℂ :=
  ∏ i, if i∈A then f i (x i) else g i (x i)

theorem actual_tensor_mixed_step {ι X : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι→X→ℂ) (A : Finset ι) (i : ι) (hi : i∉A) (x : ι→X) :
    tensorMixed f g (insert i A) x-tensorMixed f g A x =
      ∏ j,if j=i then f i (x i)-g i (x i) else if j∈A then f j (x j) else g j (x j) := by
  unfold tensorMixed
  rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i),
    Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i),
    Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i)]
  simp only [Finset.mem_insert_self,if_true,if_neg hi]
  have he : (∏ j∈(Finset.univ : Finset ι)\{i},if j∈insert i A then f j (x j) else g j (x j))=
      ∏ j∈(Finset.univ : Finset ι)\{i},if j∈A then f j (x j) else g j (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j≠i := by simpa using (Finset.mem_sdiff.mp hj).2
    simp [Finset.mem_insert,hji]
  have he' : (∏ j∈(Finset.univ : Finset ι)\{i},if j=i then f i (x i)-g i (x i)
      else if j∈A then f j (x j) else g j (x j))=
      ∏ j∈(Finset.univ : Finset ι)\{i},if j∈A then f j (x j) else g j (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j≠i := by simpa using (Finset.mem_sdiff.mp hj).2
    simp [hji]
  rw [he,he']
  ring

theorem actual_tensor_product_L2_strong
    {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (f : ℕ→ι→X→ℂ) (g : ι→X→ℂ)
    (hfM : ∀ n i,Measurable (f n i)) (hgM : ∀ i,Measurable (g i))
    (hfI : ∀ n i,Integrable (fun x=>‖f n i x‖^2) μ) (hgI : ∀ i,Integrable (fun x=>‖g i x‖^2) μ)
    (hS : ∀ i,Tendsto (fun n=>∫ x,‖f n i x-g i x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x : ι→X,‖(∏ i,f n i (x i))-(∏ i,g i (x i))‖^2
      ∂(Measure.pi (fun _=>μ))) atTop (𝓝 0) := by
  classical
  let ν : Measure (ι→X) := Measure.pi (fun _=>μ)
  let U (A : Finset ι) (n : ℕ) := tensorMixed (f n) g A
  let V (x : ι→X) := ∏ i,g i (x i)
  have hUM (A n) : AEStronglyMeasurable (U A n) ν := by
    let h (i : ι) : X→ℂ := if i∈A then f n i else g i
    have hM (i) : Measurable (h i) := by
      by_cases hi : i∈A
      · simpa [h,hi] using hfM n i
      · simpa [h,hi] using hgM i
    have hEq : U A n=(fun x=>∏ i,h i (x i)) := by
      funext x
      unfold U tensorMixed
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i∈A <;> simp [h,hi]
    rw [hEq]
    exact (actual_tensor_product_measurable h hM).aestronglyMeasurable
  have hUI (A n) : Integrable (fun x=>‖U A n x‖^2) ν := by
    let h (i : ι) : X→ℂ := if i∈A then f n i else g i
    have hI (i) : Integrable (fun x=>‖h i x‖^2) μ := by
      by_cases hi : i∈A
      · simpa [h,hi] using hfI n i
      · simpa [h,hi] using hgI i
    have hEq : U A n=(fun x=>∏ i,h i (x i)) := by
      funext x
      unfold U tensorMixed
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i∈A <;> simp [h,hi]
    rw [hEq]
    exact actual_tensor_product_squared_integrable μ h hI
  have hVM : AEStronglyMeasurable V ν := (actual_tensor_product_measurable g hgM).aestronglyMeasurable
  have hVI : Integrable (fun x=>‖V x‖^2) ν := actual_tensor_product_squared_integrable μ g hgI
  have hMass (i : ι) : Tendsto (fun n=>∫ x,‖f n i x‖^2 ∂μ) atTop (𝓝 (∫ x,‖g i x‖^2 ∂μ)) :=
    actual_complex_mass_continuity μ (fun n=>f n i) (g i)
      (fun n=>(memLp_two_iff_integrable_sq_norm (hfM n i).aestronglyMeasurable).mpr (hfI n i))
      ((memLp_two_iff_integrable_sq_norm (hgM i).aestronglyMeasurable).mpr (hgI i)) (hS i)
  have hStrong (A : Finset ι) :
      Tendsto (fun n=>∫ x,‖U A n x-V x‖^2 ∂ν) atTop (𝓝 0) := by
    induction A using Finset.induction_on with
    | empty =>
      have he (n x) : U ∅ n x=V x := by simp [U,tensorMixed,V]
      simp [he]
    | @insert i A hi ih =>
      let W (n : ℕ) (j : ι) (x : X) : ℂ := if j=i then f n i x-g i x else if j∈A then f n j x else g j x
      let M (j : ι) := if j=i then (0:ℝ) else ∫ x,‖g j x‖^2 ∂μ
      have hW (j : ι) : Tendsto (fun n=>∫ x,‖W n j x‖^2 ∂μ) atTop (𝓝 (M j)) := by
        by_cases hj : j=i
        · subst j
          simpa [W,M] using hS i
        · by_cases hA : j∈A
          · simpa [W,M,hj,hA] using hMass j
          · simpa [W,M,hj,hA] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>∫ x,‖g j x‖^2 ∂μ) atTop
              (𝓝 (∫ x,‖g j x‖^2 ∂μ)))
      have hWT := tendsto_finset_prod Finset.univ (fun j _=>hW j)
      have hM0 : (∏ j,M j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [M])
      rw [hM0] at hWT
      have hStepEq (n) : (∫ x,‖U (insert i A) n x-U A n x‖^2 ∂ν)=
          ∏ j,∫ x,‖W n j x‖^2 ∂μ := by
        have he (x) : U (insert i A) n x-U A n x=∏ j,W n j (x j) := by
          change _=∏ j,if j=i then f n i (x j)-g i (x j) else if j∈A then f n j (x j) else g j (x j)
          rw [show U (insert i A) n x= tensorMixed (f n) g (insert i A) x from rfl,
            show U A n x=tensorMixed (f n) g A x from rfl,actual_tensor_mixed_step _ _ A i hi x]
          apply Finset.prod_congr rfl
          intro j _
          by_cases hj : j=i
          · subst j; simp
          · simp [hj]
        simp_rw [he]
        exact actual_tensor_product_squared_integral μ (W n)
      have hStep : Tendsto (fun n=>∫ x,‖U (insert i A) n x-U A n x‖^2 ∂ν) atTop (𝓝 0) := by
        simp_rw [hStepEq]
        exact hWT
      have hAdd := actual_L2_addition_from_strong ν
        (fun n x=>U (insert i A) n x-U A n x) (fun n x=>U A n x-V x)
        (fun _=>0) (fun _=>0)
        (fun n=>(hUM (insert i A) n).sub (hUM A n)) (fun n=>(hUM A n).sub hVM)
        aestronglyMeasurable_const aestronglyMeasurable_const
        (fun n=>actual_L2_sq_sub_integrable ν (U (insert i A) n) (U A n) (hUM _ n) (hUM A n) (hUI _ n) (hUI A n))
        (fun n=>actual_L2_sq_sub_integrable ν (U A n) V (hUM A n) hVM (hUI A n) hVI)
        (by simp) (by simp) (by simpa only [sub_zero] using hStep) (by simpa only [sub_zero] using ih)
      have he (n x) : U (insert i A) n x-U A n x+(U A n x-V x)-(0+0)=U (insert i A) n x-V x := by abel
      simpa only [he] using hAdd
  simpa only [U,tensorMixed,Finset.mem_univ,if_true,V] using hStrong Finset.univ

#print axioms actual_tensor_product_squared_integrable
#print axioms actual_tensor_product_squared_integral
#print axioms actual_tensor_product_measurable
#print axioms actual_complex_mass_toLp
#print axioms actual_complex_mass_continuity
#print axioms actual_tensor_mixed_step
#print axioms actual_tensor_product_L2_strong
end
end LiebFiniteSpinSewing
