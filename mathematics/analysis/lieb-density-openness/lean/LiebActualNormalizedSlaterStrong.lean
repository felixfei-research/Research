import LiebActualDeterminantStrong

/-! Literal normalization and differentiated-column continuity of the
Harriman determinant, including variable mass at positive mass without
any uniform-bound assumption on the normalization sequence. -/
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_column_slater_measurable
    {X : Type*} [MeasurableSpace X] {N : ℕ} (u : Fin N→Fin N→X→ℂ)
    (h : ∀ j k,Measurable (u j k)) : Measurable (columnSlater u) := by
  classical
  let F (σ : Equiv.Perm (Fin N)) (x : Fin N→X) :=
    permSignC σ*(∏ j,u j (σ j) (x j))
  have hM (A : Finset (Equiv.Perm (Fin N))) : Measurable (fun x=>∑ σ∈A,F σ x) := by
    induction A using Finset.induction_on with
    | empty => simpa using (measurable_const : Measurable (fun _ : Fin N→X=>(0:ℂ)))
    | @insert σ A hσ hA =>
      have hm : Measurable (F σ) := measurable_const.mul
        (actual_tensor_product_measurable (fun j=>u j (σ j)) (fun j=>h j (σ j)))
      simpa only [Finset.sum_insert hσ] using hm.add hA
  have he : columnSlater u=(fun x=>∑ σ,F σ x) := by
    funext x
    unfold columnSlater
    rw [Matrix.det_apply']
    simp [F,permSignC]
  rw [he]
  exact hM Finset.univ

theorem actual_column_slater_integrable
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] {N : ℕ}
    (u : Fin N→Fin N→X→ℂ) (hM : ∀ j k,Measurable (u j k))
    (hI : ∀ j k,Integrable (fun x=>‖u j k x‖^2) μ) :
    Integrable (fun x : Fin N→X=>‖columnSlater u x‖^2) (Measure.pi (fun _=>μ)) := by
  classical
  let ν : Measure (Fin N→X) := Measure.pi (fun _=>μ)
  let F (σ : Equiv.Perm (Fin N)) (x : Fin N→X) :=
    permSignC σ*(∏ j,u j (σ j) (x j))
  have hFM (σ) : AEStronglyMeasurable (F σ) ν := (measurable_const.mul
    (actual_tensor_product_measurable (fun j=>u j (σ j)) (fun j=>hM j (σ j)))).aestronglyMeasurable
  have hFI (σ) : Integrable (fun x=>‖F σ x‖^2) ν := by
    have hSign : ‖permSignC σ‖=1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [permSignC,h]
    simp only [F,norm_mul,hSign,one_mul]
    exact actual_tensor_product_squared_integrable μ (fun j=>u j (σ j)) (fun j=>hI j (σ j))
  have hSum (A : Finset (Equiv.Perm (Fin N))) :
      AEStronglyMeasurable (fun x=>∑ σ∈A,F σ x) ν ∧
      Integrable (fun x=>‖∑ σ∈A,F σ x‖^2) ν := by
    induction A using Finset.induction_on with
    | empty => simp [aestronglyMeasurable_const]
    | @insert σ A hσ hA =>
      refine ⟨by simpa only [Finset.sum_insert hσ] using (hFM σ).add hA.1,?_⟩
      have hNeg : Integrable (fun x=>‖-(∑ τ∈A,F τ x)‖^2) ν := by simpa only [norm_neg] using hA.2
      simpa only [Finset.sum_insert hσ,sub_neg_eq_add] using actual_L2_sq_sub_integrable ν (F σ)
        (fun x=>-(∑ τ∈A,F τ x)) (hFM σ) hA.1.neg (hFI σ) hNeg
  have he : columnSlater u=(fun x=>∑ σ,F σ x) := by
    funext x
    unfold columnSlater
    rw [Matrix.det_apply']
    simp [F,permSignC]
  rw [he]
  exact (hSum Finset.univ).2

theorem actual_scalar_times_strong_L2
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (c : ℕ→ℂ) (c0 : ℂ) (f : ℕ→X→ℂ) (f0 : X→ℂ)
    (hC : Tendsto c atTop (𝓝 c0))
    (hfM : ∀ n,AEStronglyMeasurable (f n) μ) (hf0M : AEStronglyMeasurable f0 μ)
    (hfI : ∀ n,Integrable (fun x=>‖f n x‖^2) μ) (hf0I : Integrable (fun x=>‖f0 x‖^2) μ)
    (hf : Tendsto (fun n=>∫ x,‖f n x-f0 x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖c n*f n x-c0*f0 x‖^2 ∂μ) atTop (𝓝 0) := by
  let P (n : ℕ) (x : X) := c n*(f n x-f0 x)
  let Q (n : ℕ) (x : X) := (c n-c0)*f0 x
  have hDI (n) := actual_L2_sq_sub_integrable μ (f n) f0 (hfM n) hf0M (hfI n) hf0I
  have hPM (n) : AEStronglyMeasurable (P n) μ := aestronglyMeasurable_const.mul ((hfM n).sub hf0M)
  have hQM (n) : AEStronglyMeasurable (Q n) μ := aestronglyMeasurable_const.mul hf0M
  have hPI (n) : Integrable (fun x=>‖P n x‖^2) μ := by
    simp only [P,norm_mul,mul_pow]
    exact (hDI n).const_mul _
  have hQI (n) : Integrable (fun x=>‖Q n x‖^2) μ := by
    simp only [Q,norm_mul,mul_pow]
    exact hf0I.const_mul _
  have hPT : Tendsto (fun n=>∫ x,‖P n x‖^2 ∂μ) atTop (𝓝 0) := by
    simp only [P,norm_mul,mul_pow,integral_const_mul]
    simpa only [mul_zero] using (hC.norm.pow 2).mul hf
  have hQT : Tendsto (fun n=>∫ x,‖Q n x‖^2 ∂μ) atTop (𝓝 0) := by
    simp only [Q,norm_mul,mul_pow,integral_const_mul]
    simpa only [sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul] using
      (((hC.sub (tendsto_const_nhds (x:=c0))).norm.pow 2).mul
        (tendsto_const_nhds (x:=∫ x,‖f0 x‖^2 ∂μ)))
  have h := actual_L2_addition_from_strong μ P Q (fun _=>0) (fun _=>0) hPM hQM
    aestronglyMeasurable_const aestronglyMeasurable_const hPI hQI (by simp) (by simp)
    (by simpa only [sub_zero] using hPT) (by simpa only [sub_zero] using hQT)
  have he (n x) : P n x+Q n x-(0+0)=c n*f n x-c0*f0 x := by unfold P Q; ring
  simpa only [he] using h

def harrimanSlaterScale (m : ℝ) (n : ℕ) : ℂ :=
  ((Real.sqrt (m/(((n+1 : ℕ):ℝ)*((n+1).factorial:ℝ))) : ℝ):ℂ)*
    Complex.I^(-(((n+1)*n/2:ℕ):ℤ))

theorem actual_harrimanSlaterScale_tendsto (m : ℕ→ℝ) (m0 : ℝ) (n : ℕ)
    (h : Tendsto m atTop (𝓝 m0)) :
    Tendsto (fun k=>harrimanSlaterScale (m k) n) atTop (𝓝 (harrimanSlaterScale m0 n)) := by
  exact ((Complex.continuous_ofReal.tendsto _).comp
    ((Real.continuous_sqrt.tendsto _).comp (h.div_const _))).mul tendsto_const_nhds

theorem actual_scaled_column_slater_strong
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] {N : ℕ}
    (u : ℕ→Fin N→Fin N→X→ℂ) (w : Fin N→Fin N→X→ℂ)
    (huM : ∀ n j k,Measurable (u n j k)) (hwM : ∀ j k,Measurable (w j k))
    (huI : ∀ n j k,Integrable (fun x=>‖u n j k x‖^2) μ)
    (hwI : ∀ j k,Integrable (fun x=>‖w j k x‖^2) μ)
    (hS : ∀ j k,Tendsto (fun n=>∫ x,‖u n j k x-w j k x‖^2 ∂μ) atTop (𝓝 0))
    (c : ℕ→ℂ) (c0 : ℂ) (hC : Tendsto c atTop (𝓝 c0)) :
    Tendsto (fun n=>∫ x : Fin N→X,‖c n*columnSlater (u n) x-c0*columnSlater w x‖^2
      ∂(Measure.pi (fun _=>μ))) atTop (𝓝 0) := by
  exact actual_scalar_times_strong_L2 _ c c0 (fun n=>columnSlater (u n)) (columnSlater w) hC
    (fun n=>(actual_column_slater_measurable (u n) (huM n)).aestronglyMeasurable)
    (actual_column_slater_measurable w hwM).aestronglyMeasurable
    (fun n=>actual_column_slater_integrable μ (u n) (huM n) (huI n))
    (actual_column_slater_integrable μ w hwM hwI)
    (actual_column_slater_strong μ u w huM hwM huI hwI hS)

theorem actual_normalized_harriman_slater_strong
    {Y : Type*} [MeasurableSpace Y] (μ : Measure (ℝ×Y)) [SigmaFinite μ] (n : ℕ)
    (a : ℕ→ℝ→ℝ) (a0 : ℝ→ℝ) (m : ℕ→ℝ) (m0 : ℝ)
    (hM : Tendsto m atTop (𝓝 m0))
    (f : ℕ→ℝ×Y→ℝ) (f0 : ℝ×Y→ℝ)
    (huM : ∀ l k,Measurable (harrimanOrbital (a l) (m l) (n+1) (f l) k))
    (hwM : ∀ k,Measurable (harrimanOrbital a0 m0 (n+1) f0 k))
    (huI : ∀ l k,Integrable (fun x=>‖harrimanOrbital (a l) (m l) (n+1) (f l) k x‖^2) μ)
    (hwI : ∀ k,Integrable (fun x=>‖harrimanOrbital a0 m0 (n+1) f0 k x‖^2) μ)
    (hS : ∀ k,Tendsto (fun l=>∫ x,‖harrimanOrbital (a l) (m l) (n+1) (f l) k x-
      harrimanOrbital a0 m0 (n+1) f0 k x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun l=>∫ x : Fin (n+1)→ℝ×Y,‖normalizedHarrimanSlater (a l) (m l) n (f l) x-
      normalizedHarrimanSlater a0 m0 n f0 x‖^2 ∂(Measure.pi (fun _=>μ))) atTop (𝓝 0) := by
  exact actual_scaled_column_slater_strong μ (fun l _=>harrimanOrbital (a l) (m l) (n+1) (f l))
    (fun _=>harrimanOrbital a0 m0 (n+1) f0) (fun l _ k=>huM l k) (fun _ k=>hwM k)
    (fun l _ k=>huI l k) (fun _ k=>hwI k) (fun _ k=>hS k)
    (fun l=>harrimanSlaterScale (m l) n) (harrimanSlaterScale m0 n)
    (actual_harrimanSlaterScale_tendsto m m0 n hM)

#print axioms actual_column_slater_measurable
#print axioms actual_column_slater_integrable
#print axioms actual_scalar_times_strong_L2
#print axioms actual_harrimanSlaterScale_tendsto
#print axioms actual_scaled_column_slater_strong
#print axioms actual_normalized_harriman_slater_strong
end
end LiebFiniteSpinSewing
