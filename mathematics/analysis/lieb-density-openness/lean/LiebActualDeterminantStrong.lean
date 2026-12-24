import LiebActualTensorStrong

/-! Actual strong L² convergence of determinant values and any replaced
column. The proof uses the literal finite Leibniz sum, the exact
configuration product measure and actual tensor convergence. -/
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_L2_finite_sum_strong
    {ι X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    (μ : Measure X) (A : Finset ι) (f : ℕ→ι→X→H) (g : ι→X→H)
    (hfM : ∀ n i,AEStronglyMeasurable (f n i) μ) (hgM : ∀ i,AEStronglyMeasurable (g i) μ)
    (hfI : ∀ n i,Integrable (fun x=>‖f n i x‖^2) μ) (hgI : ∀ i,Integrable (fun x=>‖g i x‖^2) μ)
    (hS : ∀ i,Tendsto (fun n=>∫ x,‖f n i x-g i x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖(∑ i∈A,f n i x)-(∑ i∈A,g i x)‖^2 ∂μ) atTop (𝓝 0) := by
  classical
  have hSum (B : Finset ι) (u : ι→X→H)
      (hM : ∀ i,AEStronglyMeasurable (u i) μ)
      (hI : ∀ i,Integrable (fun x=>‖u i x‖^2) μ) :
      AEStronglyMeasurable (fun x=>∑ i∈B,u i x) μ ∧ Integrable (fun x=>‖∑ i∈B,u i x‖^2) μ := by
    induction B using Finset.induction_on with
    | empty => simp [aestronglyMeasurable_const]
    | @insert i B hi hB =>
      have hm : AEStronglyMeasurable (fun x=>-(∑ j∈B,u j x)) μ := hB.1.neg
      have hI' : Integrable (fun x=>‖-(∑ j∈B,u j x)‖^2) μ := by simpa only [norm_neg] using hB.2
      refine ⟨by simpa only [Finset.sum_insert hi] using (hM i).add hB.1,?_⟩
      simpa only [Finset.sum_insert hi,sub_neg_eq_add] using actual_L2_sq_sub_integrable μ (u i)
        (fun x=>-(∑ j∈B,u j x)) (hM i) hm (hI i) hI'
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi hA =>
    have hF (n) := hSum A (f n) (hfM n) (hfI n)
    have hG := hSum A g hgM hgI
    have h := actual_L2_addition_from_strong μ (fun n=>f n i) (fun n x=>∑ j∈A,f n j x)
      (g i) (fun x=>∑ j∈A,g j x)
      (fun n=>hfM n i) (fun n=>(hF n).1) (hgM i) hG.1
      (fun n=>hfI n i) (fun n=>(hF n).2) (hgI i) hG.2 (hS i) hA
    simpa only [Finset.sum_insert hi] using h

def columnSlater {X : Type*} {N : ℕ} (u : Fin N→Fin N→X→ℂ) (x : Fin N→X) : ℂ :=
  (Matrix.of (fun k j=>u j k (x j)) : Matrix (Fin N) (Fin N) ℂ).det

theorem actual_column_slater_strong
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] {N : ℕ}
    (u : ℕ→Fin N→Fin N→X→ℂ) (w : Fin N→Fin N→X→ℂ)
    (huM : ∀ n j k,Measurable (u n j k)) (hwM : ∀ j k,Measurable (w j k))
    (huI : ∀ n j k,Integrable (fun x=>‖u n j k x‖^2) μ)
    (hwI : ∀ j k,Integrable (fun x=>‖w j k x‖^2) μ)
    (hS : ∀ j k,Tendsto (fun n=>∫ x,‖u n j k x-w j k x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x : Fin N→X,‖columnSlater (u n) x-columnSlater w x‖^2
      ∂(Measure.pi (fun _=>μ))) atTop (𝓝 0) := by
  classical
  let ν : Measure (Fin N→X) := Measure.pi (fun _=>μ)
  let F (n : ℕ) (σ : Equiv.Perm (Fin N)) (x : Fin N→X) :=
    permSignC σ*(∏ j,u n j (σ j) (x j))
  let G (σ : Equiv.Perm (Fin N)) (x : Fin N→X) :=
    permSignC σ*(∏ j,w j (σ j) (x j))
  have hFM (n σ) : AEStronglyMeasurable (F n σ) ν :=
    (measurable_const.mul (actual_tensor_product_measurable (fun j=>u n j (σ j)) (fun j=>huM n j (σ j)))).aestronglyMeasurable
  have hGM (σ) : AEStronglyMeasurable (G σ) ν :=
    (measurable_const.mul (actual_tensor_product_measurable (fun j=>w j (σ j)) (fun j=>hwM j (σ j)))).aestronglyMeasurable
  have hSign (σ : Equiv.Perm (Fin N)) : ‖permSignC σ‖=1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [permSignC,h]
  have hFI (n σ) : Integrable (fun x=>‖F n σ x‖^2) ν := by
    simp only [F,norm_mul,hSign,one_mul]
    exact actual_tensor_product_squared_integrable μ (fun j=>u n j (σ j)) (fun j=>huI n j (σ j))
  have hGI (σ) : Integrable (fun x=>‖G σ x‖^2) ν := by
    simp only [G,norm_mul,hSign,one_mul]
    exact actual_tensor_product_squared_integrable μ (fun j=>w j (σ j)) (fun j=>hwI j (σ j))
  have hT (σ) : Tendsto (fun n=>∫ x,‖F n σ x-G σ x‖^2 ∂ν) atTop (𝓝 0) := by
    simp only [F,G,←mul_sub,norm_mul,hSign,one_mul]
    exact actual_tensor_product_L2_strong μ (fun n j=>u n j (σ j)) (fun j=>w j (σ j))
      (fun n j=>huM n j (σ j)) (fun j=>hwM j (σ j))
      (fun n j=>huI n j (σ j)) (fun j=>hwI j (σ j)) (fun j=>hS j (σ j))
  have h := actual_L2_finite_sum_strong ν Finset.univ F G hFM hGM hFI hGI hT
  have he (n x) : columnSlater (u n) x=∑ σ,F n σ x := by
    unfold columnSlater
    rw [Matrix.det_apply']
    simp [F,permSignC]
  have he0 (x) : columnSlater w x=∑ σ,G σ x := by
    unfold columnSlater
    rw [Matrix.det_apply']
    simp [G,permSignC]
  simpa only [←he,←he0] using h

theorem actual_raw_slater_strong
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] {N : ℕ}
    (u : ℕ→Fin N→X→ℂ) (w : Fin N→X→ℂ)
    (huM : ∀ n k,Measurable (u n k)) (hwM : ∀ k,Measurable (w k))
    (huI : ∀ n k,Integrable (fun x=>‖u n k x‖^2) μ) (hwI : ∀ k,Integrable (fun x=>‖w k x‖^2) μ)
    (hS : ∀ k,Tendsto (fun n=>∫ x,‖u n k x-w k x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x : Fin N→X,‖rawSlater (u n) x-rawSlater w x‖^2
      ∂(Measure.pi (fun _=>μ))) atTop (𝓝 0) :=
  actual_column_slater_strong μ (fun n _ k=>u n k) (fun _ k=>w k)
    (fun n _ k=>huM n k) (fun _ k=>hwM k) (fun n _ k=>huI n k) (fun _ k=>hwI k) (fun _ k=>hS k)

def changedColumnSlater {X : Type*} {N : ℕ} (i : Fin N) (u du : Fin N→X→ℂ) (x : Fin N→X) :=
  columnSlater (fun j k=>if j=i then du k else u k) x

theorem actual_changed_column_slater_strong
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] {N : ℕ}
    (i : Fin N) (u du : ℕ→Fin N→X→ℂ) (w dw : Fin N→X→ℂ)
    (huM : ∀ n k,Measurable (u n k)) (hwM : ∀ k,Measurable (w k))
    (hduM : ∀ n k,Measurable (du n k)) (hdwM : ∀ k,Measurable (dw k))
    (huI : ∀ n k,Integrable (fun x=>‖u n k x‖^2) μ) (hwI : ∀ k,Integrable (fun x=>‖w k x‖^2) μ)
    (hduI : ∀ n k,Integrable (fun x=>‖du n k x‖^2) μ) (hdwI : ∀ k,Integrable (fun x=>‖dw k x‖^2) μ)
    (hS : ∀ k,Tendsto (fun n=>∫ x,‖u n k x-w k x‖^2 ∂μ) atTop (𝓝 0))
    (hDS : ∀ k,Tendsto (fun n=>∫ x,‖du n k x-dw k x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x : Fin N→X,‖changedColumnSlater i (u n) (du n) x-changedColumnSlater i w dw x‖^2
      ∂(Measure.pi (fun _=>μ))) atTop (𝓝 0) := by
  unfold changedColumnSlater
  apply actual_column_slater_strong
  · intro n j k; by_cases h:j=i <;> simp [h,huM,hduM]
  · intro j k; by_cases h:j=i <;> simp [h,hwM,hdwM]
  · intro n j k; by_cases h:j=i <;> simp [h,huI,hduI]
  · intro j k; by_cases h:j=i <;> simp [h,hwI,hdwI]
  · intro j k; by_cases h:j=i <;> simp [h,hS,hDS]

#print axioms actual_L2_finite_sum_strong
#print axioms actual_column_slater_strong
#print axioms actual_raw_slater_strong
#print axioms actual_changed_column_slater_strong
end
end LiebFiniteSpinSewing
