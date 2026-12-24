import LiebActualRegularizedStrongRemoval

/-! Actual tail estimate for Lemma 3's countable localized determinant
family. The spatial tail set contains all supports of the partition
indices outside a finite head (including their gradients). The pointwise
square-partition and derivative bounds are the actual ones of Lemma 3. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_partition_tail_energy
    {X ι G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (A : Finset ι) (S : Set X) (hSm : MeasurableSet S)
    (η : ι→X→ℝ) (dη : ι→X→G) (w : X→ℝ) (dw : X→G) (L : ℝ)
    (hL : 0≤L) (hP : ∀ x,(∑ i∈A,(η i x)^2)≤1)
    (hG : ∀ x,(∑ i∈A,‖dη i x‖^2)≤L)
    (hS : ∀ i∈A,∀ x∉S,η i x=0 ∧ dη i x=0)
    (hwI : Integrable (fun x=>(w x)^2) μ)
    (hdwI : Integrable (fun x=>‖dw x‖^2) μ)
    (hm : ∀ i∈A,Integrable (fun x=>(η i x*w x)^2) μ)
    (hd : ∀ i∈A,Integrable (fun x=>‖η i x • dw x+w x • dη i x‖^2) μ) :
    (∑ i∈A,((∫ x,(η i x*w x)^2 ∂μ)+
      (∫ x,‖η i x • dw x+w x • dη i x‖^2 ∂μ)))≤
      (1+2*L)*(∫ x in S,(w x)^2 ∂μ)+2*(∫ x in S,‖dw x‖^2 ∂μ) := by
  let P (x : X) := ∑ i∈A,((η i x*w x)^2+‖η i x • dw x+w x • dη i x‖^2)
  let Q (x : X) := (1+2*L)*(w x)^2+2*‖dw x‖^2
  have hPI : Integrable P μ := integrable_finset_sum _ fun i hi=>(hm i hi).add (hd i hi)
  have hQI : Integrable Q μ := (hwI.const_mul _).add (hdwI.const_mul _)
  have hBound (x) : P x≤S.indicator Q x := by
    by_cases hx : x∈S
    · rw [Set.indicator_of_mem hx]
      have hmass : (∑ i∈A,(η i x*w x)^2)≤(w x)^2 := by
        simp_rw [mul_pow]
        rw [←Finset.sum_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hP x) (sq_nonneg (w x))
      have hg := actual_partition_gradient_finite_budget A (fun i=>η i x) (fun i=>dη i x)
        (w x) (dw x) L (hP x) (hG x)
      unfold P Q
      rw [Finset.sum_add_distrib]
      linarith only [hmass,hg]
    · rw [Set.indicator_of_notMem hx]
      unfold P
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro i hi
      rw [(hS i hi x hx).1,(hS i hi x hx).2]
      simp
  have hIntegral := integral_mono hPI (hQI.indicator hSm) hBound
  rw [integral_indicator hSm] at hIntegral
  unfold P Q at hIntegral
  have hEq : (∫ x,∑ i∈A,((η i x*w x)^2+‖η i x • dw x+w x • dη i x‖^2) ∂μ)=
      ∑ i∈A,((∫ x,(η i x*w x)^2 ∂μ)+(∫ x,‖η i x • dw x+w x • dη i x‖^2 ∂μ)) := by
    let f (i : ι) (x : X) := (η i x*w x)^2+‖η i x • dw x+w x • dη i x‖^2
    change (∫ x,∑ i∈A,f i x ∂μ)=_
    have hf (i) (hi : i∈A) : Integrable (f i) μ := (hm i hi).add (hd i hi)
    rw [integral_finset_sum A hf]
    apply Finset.sum_congr rfl
    intro i hi
    exact integral_add (hm i hi) (hd i hi)
  rw [hEq] at hIntegral
  rw [integral_add ((hwI.const_mul _).restrict) ((hdwI.const_mul _).restrict),
      integral_const_mul,integral_const_mul] at hIntegral
  exact hIntegral

theorem actual_partition_tail_determinant_budget
    {X ι G H : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H]
    (μ : Measure X) (A : Finset ι) (S : Set X) (hSm : MeasurableSet S)
    (η : ι→X→ℝ) (dη : ι→X→G) (w : X→ℝ) (dw : X→G) (L C : ℝ)
    (hL : 0≤L) (hC : 0≤C)
    (hP : ∀ x,(∑ i∈A,(η i x)^2)≤1)
    (hG : ∀ x,(∑ i∈A,‖dη i x‖^2)≤L)
    (hS : ∀ i∈A,∀ x∉S,η i x=0 ∧ dη i x=0)
    (hwI : Integrable (fun x=>(w x)^2) μ) (hdwI : Integrable (fun x=>‖dw x‖^2) μ)
    (hm : ∀ i∈A,Integrable (fun x=>(η i x*w x)^2) μ)
    (hd : ∀ i∈A,Integrable (fun x=>‖η i x • dw x+w x • dη i x‖^2) μ)
    (D : ι→H)
    (hOrbital : ∀ i∈A,‖D i‖^2≤C*((∫ x,(η i x*w x)^2 ∂μ)+
      (∫ x,‖η i x • dw x+w x • dη i x‖^2 ∂μ))) :
    (∑ i∈A,‖D i‖^2)≤C*((1+2*L)*(∫ x in S,(w x)^2 ∂μ)+
       2*(∫ x in S,‖dw x‖^2 ∂μ)) := by
  calc
    _ ≤ ∑ i∈A,C*((∫ x,(η i x*w x)^2 ∂μ)+
      (∫ x,‖η i x • dw x+w x • dη i x‖^2 ∂μ)) := Finset.sum_le_sum hOrbital
    _ = C*(∑ i∈A,((∫ x,(η i x*w x)^2 ∂μ)+
      (∫ x,‖η i x • dw x+w x • dη i x‖^2 ∂μ))) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (actual_partition_tail_energy μ A S hSm η dη w dw L hL hP hG hS hwI hdwI hm hd) hC

#print axioms actual_partition_tail_energy
#print axioms actual_partition_tail_determinant_budget
end
end LiebFiniteSpinSewing
