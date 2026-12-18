import NashVolume

noncomputable section
namespace NishimoriOrder
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped BigOperators ENNReal Topology

def padSpin {v n : ℕ} (h : v≤n) (z : Bool) (a : Spin (Fin v)) : Spin (Fin n) :=
  fun i => if h : i.val<v then a ⟨i.val,h⟩ else z

def padEstimate {v n : ℕ} (h : v≤n) (z : Bool)
    (est : (LocalEdge v → ℝ) → Spin (Fin v)) (y : LocalEdge n → ℝ) : Spin (Fin n) :=
  padSpin h z (est (y ∘ prefixEdge h))

theorem padEstimate_measurable {v n : ℕ} (h : v≤n) (z : Bool)
    {est : (LocalEdge v → ℝ) → Spin (Fin v)} (he : Measurable est) :
    Measurable (padEstimate h z est) :=
  (measurable_of_finite (padSpin h z)).comp
    (he.comp (measurable_pi_lambda _ fun e => measurable_pi_apply (prefixEdge h e)))

theorem padOverlap {v n : ℕ} (h : v≤n) (z : Bool) (a : Spin (Fin v)) (x : Spin (Fin n)) :
    overlap (padSpin h z a) x =
      overlap a (x ∘ Fin.castLE h) + sign z*(∑ i : Fin n with ¬i.val<v, sign (x i)) := by
  unfold overlap
  let P := fun i : Fin n => i.val<v
  let f := fun i : Fin n => sign (padSpin h z a i)*sign (x i)
  have F : (Finset.univ.filter P) = Finset.univ.image (Fin.castLE h) := by
    apply Finset.ext
    intro i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    exact ⟨fun hi => ⟨⟨i.val,hi⟩,rfl⟩,fun ⟨j,he⟩ => he ▸ j.isLt⟩
  have hf : (∑ i ∈ univ.filter P, f i) = ∑ i : Fin v, sign (a i)*sign ((x ∘ Fin.castLE h) i) := by
    rw [F,sum_image (fun _ _ _ _ E => Fin.castLE_injective h E)]
    apply sum_congr rfl
    intro i _
    have H : (Fin.castLE h i).val<v := i.isLt
    simp only [f,padSpin,dif_pos H,Function.comp_apply]
    rfl
  have hq : (∑ i ∈ univ.filter (fun i => ¬ P i), f i) =
      sign z*(∑ i : Fin n with ¬i.val<v, sign (x i)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mem_filter] at hi
    have hi' : ¬i.val<v := hi.2
    simp only [f,padSpin,dif_neg hi']
  change ∑ i, f i = _
  rw [← sum_filter_add_sum_filter_not (s:=univ) P, hf,hq]

theorem pad_no_loss {v n : ℕ} (h : v≤n) (N : ℝ)
    (a : Spin (Fin v)) (x : Spin (Fin n)) :
    (overlap a (x ∘ Fin.castLE h)/N)^2 ≤
      ((overlap (padSpin h true a) x/N)^2 + (overlap (padSpin h false a) x/N)^2)/2 := by
  rw [padOverlap,padOverlap]
  rw [show sign true = 1 by norm_num [sign],show sign false = -1 by norm_num [sign],one_mul,neg_one_mul]
  simp only [div_eq_mul_inv]
  let A := overlap a (x ∘ Fin.castLE h)
  let B := ∑ i : Fin n with ¬i.val<v, sign (x i)
  change (A*N⁻¹)^2 ≤ (((A+B)*N⁻¹)^2 + ((A+ -B)*N⁻¹)^2)*2⁻¹
  have H : (((A+B)*N⁻¹)^2 + ((A+ -B)*N⁻¹)^2)*2⁻¹ = (A*N⁻¹)^2 + (B*N⁻¹)^2 := by ring
  rw [H]
  exact le_add_of_nonneg_right (sq_nonneg _)

#print axioms pad_no_loss
end NishimoriOrder
