import LLLGridWindow
import LLLGramImages

open scoped BigOperators
namespace LLLCharge
noncomputable section

def actual_sampled_gram (M : ℕ) (L a : ℝ) (j l : ℕ) : ℝ :=
  ∑ u ∈ centeredWindow M, periodize L a j (a*u) * periodize L a l (a*u)

def principal_gram (M : ℕ) (a : ℝ) (j l : ℕ) : ℝ :=
  ∑ u ∈ centeredWindow M, a*(oscillator j (a*u)*oscillator l (a*u))

def tailGridBound (N : ℕ) (L a : ℝ) :=
  (oscEnvelopeConstant N)^2*Real.exp (-oscEnvelopeRate N*L^2/9) *
    imageGridBound (oscEnvelopeRate N*a^2)

theorem sampled_gram_image_transfer {M j l : ℕ} {L a : ℝ}
    (hL : 1≤L) (ha : 0<a) (hML : (M:ℝ)*a=L) :
    |actual_sampled_gram M L a j l-principal_gram M a j l| ≤ (M:ℝ)*gramImageBound L a j l := by
  unfold actual_sampled_gram principal_gram
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ u ∈ centeredWindow M, gramImageBound L a j l := Finset.sum_le_sum fun u hu =>
      actual_periodized_product_error hL (centeredWindow_inside ha hML hu) ha.le j l
    _ = _ := by simp [centeredWindow_card,nsmul_eq_mul]

theorem actual_principal_spatial_summable (j l : ℕ) {a : ℝ} (ha : 0<a) :
    Summable (fun u : ℤ => ‖pairFn j l (a*u)‖) := by
  let N := j+l
  let c := 2*oscEnvelopeRate N*a^2
  have hc : 0<c := by unfold c oscEnvelopeRate; positivity
  obtain ⟨H,_⟩ := alias_explicit_grid_bound hc (L := 1) (x := 0) le_rfl (by norm_num)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (H.mul_left ((oscEnvelopeConstant N)^2))
  intro u
  have E := pair_derivative_norm_bound (k := 0) (j := j) (l := l) (N := N)
    (by dsimp [N]; omega) (by dsimp [N]; omega) (a*u)
  rw [iteratedDeriv_zero] at E
  unfold pairBound at E
  simp only [pow_zero,one_mul] at E
  refine E.trans_eq ?_
  unfold c gridTerm
  simp only [mul_one,zero_add, mul_pow]
  congr 2
  ring

theorem principal_gram_window_transfer {M j l N : ℕ} (hM : 3≤M) (hj : j≤N) (hl : l≤N)
    {a L : ℝ} (ha : 0<a) (hML : (M:ℝ)*a=L) :
    ‖(a : ℂ)*(∑' u : ℤ, pairFn j l (a*u)) - (principal_gram M a j l : ℂ)‖ ≤
      a*tailGridBound N L a := by
  let I := {u : ℤ // u ∉ centeredWindow M}
  have hs := (actual_principal_spatial_summable j l ha).of_norm
  have H := hs.sum_add_tsum_subtype_compl (centeredWindow M)
  have E : (principal_gram M a j l : ℂ) =
      (a : ℂ)*(∑ u ∈ centeredWindow M, pairFn j l (a*u)) := by
    unfold principal_gram pairFn
    push_cast
    rw [Finset.mul_sum]
  rw [← H,E,mul_add,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  apply mul_le_mul_of_nonneg_left _ ha.le
  obtain ⟨Hnorm,Hbound⟩ := centered_grid_tail hM hj hl ha hML
  exact (norm_tsum_le_tsum_norm Hnorm).trans Hbound

/-- Entrywise bound on the actual Gram matrix of periodized sampled
Hermite vectors, with the high-frequency, omitted-grid and image
contributions all kept separately. -/
theorem actual_periodized_gram_entry {M k j l N : ℕ} (hM : 3≤M) (hk : 2≤k)
    (hj : j+k≤N) (hl : l+k≤N)
    {a L : ℝ} (hL : 1≤L) (ha : 0<a) (hML : (M:ℝ)*a=L) :
    |actual_sampled_gram M L a j l - (if j=l then 1 else 0)| ≤
      (M:ℝ)*gramImageBound L a j l + a*tailGridBound N L a +
        pairIntegralBound k N/(2*Real.pi)^k*a^k*frequencyConstant k := by
  let Z : ℂ := (if j=l then 1 else 0)
  let P : ℂ := (principal_gram M a j l : ℂ)
  let Q : ℂ := (a : ℂ)*(∑' u : ℤ, pairFn j l (a*u))
  let G : ℂ := actual_sampled_gram M L a j l
  have E : |actual_sampled_gram M L a j l - (if j=l then 1 else 0)| = ‖G-Z‖ := by
    have H : (((if j=l then 1 else 0):ℝ):ℂ) = Z := by dsimp [Z]; split <;> norm_num
    dsimp [G]
    rw [← H,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have EP : ‖G-P‖ = |actual_sampled_gram M L a j l-principal_gram M a j l| := by
    dsimp [G,P]
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have h1 := sampled_gram_image_transfer (j := j) (l := l) hL ha hML
  have h2 := principal_gram_window_transfer hM (j := j) (l := l) (N := N)
    (by omega) (by omega) ha hML
  have h3 := actual_principal_grid_quadrature hk hj hl ha
  rw [E,show G-Z=(G-P)-(Q-P)+(Q-Z) by ring]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (EP ▸ h1) h2)) h3)

#print axioms actual_periodized_gram_entry
end
end LLLCharge
