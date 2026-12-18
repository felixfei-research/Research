import ChargeGevreyMajorant
import Mathlib.Tactic.FieldSimp
namespace CriticalChargeGevrey

noncomputable def weight (a : ℝ) (n j : ℕ) : ℝ := a*(1-(j:ℝ)/(2*(n:ℝ)))

theorem schedule_step {a : ℝ} {n j : ℕ} (ha : 0<a) (hn : 0<n) (hj : j<n) :
    0<weight a n (j+1) ∧ weight a n (j+1)<weight a n j ∧ weight a n j≤a ∧
    weight a n j-weight a n (j+1)=a/(2*(n:ℝ)) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hjR : (j:ℝ)+1≤n := by exact_mod_cast (Nat.succ_le_of_lt hj)
  have hdiv : (j:ℝ)/(2*n)≤1 := (div_le_iff₀ (by positivity : 0<2*(n:ℝ))).2 (by linarith)
  have hdiv' : ((j:ℝ)+1)/(2*n)≤(1:ℝ)/2 := (div_le_iff₀ (by positivity : 0<2*(n:ℝ))).2 (by linarith)
  have he : weight a n j-weight a n (j+1)=a/(2*(n:ℝ)) := by
    unfold weight
    push_cast
    field_simp
    <;> ring
  refine ⟨?_,by linarith [div_pos ha (by positivity : 0<2*(n:ℝ))],?_,he⟩
  · unfold weight
    push_cast
    exact mul_pos ha (by linarith)
  · apply mul_le_of_le_one_right ha.le
    exact sub_le_self _ (by positivity)

theorem schedule_loss_exact {a : ℝ} {n j : ℕ} (ha : 0<a) (hn : 0<n) (hj : j<n) :
    ((weight a n j-weight a n (j+1))⁻¹)^2 = (2/a)^2*(n:ℝ)^2 := by
  rw [(schedule_step ha hn hj).2.2.2,inv_div]
  rw [show 2*(n:ℝ)/a=(2/a)*n by ring, mul_pow]

-- The source upper bound below is the norm of the printed Coulomb forcing:
-- it retains the coefficient index k+1 and each previous profile at the *input* weight.
theorem weighted_coulomb_recursion
    (w : ℝ→ℕ→ℝ) (F : ℝ→ℕ→ℝ) (e : ℕ→ℝ)
    {a C H M : ℝ} (ha : 0<a) (hC : 0≤C) (hH : 1≤H) (hM : 1≤M)
    (hzero : w a 0≤M)
    (hnonneg : ∀ b j,0≤w b j)
    (hmonotone : ∀ {b c},0<b→b≤c→c≤a→∀ j,w b j≤w c j)
    (hcoefficient : ∀ b,0<b→b≤a→∀ j,|e (j+1)|≤H*w b j)
    (hforced : ∀ b j,0<b→b≤a→F b j≤H*w b j+∑ i∈Finset.range j,|e (i+1)| *w b (j-i))
    (hInv : ∀ {b c},0<b→b<c→c≤a→∀ j,
      w b (j+1)≤C*((c-b)⁻¹)^2*F c j) :
    ∀ n : ℕ,0<n→∀ j≤n,w (weight a n j) j≤M*(4*M*(C*(2/a)^2*H)*(n:ℝ)^2)^j := by
  intro n hn
  let v := fun j=>w (weight a n j) j
  let A := C*(2/a)^2*H*(n:ℝ)^2
  have hv0 : v 0≤M := by simpa [v,weight] using hzero
  have hA : 0≤A := by dsimp [A]; positivity
  have hStep (j : ℕ) (hj : j<n) :
      v (j+1)≤A*(v j+∑ i ∈ Finset.range j, v i*v (j-i)) := by
    rcases schedule_step ha hn hj with ⟨hb,hbc,hca,he⟩
    have hc : 0<weight a n j := hb.trans hbc
    have hss : (∑ i∈Finset.range j,|e (i+1)| *w (weight a n j) (j-i)) ≤
        ∑ i∈Finset.range j,H*(v i*v (j-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hii := Finset.mem_range.mp hi
      have hbw (k : ℕ) (hk : k≤j) : weight a n j≤weight a n k := by
        unfold weight
        apply mul_le_mul_of_nonneg_left _ ha.le
        gcongr
      have he0 : |e (i+1)|≤H*v i :=
        (hcoefficient _ hc hca i).trans (mul_le_mul_of_nonneg_left
          (hmonotone hc (hbw i (by omega)) (by unfold weight; apply mul_le_of_le_one_right ha.le; exact sub_le_self _ (by positivity)) _) (by linarith))
      have hu : w (weight a n j) (j-i)≤v (j-i) := hmonotone hc (hbw _ (by omega)) (by unfold weight; apply mul_le_of_le_one_right ha.le; exact sub_le_self _ (by positivity)) _
      rw [←mul_assoc]
      exact mul_le_mul he0 hu (hnonneg _ _) (mul_nonneg (by linarith) (hnonneg _ _))
    rw [← Finset.mul_sum] at hss
    have hf := (hforced _ j hc hca).trans (add_le_add_left hss _)
    unfold v at hf
    rw [←mul_add] at hf
    have h := hInv hb hbc hca j
    rw [schedule_loss_exact ha hn hj] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_)
    dsimp [A,v]
    ring
  intro j hj
  convert loss_step_majorant v n hM hA hv0 (fun k _=>hnonneg _ _) hStep j hj using 1
  dsimp [A,v]
  ring

end CriticalChargeGevrey
