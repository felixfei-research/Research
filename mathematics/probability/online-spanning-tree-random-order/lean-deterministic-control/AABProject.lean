import AABUniform
open Set Finset
open scoped NNReal
noncomputable section
namespace OnlineTreeControl

def clip {K : ℕ} (z : State K) (i : Fin K) : ℝ := max 0 (min 1 (z i))
def massBound (K : ℕ) : ℝ≥0 := ∑ i : Fin K, ((i.val+1:ℕ):ℝ≥0)
def proj {K : ℕ} (z : State K) (i : Fin K) : ℝ :=
  clip z i / max 1 (smallMass K (clip z))

theorem clip_bounds {K : ℕ} (z : State K) (i : Fin K) : clip z i ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clip_lipschitz (K : ℕ) : LipschitzWith 1 (clip : State K → State K) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, NNReal.coe_one, one_mul, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  have h : LipschitzWith 1 (fun t : ℝ => max 0 (min 1 t)) :=
    ((LipschitzWith.id (α:=ℝ)).const_min 1).const_max 0
  exact (by
    have hh := h.dist_le_mul (x i) (y i)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at hh
    exact hh.trans (norm_le_pi_norm (x-y) i))

theorem mass_lipschitz (K : ℕ) : LipschitzWith (massBound K) (smallMass K) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have he : smallMass K x-smallMass K y =
      ∑ i : Fin K, ((i.val+1:ℕ):ℝ)*(x i-y i) := by
    simp [smallMass, mul_sub, sum_sub_distrib]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  unfold massBound
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) i) (by positivity)

theorem proj_feasible {K : ℕ} (z : State K) : feasible (proj z) := by
  have hd : 0 < max 1 (smallMass K (clip z)) := zero_lt_one.trans_le (le_max_left _ _)
  constructor
  · intro i
    exact div_nonneg (clip_bounds z i).1 hd.le
  · have he : smallMass K (proj z) = smallMass K (clip z)/max 1 (smallMass K (clip z)) := by
      simp only [smallMass, proj, ← mul_div_assoc, Finset.sum_div]
    exact he.trans_le ((div_le_one hd).2 (le_max_right _ _))

theorem proj_eq {K : ℕ} {z : State K} (hz : feasible z) : proj z = z := by
  have hc : clip z = z := by
    funext i
    simp [clip, min_eq_right (z_le_one hz i), max_eq_right (hz.1 i)]
  funext i
  simp [proj, hc, max_eq_left hz.2]

theorem proj_lipschitz (K : ℕ) : LipschitzWith (1+massBound K) (proj : State K → State K) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  let p := max 1 (smallMass K (clip x))
  let q := max 1 (smallMass K (clip y))
  have hp : 1 ≤ p := le_max_left _ _
  have hq : 1 ≤ q := le_max_left _ _
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hd : |p-q| ≤ (massBound K:ℝ)*‖x-y‖ := by
    have h := ((((mass_lipschitz K).comp (clip_lipschitz K)).const_max 1).dist_le_mul x y)
    simpa [p,q,Real.dist_eq,dist_eq_norm] using h
  have hc : |clip x i-clip y i| ≤ ‖x-y‖ := by
    have hl := (clip_lipschitz K).dist_le_mul x y
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul] at hl
    exact (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm (clip x-clip y) i).trans hl)
  have hxn : 0 ≤ clip x i := (clip_bounds x i).1
  have hyn : 0 ≤ clip y i := (clip_bounds y i).1
  have hy1 : clip y i ≤ 1 := (clip_bounds y i).2
  have hpq : 1 ≤ p*q := one_le_mul_of_one_le_of_one_le hp hq
  change ‖clip x i / p - clip y i / q‖ ≤ _
  rw [Real.norm_eq_abs, show clip x i/p-clip y i/q =
    (clip x i-clip y i)/p + clip y i*(q-p)/(p*q) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_nonneg hp0.le, abs_div, abs_of_nonneg (mul_nonneg hp0.le hq0.le),
    abs_mul, abs_of_nonneg hyn, abs_sub_comm q p]
  have h1 : |clip x i-clip y i|/p ≤ ‖x-y‖ :=
    (div_le_self (abs_nonneg _) hp).trans hc
  have h2 : clip y i*|p-q|/(p*q) ≤ (massBound K:ℝ)*‖x-y‖ :=
    (div_le_self (mul_nonneg hyn (abs_nonneg _)) hpq).trans
      ((mul_le_of_le_one_left (abs_nonneg _) hy1).trans hd)
  push_cast
  linarith only [h1,h2,show (1+(massBound K:ℝ))*‖x-y‖ =
     ‖x-y‖+(massBound K:ℝ)*‖x-y‖ by ring]

#print axioms proj_feasible
#print axioms proj_lipschitz
end OnlineTreeControl
