import EndoMellin
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace EndoSpray
local notation "vpos" => volume.restrict (Ioi (0:ℝ))
def count (w v : ℝ) : ℝ := rectCount (Real.pi/w) Real.pi v
def remainder (w v : ℝ) : ℝ := count w v - w*v/(4*Real.pi)
def pairA (v : ℝ) : ℝ := remainder 1 v + remainder (3/2) v
def pairB (v : ℝ) : ℝ := 2*remainder (5/4) v
def gap (v : ℝ) : ℝ := count 1 v + count (3/2) v - 2*count (5/4) v

theorem measurable_count {w : ℝ} (hw : 0 < w) : Measurable (count w) := by
  apply Monotone.measurable
  intro x y hxy
  unfold count
  exact_mod_cast (show rectCount (Real.pi/w) Real.pi x ≤ rectCount (Real.pi/w) Real.pi y from by
    rw [← card_modes,← card_modes]
    apply Finset.card_le_card
    intro p hp
    exact (mem_rectModes (div_pos Real.pi_pos hw) Real.pi_pos p).mpr
      (((mem_rectModes (div_pos Real.pi_pos hw) Real.pi_pos p).mp hp).trans hxy))


theorem count_zero_small {w v : ℝ} (hw : 0 < w) (hv : v ≤ 1) : count w v = 0 := by
  unfold count
  rw [rectCount_zero_below (div_pos Real.pi_pos hw) Real.pi_pos (by nlinarith [Real.pi_gt_three])]
  norm_num

theorem count_zero_nonposit {w v : ℝ} (hw : 0 < w) (hv : v ≤ 0) : count w v = 0 :=
  count_zero_small hw (hv.trans zero_le_one)

theorem bounds_count {w v : ℝ} (hw : 0 < w) (hv : 0 ≤ v) :
    0 ≤ -remainder w v ∧ -remainder w v ≤ (1+w)/Real.pi*Real.sqrt v := by
  have H := actual_rect_remainder (div_pos Real.pi_pos hw) Real.pi_pos hv
  have HH : Real.pi*v/(4*(Real.pi/w)*Real.pi) = w*v/(4*Real.pi) := by
    field_simp [Real.pi_ne_zero,hw.ne']
  rw [HH] at H
  unfold remainder count
  have s : Real.sqrt v / Real.pi + Real.sqrt v / (Real.pi / w) = (1+w)/Real.pi*Real.sqrt v := by
    field_simp [Real.pi_ne_zero,hw.ne']
  rw [s] at H
  exact ⟨by linarith only [H.1], by linarith only [H.2]⟩

theorem gap_eq (v : ℝ) : gap v = pairA v - pairB v := by
  unfold gap pairA pairB remainder; ring

theorem gap_bound {v : ℝ} (hv : 0 ≤ v) : ‖gap v‖ ≤ 9/Real.pi*Real.sqrt v := by
  have H := bounds_count (w:=1) zero_lt_one hv
  have H' := bounds_count (w:=3/2) (by norm_num) hv
  have H'' := bounds_count (w:=5/4) (by norm_num) hv
  rw [Real.norm_eq_abs,abs_le,gap_eq]
  unfold pairA pairB
  have h1 := H.2
  have h2 := H'.2
  have h3 := H''.2
  simp only [div_eq_mul_inv, add_mul, mul_assoc, one_mul] at h1 h2 h3 ⊢
  constructor <;> linarith only [H.1,H'.1,H''.1,h1,h2,h3,show 0 ≤ Real.pi⁻¹ * √v by positivity]

theorem gap_zero {v : ℝ} (hv : v ≤ 1) : gap v = 0 := by
  simp [gap,count_zero_small (by norm_num : (0:ℝ)<1) hv,
    count_zero_small (by norm_num : (0:ℝ)<3/2) hv,
    count_zero_small (by norm_num : (0:ℝ)<5/4) hv]

theorem measurable_gap : Measurable gap :=
  ((measurable_count zero_lt_one).add (measurable_count (by norm_num : (0:ℝ)<3/2))).sub
    (measurable_const.mul (measurable_count (by norm_num : (0:ℝ)<5/4)))

set_option maxHeartbeats 500000 in
theorem gap_weight {s : ℝ} (hs : 1/2 < s) :
    Integrable (fun v => gap v * v^(-s-1)) vpos := by
  have hgm := measurable_gap
  let f := fun v : ℝ => gap v*v^(-s-1)
  let g := fun v : ℝ => 9/Real.pi*v^(-s-1/2)
  have hfar : IntegrableOn f (Ioi 1) := by
    have H : IntegrableOn g (Ioi 1) := ((integrableOn_Ioi_rpow_iff (s:= -s-1/2) (by norm_num : (0:ℝ)<1)).2 (by linarith)).const_mul (9/Real.pi)
    change Integrable f (volume.restrict (Ioi (1:ℝ)))
    refine Integrable.mono' (μ:=volume.restrict (Ioi (1:ℝ))) (f:=f) (g:=g) H ?_ ?_
    · exact (hgm.mul (measurable_id.pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv' : 0 < v := zero_lt_one.trans hv
      have hh := mul_le_mul_of_nonneg_right (gap_bound hv'.le) (Real.rpow_nonneg hv'.le (-s-1))
      have hEq : Real.sqrt v * v^(-s-1) = v^(-s-1/2) := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_add hv']
        congr 1; ring
      change ‖gap v * v^(-s-1)‖ ≤ 9/Real.pi*v^(-s-1/2)
      rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg hv'.le _)]
      rw [mul_assoc,hEq] at hh
      exact hh
  have hnear : IntegrableOn f (Ioc 0 1) := by
    have h : EqOn f (fun _ : ℝ => (0:ℝ)) (Ioc 0 1) := by
      intro v hv
      change gap v * v^(-s-1) = 0
      rw [gap_zero hv.2,zero_mul]
    have hz : IntegrableOn (fun _ : ℝ => (0:ℝ)) (Ioc 0 1) := by
      exact integrable_zero ℝ ℝ _
    exact (integrableOn_congr_fun h measurableSet_Ioc).mpr hz
  have hh := hnear.union hfar
  rwa [Ioc_union_Ioi_eq_Ioi zero_le_one] at hh


theorem integrable_count_exp {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    Integrable (fun v => count w v * Real.exp (-t*v)) vpos := by
  have h := (gamma_kernel 1 t (by norm_num) ht).1
  simp only [Real.rpow_one] at h
  apply Integrable.mono' (h.const_mul (w/(4*Real.pi)))
    (((measurable_count hw).mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hpos : 0 ≤ count w v := Nat.cast_nonneg _
  have H := (bounds_count hw hv.le).1
  unfold remainder at H
  change ‖count w v * Real.exp (-t*v)‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg hpos (Real.exp_pos _).le)]
  calc
    _ ≤ (w*v/(4*Real.pi))*Real.exp (-t*v) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = w/(4*Real.pi)*(Real.exp (-(t*v))*v) := by ring_nf

theorem count_laplace_posDomain {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    (∫ v, count w v * Real.exp (-t*v) ∂vpos) =
    positiveRow (Real.pi/w) t * positiveRow Real.pi t / t := by
  rw [← rect_laplace (div_pos Real.pi_pos hw) Real.pi_pos ht]
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  by_cases hv : 0 < v
  · rw [Set.indicator_of_mem (show v ∈ Ioi (0:ℝ) from hv)]
    rfl
  · rw [Set.indicator_of_notMem (show v ∉ Ioi (0:ℝ) from hv)]
    change 0 = count w v * _
    rw [count_zero_nonposit hw (le_of_not_gt hv),zero_mul]

theorem gap_laplace_pos (t : ℝ) (ht : 0 < t) :
    0 < ∫ v, gap v * Real.exp (-t*v) ∂vpos := by
  have h1 := integrable_count_exp (w:=1) zero_lt_one ht
  have h2 := integrable_count_exp (w:=3/2) (by norm_num) ht
  have hm := integrable_count_exp (w:=5/4) (by norm_num) ht
  let l₁ := fun v => count 1 v * Real.exp (-t*v)
  let l₂ := fun v => count (3/2) v * Real.exp (-t*v)
  let lm := fun v => count (5/4) v * Real.exp (-t*v)
  have heq : (fun v => gap v * Real.exp (-t*v)) = (l₁+l₂) - fun v => 2*lm v := by
    funext v
    simp only [l₁,l₂,lm,Pi.sub_apply,Pi.add_apply,gap]
    ring
  have hh₁ : Integrable l₁ vpos := h1
  have hh₂ : Integrable l₂ vpos := h2
  have hhm : Integrable lm vpos := hm
  rw [heq]
  change 0 < ∫ v, (l₁ v+l₂ v)-2*lm v ∂vpos
  have HS := integral_sub (hh₁.add hh₂) (hhm.const_mul 2)
  change (∫ v, (l₁ v+l₂ v)-2*lm v ∂vpos) =
    (∫ v, l₁ v+l₂ v ∂vpos) - ∫ v, 2*lm v ∂vpos at HS
  rw [HS, integral_add hh₁ hh₂, integral_const_mul]
  dsimp [l₁,l₂,lm]
  rw [count_laplace_posDomain (by norm_num) ht, count_laplace_posDomain (by norm_num) ht,
    count_laplace_posDomain (by norm_num) ht]
  have H := center_heat t ht
  rw [positiveRow_rowHeat ht (by norm_num),positiveRow_rowHeat ht (by norm_num),
    positiveRow_rowHeat ht (by norm_num)] at H
  have H' := posRow_pos (a:=Real.pi) Real.pi_pos ht
  have H'' : 0 < positiveRow (Real.pi/1) t + positiveRow (Real.pi/(3/2)) t -
      2*positiveRow (Real.pi/(5/4)) t := by linarith
  rw [← add_div,← add_mul,← mul_div_assoc,← sub_div]
  apply div_pos _ ht
  nlinarith only [mul_pos H'' H']

theorem strict_mellin_separation (s : ℝ) (hs : 1/2 < s) :
    0 < ∫ v, (pairA v-pairB v) * v^(-s-1) ∂vpos := by
  simp_rw [← gap_eq]
  exact mellin_pos_of_laplace gap measurable_gap
    s (by linarith) (gap_weight hs) gap_laplace_pos

#print axioms strict_mellin_separation
