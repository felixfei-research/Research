import ASEPGenericUniformLipschitzPathTest
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
def asepDyadicFloorIndex (n:ℕ)(t:ASEPBrownianInterval):ℕ:=⌊(2:ℝ)^n*t.val⌋₊
theorem asepDyadicFloorIndexLE (n:ℕ)(t:ASEPBrownianInterval):asepDyadicFloorIndex n t≤2^n:=by
  have H:(0:ℝ)≤(2:ℝ)^n*t.val:=mul_nonneg (by positivity) t.property.1
  have h:((asepDyadicFloorIndex n t:ℕ):ℝ)≤(2:ℝ)^n*t.val:=Nat.floor_le H
  exact_mod_cast (h.trans (mul_le_of_le_one_right (by positivity) t.property.2))
def asepDyadicFloorNode (n:ℕ)(t:ASEPBrownianInterval):ASEPBrownianInterval:=
  asepDyadicNode n (asepDyadicFloorIndex n t) (asepDyadicFloorIndexLE n t)
theorem asepDyadicFloorNodeClose (n:ℕ)(t:ASEPBrownianInterval):
    0≤t.val-(asepDyadicFloorNode n t).val ∧ t.val-(asepDyadicFloorNode n t).val≤((2:ℝ)^n)⁻¹:=by
  have H:(0:ℝ)≤(2:ℝ)^n*t.val:=mul_nonneg (by positivity) t.property.1
  have h:((asepDyadicFloorIndex n t:ℕ):ℝ)≤(2:ℝ)^n*t.val:=Nat.floor_le H
  have h':(2:ℝ)^n*t.val<((asepDyadicFloorIndex n t:ℕ):ℝ)+1:=Nat.lt_floor_add_one _
  change 0≤t.val-(asepDyadicFloorIndex n t:ℝ)/(2:ℝ)^n ∧ t.val-(asepDyadicFloorIndex n t:ℝ)/(2:ℝ)^n≤((2:ℝ)^n)⁻¹
  constructor
  · apply sub_nonneg.mpr;exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · rw [sub_le_iff_le_add,inv_eq_one_div,←add_div]
    exact (le_div_iff₀ (by positivity)).2 (by linarith)
theorem asepDyadicFloorNodeLimit (t:ASEPBrownianInterval):Tendsto (fun n=>asepDyadicFloorNode n t) atTop (𝓝 t):=by
  apply Metric.tendsto_nhds.2
  intro e he
  have H:Tendsto (fun n:ℕ=>((2:ℝ)^n)⁻¹) atTop (𝓝 0):=by
    simp_rw [←inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [H.eventually (gt_mem_nhds he)] with n hn
  rw [Subtype.dist_eq,Real.dist_eq,abs_sub_comm,abs_of_nonneg (asepDyadicFloorNodeClose n t).1]
  exact (asepDyadicFloorNodeClose n t).2.trans_lt hn
theorem asepDyadicFloorIndexMono (n:ℕ):Monotone (asepDyadicFloorIndex n):=by
  intro s t h
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left h (by positivity)
#print axioms asepDyadicFloorIndexLE
#print axioms asepDyadicFloorNodeClose
#print axioms asepDyadicFloorNodeLimit
#print axioms asepDyadicFloorIndexMono
end
end ASEPTwoPin
