import BGKRescaledJets

noncomputable section
namespace BGKEnergyOrbit
open Filter Set MeasureTheory
open scoped Topology SchwartzMap

set_option maxHeartbeats 2500000 in
theorem model_envelope (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) :
    ∃ C≥0, ∀ y b α β v : ℝ, |y|≤1 → 1/2≤b → b≤2 → |α|≤1 → |β|≤1 →
      ∀ i : Fin 6, ‖modelJets g y b α β v i‖ ≤ C/(1+v^2) := by
  obtain ⟨C₀,hC₀,hg⟩ := schwartz_fourth_weight g
  obtain ⟨C₁,hC₁,hj⟩ := actual_Jets_bound g hq hf
  let M := 144*C₀+16*C₁
  have hM : 0≤M := by dsimp [M]; positivity
  refine ⟨48*M,by positivity,?_⟩
  intro y b α β v hy hb₁ hb₂ hα hβ i
  have hb : 0<b := by linarith
  let s : ℝ := if b*v<0 then -1 else 1
  let w := s*Real.sqrt (2*((b*v)^2/2-y))
  have hs : |s|=1 := by dsimp [s]; split_ifs <;> norm_num
  have pv : 0 < 1+v^2 := by positivity
  have bb : v^2 ≤ 4*(b*v)^2 := by
    have T : (1:ℝ)≤4*b^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right T (sq_nonneg v)]
  have B : 1+v^2 ≤ 4*(1+(b*v)^2) := by linarith
  have B2 : (1+v^2)^2 ≤ 16*(1+(b*v)^2)^2 := by rw [←show (4:ℝ)^2=16 by norm_num,←mul_pow]; gcongr
  have G : 1+v^2 ≤ 12*(1+w^2) := by
    have T := energy_weight_transfer (v:=b*v) (by norm_num : (0:ℝ)≤1) hy hs
    change 1+(b*v)^2 ≤ _*(1+w^2) at T
    linarith
  have G2 : (1+v^2)^2 ≤ 144*(1+w^2)^2 := by rw [←show (12:ℝ)^2=144 by norm_num,←mul_pow]; gcongr
  let s₀ := signedBranch g y (b*v)
  let s₁ := signedBranchD g y (b*v)
  let s₂ := signedBranchDD g y (b*v)
  let m := M/(1+v^2)^2
  have hm : 0≤m := by dsimp [m]; positivity
  have hS₀ : |s₀|≤m := by
    change |g w|≤ _
    apply (show |g w|≤ C₀/(1+w^2)^2 by simpa using hg w).trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    dsimp [m,M]
    nlinarith [mul_le_mul_of_nonneg_left G2 hC₀,
      mul_nonneg hC₁ (sq_nonneg (1+w^2))]
  have hs₁₂ : |s₁|+|s₂| ≤ C₁/(1+(b*v)^2)^2 := by
    simpa only [Real.norm_eq_abs,s₁,s₂] using hj y (b*v) hy
  have hS (U : ℝ) (H : U ≤ |s₁|+|s₂|) : U≤m := H.trans (hs₁₂.trans (by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    dsimp [m,M]
    nlinarith [mul_le_mul_of_nonneg_left B2 hC₁,
      mul_nonneg hC₀ (sq_nonneg (1+(b*v)^2))]))
  have hS₁ := hS |s₁| (le_add_of_nonneg_right (abs_nonneg _))
  have hS₂ := hS |s₂| (le_add_of_nonneg_left (abs_nonneg _))
  have hbabs : |b|≤2 := by simpa only [abs_of_pos hb] using hb₂
  have hv1 : |b*v| ≤ 2*(1+v^2) := by
    rw [abs_mul]
    have T : |v|≤1+v^2 := by nlinarith [sq_nonneg (|v|-1/2),sq_abs v]
    nlinarith [mul_le_mul_of_nonneg_left T  (abs_nonneg b)]
  have hv2 : (b*v)^2≤4*(1+v^2) := by
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show b^2≤4 by nlinarith) (sq_nonneg v)]
  have hR : 48*M/(1+v^2) = 48*m*(1+v^2) := by dsimp [m]; field_simp
  rw [hR,Real.norm_eq_abs]
  have hp1 : 1≤1+v^2 := le_add_of_nonneg_right (sq_nonneg v)
  have hb3 : b^3≤8 := (pow_le_pow_left₀ hb.le hb₂ 3).trans_eq (by norm_num)
  fin_cases i
  · change |b*s₀|≤_
    rw [abs_mul]
    exact (mul_le_mul hbabs hS₀ (abs_nonneg _) (by norm_num)).trans (by nlinarith [mul_le_mul_of_nonneg_left hp1 hm])
  · change |-b^2*s₁*α|≤_
    rw [abs_mul,abs_mul,show |-b^2|=b^2 by rw [abs_neg,abs_of_nonneg (sq_nonneg b)]]
    have T := mul_le_mul (show b^2≤4 by nlinarith) hS₁ (abs_nonneg _) (by norm_num)
    exact (mul_le_mul T hα (abs_nonneg _) (by positivity)).trans (by nlinarith [mul_le_mul_of_nonneg_left hp1 hm])
  · change |b^2*s₁*(b*v)|≤_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg b)]
    have T := mul_le_mul (show b^2≤4 by nlinarith) hS₁ (abs_nonneg _) (by norm_num)
    exact (mul_le_mul T hv1 (abs_nonneg _) (by positivity)).trans (by nlinarith)
  · change |b^3*(s₂*α^2-s₁*β)|≤_
    rw [abs_mul,abs_of_nonneg (pow_nonneg hb.le _)]
    have T : |s₂*α^2-s₁*β| ≤ 2*m := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg α)]
      rw [two_mul]
      exact add_le_add
        ((mul_le_mul hS₂ (by nlinarith [sq_abs α,abs_nonneg α]) (sq_nonneg α) hm).trans_eq (mul_one _))
        ((mul_le_mul hS₁ hβ (abs_nonneg _) hm).trans_eq (mul_one _))
    exact (mul_le_mul hb3 T (abs_nonneg _) (by norm_num)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hp1 hm])
  · change |-b^3*s₂*(b*v)*α|≤_
    rw [abs_mul,abs_mul,abs_mul,show |-b^3|=b^3 by rw [abs_neg,abs_of_nonneg (pow_nonneg hb.le _)]]
    have T := mul_le_mul hb3 hS₂ (abs_nonneg _) (by norm_num)
    have U := mul_le_mul T hv1 (abs_nonneg _) (by positivity : 0≤8*m)
    exact (mul_le_mul U hα (abs_nonneg _) (by positivity)).trans (by nlinarith)
  · change |b^3*(s₂*(b*v)^2+s₁)|≤_
    rw [abs_mul,abs_of_nonneg (pow_nonneg hb.le _)]
    have T : |s₂*(b*v)^2+s₁| ≤ m*(4*(1+v^2))+m := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (sq_nonneg (b*v))]
      exact add_le_add (mul_le_mul hS₂ hv2 (sq_nonneg _) hm) hS₁
    exact (mul_le_mul hb3 T (abs_nonneg _) (by norm_num)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hp1 hm])
end BGKEnergyOrbit
