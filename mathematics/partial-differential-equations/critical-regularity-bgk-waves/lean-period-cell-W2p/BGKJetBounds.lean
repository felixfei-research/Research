import BGKActualJets

noncomputable section
namespace BGKEnergyOrbit
open Filter Set MeasureTheory
open scoped Topology SchwartzMap

theorem schwartz_fourth_iterated (g : 𝓢(ℝ,ℝ)) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, ‖iteratedDeriv n g x‖ ≤ C/(1+x^2)^2 := by
  let C := SchwartzMap.seminorm ℝ 0 n g + 2*SchwartzMap.seminorm ℝ 2 n g +
    SchwartzMap.seminorm ℝ 4 n g
  refine ⟨C,by dsimp [C]; positivity,fun x => ?_⟩
  have H0 := SchwartzMap.le_seminorm' ℝ 0 n g x
  have H2 := SchwartzMap.le_seminorm' ℝ 2 n g x
  have H4 := SchwartzMap.le_seminorm' ℝ 4 n g x
  simp only [Real.norm_eq_abs, sq_abs, show |x|^4=x^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]] at H2 H4
  simp only [pow_zero,one_mul,Real.norm_eq_abs] at H0 ⊢
  apply (le_div_iff₀ (by positivity : (0:ℝ)<(1+x^2)^2)).mpr
  dsimp [C]
  nlinarith

theorem actual_Jets_bound (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) :
    ∃ C≥0, ∀ y v : ℝ, |y|≤1 →
      ‖signedBranchD g y v‖ + ‖signedBranchDD g y v‖ ≤ C/(1+v^2)^2 := by
  obtain ⟨C₁,hC₁,hB₁⟩ := schwartz_fourth_iterated g 1
  obtain ⟨C₂,hC₂,hB₂⟩ := schwartz_fourth_iterated g 2
  let M := C₁/q+C₂/q^2+C₁/q^3
  have hM : 0≤M := by dsimp [M]; positivity
  refine ⟨9*M,by positivity,?_⟩
  intro y v hy
  let s : ℝ := if v<0 then -1 else 1
  let z := v^2/2-y
  let w := s*Real.sqrt (2*z)
  have hs : |s|=1 := by dsimp [s]; split_ifs <;> norm_num
  by_cases hz : z<q^2/2
  · change ‖branchD g s z‖+‖branchDD g s z‖ ≤ _
    obtain ⟨A,B⟩ := branchD_vanish_near_plateau hq hf hs hz
    rw [A,B,norm_zero,add_zero]
    positivity
  have hpos : 0<z := (by positivity : 0<q^2/2).trans_le (le_of_not_gt hz)
  let r := Real.sqrt (2*z)
  have hqR : q≤r := (Real.le_sqrt (by positivity) (by linarith)).2 (by linarith)
  have hr : 0<r := hq.trans_le hqR
  have hs2 : s^2=1 := by rw [←sq_abs,hs]; norm_num
  have hr2 : r^2=2*z := Real.sq_sqrt (by positivity)
  have hd1 : ‖deriv g w‖ ≤ C₁/(1+w^2)^2 := by simpa using hB₁ w
  have hd2 : ‖deriv (deriv g) w‖ ≤ C₂/(1+w^2)^2 := by
    simpa [iteratedDeriv_succ] using hB₂ w
  have T : 1+v^2 ≤ 3*(1+w^2) := by
    have X := energy_weight_transfer (v:=v) (by norm_num : (0:ℝ)≤1) hy hs
    norm_num [w,z] at X ⊢ <;> exact X
  have T2 : (1+v^2)^2 ≤ 9*(1+w^2)^2 := by
    rw [←show (3:ℝ)^2=9 by norm_num,←mul_pow]
    gcongr
  have pi (C : ℝ) (hC : 0≤C) (n : ℕ) :
      C/(1+w^2)^2/(r^n) ≤ (C/q^n)/(1+w^2)^2 := by
    rw [div_div,div_div,mul_comm (q^n)]
    apply div_le_div_of_nonneg_left hC (by positivity)
    gcongr
  have H1 : ‖deriv g w * s / r‖ ≤ (C₁/q)/(1+w^2)^2 := by
    rw [norm_div,norm_mul,Real.norm_eq_abs s,hs,mul_one,Real.norm_of_nonneg hr.le]
    exact (div_le_div_of_nonneg_right hd1 hr.le).trans (by simpa using pi C₁ hC₁ 1)
  have H3 : ‖deriv g w * s / r^3‖ ≤ (C₁/q^3)/(1+w^2)^2 := by
    rw [norm_div,norm_mul,Real.norm_eq_abs s,hs,mul_one,Real.norm_of_nonneg (pow_nonneg hr.le _)]
    exact (div_le_div_of_nonneg_right hd1 (pow_nonneg hr.le _)).trans (pi C₁ hC₁ 3)
  have H2 : ‖deriv (deriv g) w*s^2/r^2‖ ≤ (C₂/q^2)/(1+w^2)^2 := by
    rw [hs2,mul_one,norm_div,Real.norm_of_nonneg (sq_nonneg r)]
    exact (div_le_div_of_nonneg_right hd2 (sq_nonneg r)).trans (pi C₂ hC₂ 2)
  have Hsum : ‖branchD g s z‖ + ‖branchDD g s z‖ ≤ M/(1+w^2)^2 := by
    simp only [branchD,branchDD,if_neg hpos.not_ge,←hr2]
    rw [Real.sqrt_sq_eq_abs,abs_of_pos hr]
    change ‖deriv g w*s/r‖ + ‖deriv (deriv g) w*s^2/r^2 - deriv g w*s/r^3‖ ≤ _
    exact (add_le_add H1 ((norm_sub_le _ _).trans (add_le_add H2 H3))).trans (by dsimp [M]; ring_nf; rfl)
  apply Hsum.trans
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith [mul_le_mul_of_nonneg_left T2 hM]
end BGKEnergyOrbit
