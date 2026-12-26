import KleinGordonNonlinearPowerDifference

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

local infixl:75 " ⋆ " => wienerConvolution

theorem wiener_conv_sub_left (x y z : Wiener) : (x-y)⋆z=x⋆z-y⋆z := by
  change wienerConvolutionCLM (x-y) z = _
  rw [map_sub,ContinuousLinearMap.sub_apply]
  rfl

theorem wiener_conv_sub_right (x y z : Wiener) : x⋆(y-z)=x⋆y-x⋆z := by
  change wienerConvolutionCLM x (y-z) = _
  rw [map_sub]
  rfl

theorem wiener_cubic_exact_difference (v w : Wiener) :
    wienerPowerPositive v 3-wienerPowerPositive w 3=
      ((v⋆v)+(v⋆w)+(w⋆w))⋆(v-w) := by
  change v⋆(v⋆v)-w⋆(w⋆w)=_
  rw [wiener_conv_sub_right]
  simp only [wienerConvolution_add_left,wienerConvolution_assoc]
  rw [show v⋆(w⋆v)=v⋆(v⋆w) by rw [wienerConvolution_comm w v]]
  rw [show w⋆(w⋆v)=v⋆(w⋆w) by rw [wienerConvolution_comm w v,←wienerConvolution_assoc,wienerConvolution_comm w v,wienerConvolution_assoc]]
  abel

/-- The exact cubic difference after subtracting the central linearization
at a common leading state. Bound uses only weighted Wiener errors. -/
theorem wiener_cubic_difference_linearization (v w a : Wiener) (r ε : ℝ)
    (hr : 0≤r) (hε : 0≤ε) (hv : ‖v‖≤r) (hw : ‖w‖≤r) (ha : ‖a‖≤r)
    (hva : ‖v-a‖≤ε) (hwa : ‖w-a‖≤ε) :
    ‖(1/3:ℂ) • (wienerPowerPositive v 3-wienerPowerPositive w 3)-
      (a⋆a)⋆(v-w)‖≤2*r*ε*‖v-w‖ := by
  let Q := (v⋆v)+(v⋆w)+(w⋆w)-(3:ℂ) • (a⋆a)
  have hQ : Q=(v-a)⋆v+a⋆(v-a)+(v-a)⋆w+a⋆(w-a)+(w-a)⋆w+a⋆(w-a) := by
    unfold Q
    simp only [wiener_conv_sub_left,wiener_conv_sub_right]
    module
  have hQb : ‖Q‖≤6*r*ε := by
    rw [hQ]
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (wienerConvolution_norm_le _ _)
          (wienerConvolution_norm_le _ _))) (wienerConvolution_norm_le _ _)))
        (wienerConvolution_norm_le _ _))) (wienerConvolution_norm_le _ _)))
      (wienerConvolution_norm_le _ _))).trans ?_
    have h1 := mul_le_mul hva hv (norm_nonneg _) hε
    have h2 := mul_le_mul ha hva (norm_nonneg _) hr
    have h3 := mul_le_mul hva hw (norm_nonneg _) hε
    have h4 := mul_le_mul ha hwa (norm_nonneg _) hr
    have h5 := mul_le_mul hwa hw (norm_nonneg _) hε
    nlinarith
  have he : (1/3:ℂ) • (wienerPowerPositive v 3-wienerPowerPositive w 3)-
      (a⋆a)⋆(v-w)=(1/3:ℂ) • (Q⋆(v-w)) := by
    rw [wiener_cubic_exact_difference]
    unfold Q
    rw [wiener_conv_sub_left,wienerConvolution_smul_left,smul_sub,smul_smul]
    norm_num
  rw [he,norm_smul]
  have hn : ‖(1/3:ℂ)‖=1/3 := by norm_num [norm_div]
  rw [hn]
  refine (mul_le_mul_of_nonneg_left (wienerConvolution_norm_le _ _) (by norm_num)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQb (norm_nonneg _)) (by norm_num)).trans_eq ?_
  ring

end KGActual
#print axioms KGActual.wiener_cubic_difference_linearization
