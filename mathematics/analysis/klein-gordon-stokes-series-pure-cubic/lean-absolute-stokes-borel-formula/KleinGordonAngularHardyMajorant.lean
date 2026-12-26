import KleinGordonTwoPoleDerivative

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
set_option maxHeartbeats 1700000

noncomputable def anglePowers (t : ℝ) : ℝ :=
  |t|^(-(1/4):ℝ)+|t-Real.pi|^(-(1/4):ℝ)+|t-2*Real.pi|^(-(1/4):ℝ)

theorem anglePowers_nonnegative (t : ℝ) : 0≤anglePowers t := by
  unfold anglePowers
  positivity

theorem sine_distance_quarter (t : ℝ) (ht : t∈Icc 0 (2*Real.pi))
    (h0 : t≠0) (h1 : t≠Real.pi) (h2 : t≠2*Real.pi) :
    ∃ a : ℝ, (a=0 ∨ a=Real.pi ∨ a=2*Real.pi) ∧ 0 < |t-a| ∧
       (2/Real.pi)*|t-a|≤ |Real.sin t| := by
  by_cases ha : t≤Real.pi/2
  · refine ⟨0,Or.inl rfl,?_,?_⟩
    · simpa only [sub_zero,abs_of_nonneg ht.1] using lt_of_le_of_ne ht.1 h0.symm
    · rw [sub_zero,abs_of_nonneg ht.1]
      exact (Real.mul_le_sin ht.1 ha).trans (le_abs_self _)
  · by_cases hb : t≤Real.pi
    · have hp : 0<Real.pi-t := sub_pos.mpr (lt_of_le_of_ne hb h1)
      refine ⟨Real.pi,Or.inr (Or.inl rfl),abs_pos.mpr (sub_ne_zero.mpr h1),?_⟩
      rw [abs_of_nonpos (by linarith : t-Real.pi≤0),neg_sub]
      calc
        _ ≤ Real.sin (Real.pi-t) := Real.mul_le_sin hp.le (by linarith)
        _ ≤ _ := by rw [Real.sin_pi_sub];exact le_abs_self _
    · by_cases hc : t≤3*Real.pi/2
      · have hp : 0<t-Real.pi := sub_pos.mpr (lt_of_not_ge hb)
        refine ⟨Real.pi,Or.inr (Or.inl rfl),abs_pos.mpr (sub_ne_zero.mpr h1),?_⟩
        rw [abs_of_pos hp]
        calc
          _ ≤ Real.sin (t-Real.pi) := Real.mul_le_sin hp.le (by linarith)
          _ ≤ _ := by rw [Real.sin_sub_pi];exact neg_le_abs _
      · have hp : 0<2*Real.pi-t := sub_pos.mpr (lt_of_le_of_ne ht.2 h2)
        refine ⟨2*Real.pi,Or.inr (Or.inr rfl),abs_pos.mpr (sub_ne_zero.mpr h2),?_⟩
        rw [abs_of_nonpos (by linarith : t-2*Real.pi≤0),neg_sub]
        calc
          _ ≤ Real.sin (2*Real.pi-t) := Real.mul_le_sin hp.le (by linarith)
          _ ≤ _ := by rw [Real.sin_two_pi_sub];exact neg_le_abs _

theorem log_sine_quarter_bound (t : ℝ) (ht : t∈Icc 0 (2*Real.pi))
    (h0 : t≠0) (h1 : t≠Real.pi) (h2 : t≠2*Real.pi) :
    0 < |Real.sin t| ∧ |Real.log (|Real.sin t|)|≤4*((2/Real.pi)^(-(1/4):ℝ))*anglePowers t := by
  obtain ⟨a,ha,hp,hle⟩ := sine_distance_quarter t ht h0 h1 h2
  have hc : 0<2/Real.pi := by positivity
  have hs : 0 < |Real.sin t| := (mul_pos hc hp).trans_le hle
  have hs1 : |Real.sin t|≤1 := abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  have hlog : Real.log |Real.sin t|≤0 := Real.log_nonpos hs.le hs1
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs (-(1/4):ℝ))
  rw [Real.log_rpow hs] at h
  have h1' : |Real.log (|Real.sin t|)|≤4*(|Real.sin t|^(-(1/4):ℝ)) := by
    rw [abs_of_nonpos hlog]
    linarith
  have h2' := Real.rpow_le_rpow_of_nonpos (mul_pos hc hp) hle (by norm_num : (-(1/4):ℝ)≤0)
  rw [Real.mul_rpow hc.le hp.le] at h2'
  have h3 : |t-a|^(-(1/4):ℝ)≤anglePowers t := by
    unfold anglePowers
    rcases ha with rfl|rfl|rfl
    · rw [sub_zero];linarith [Real.rpow_nonneg (abs_nonneg (t-Real.pi)) (-(1/4):ℝ),
        Real.rpow_nonneg (abs_nonneg (t-2*Real.pi)) (-(1/4):ℝ)]
    · linarith [Real.rpow_nonneg (abs_nonneg t) (-(1/4):ℝ),Real.rpow_nonneg (abs_nonneg (t-2*Real.pi)) (-(1/4):ℝ)]
    · linarith [Real.rpow_nonneg (abs_nonneg t) (-(1/4):ℝ),Real.rpow_nonneg (abs_nonneg (t-Real.pi)) (-(1/4):ℝ)]
  refine ⟨hs,h1'.trans ?_⟩
  calc
    _ ≤ 4*((2/Real.pi)^(-(1/4):ℝ)*|t-a|^(-(1/4):ℝ)) := mul_le_mul_of_nonneg_left h2' (by norm_num)
    _ = 4*((2/Real.pi)^(-(1/4):ℝ))*|t-a|^(-(1/4):ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

theorem abs_rpow_shift_integrable (a : ℝ) (ha : a∈Icc 0 (2*Real.pi)) :
    IntervalIntegrable (fun t : ℝ=>|t-a|^(-(1/2):ℝ)) volume 0 (2*Real.pi) := by
  have h1 := intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=a) (r:=(-(1/2):ℝ)) (by norm_num)
  have h2 := intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=2*Real.pi-a) (r:=(-(1/2):ℝ)) (by norm_num)
  have h1' := (IntervalIntegrable.iff_comp_neg (f:=fun t:ℝ=>t^(-(1/2):ℝ)) (a:=0) (b:=a) (by finiteness)).1 h1
  have hL := h1'.symm.comp_sub_right a
  have hR := h2.comp_sub_right a
  have hl : IntervalIntegrable (fun t:ℝ=>|t-a|^(-(1/2):ℝ)) volume 0 a := by
    apply IntervalIntegrable.congr _ (show IntervalIntegrable (fun t:ℝ=>(-(t-a))^(-(1/2):ℝ)) volume 0 a by simpa using hL)
    intro t ht
    rw [uIoc_of_le ha.1] at ht
    dsimp
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
  have hr : IntervalIntegrable (fun t:ℝ=>|t-a|^(-(1/2):ℝ)) volume a (2*Real.pi) := by
    apply IntervalIntegrable.congr _ (show IntervalIntegrable (fun t:ℝ=>(t-a)^(-(1/2):ℝ)) volume a (2*Real.pi) by simpa using hR)
    intro t ht
    rw [uIoc_of_le ha.2] at ht
    dsimp
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
  exact hl.trans hr

theorem anglePowers_majorant_integrable (A B : ℝ) :
    IntervalIntegrable (fun t=>(A+B*anglePowers t)^2) volume 0 (2*Real.pi) := by
  have h1 := abs_rpow_shift_integrable 0 ⟨le_rfl,by positivity⟩
  have h2 := abs_rpow_shift_integrable Real.pi ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  have h3 := abs_rpow_shift_integrable (2*Real.pi) ⟨by positivity,le_rfl⟩
  have hi : IntervalIntegrable (fun t : ℝ=>4*A^2+4*B^2*(|t|^(-(1/2):ℝ)+|t-Real.pi|^(-(1/2):ℝ)+|t-2*Real.pi|^(-(1/2):ℝ))) volume 0 (2*Real.pi) := by
    exact (intervalIntegral.intervalIntegrable_const).add (((by simpa only [sub_zero] using h1 : IntervalIntegrable (fun t:ℝ=>|t|^(-(1/2):ℝ)) volume 0 _).add h2 |>.add h3).const_mul _)
  apply hi.mono_fun
  · apply Measurable.aestronglyMeasurable
    unfold anglePowers
    fun_prop
  · filter_upwards with t
    change ‖(A+B*anglePowers t)^2‖ ≤ ‖4*A^2+4*B^2*(|t|^(-(1/2):ℝ)+|t-Real.pi|^(-(1/2):ℝ)+|t-2*Real.pi|^(-(1/2):ℝ))‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have hn (u:ℝ) : (|u|^(-(1/4):ℝ))^2=|u|^(-(1/2):ℝ) := by
      rw [← Real.rpow_natCast,←Real.rpow_mul (abs_nonneg u)]
      norm_num
    rw [←hn t,←hn (t-Real.pi),←hn (t-2*Real.pi)]
    have hh : (A+B*anglePowers t)^2 ≤ 4*A^2+4*B^2*((|t|^(-(1/4):ℝ))^2+(|t-Real.pi|^(-(1/4):ℝ))^2+(|t-2*Real.pi|^(-(1/4):ℝ))^2) := by
      unfold anglePowers
      nlinarith [sq_nonneg (A-B*|t|^(-(1/4):ℝ)),sq_nonneg (A-B*|t-Real.pi|^(-(1/4):ℝ)),sq_nonneg (A-B*|t-2*Real.pi|^(-(1/4):ℝ)),
        sq_nonneg (B*|t|^(-(1/4):ℝ)-B*|t-Real.pi|^(-(1/4):ℝ)),sq_nonneg (B*|t|^(-(1/4):ℝ)-B*|t-2*Real.pi|^(-(1/4):ℝ)),
        sq_nonneg (B*|t-Real.pi|^(-(1/4):ℝ)-B*|t-2*Real.pi|^(-(1/4):ℝ))]
    exact hh.trans (le_abs_self _)

end KGActual
#print axioms KGActual.log_sine_quarter_bound
#print axioms KGActual.anglePowers_majorant_integrable
