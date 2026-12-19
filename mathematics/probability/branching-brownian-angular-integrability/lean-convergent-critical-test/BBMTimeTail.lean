import BBMOrliczGrowth
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace BBMConvergent

noncomputable def logCriterion (L : ℝ→ℝ) (p y : ℝ) :=
  ENNReal.ofReal ((L y)^(-1/p))

theorem actual_log_time_substitution {L : ℝ→ℝ} {p Y : ℝ} :
    (∫⁻ s in Ioi (Real.exp Y), ENNReal.ofReal (s⁻¹*(L (Real.log s))^(-1/p))) =
    ∫⁻ y in Ioi Y, logCriterion L p y := by
  have he : Real.exp '' Ioi Y = Ioi (Real.exp Y) := by
    ext s; constructor
    · rintro ⟨y,hy,rfl⟩
      exact Real.exp_lt_exp.2 hy
    · intro hs
      have hs0 : 0<s := (Real.exp_pos _).trans hs
      refine ⟨Real.log s, ?_, Real.exp_log hs0⟩
      exact Real.exp_lt_exp.1 (by rwa [Real.exp_log hs0])
  rw [← he, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt) (fun x _ y _ h => Real.exp_injective h)]
  apply lintegral_congr
  intro y
  rw [abs_of_pos (Real.exp_pos _),← ENNReal.ofReal_mul (Real.exp_pos _).le]
  unfold logCriterion
  congr 1
  rw [Real.log_exp,← mul_assoc,mul_inv_cancel₀ (Real.exp_ne_zero _),one_mul]

theorem bounded_ratio_from_Potter {L : ℝ→ℝ} {X b P x y D : ℝ}
    (H : PotterControl L X b P) (hx : X≤x) (hy : X≤y) (hD : 1≤D)
    (hxy : x≤D*y) : L x ≤ (P*D^(3*b/2))*L y := by
  have hy0 := H.threshold.trans_le hy
  have hx0 := H.threshold.trans_le hx
  have hr : x/y≤D := (div_le_iff₀ hy0).2 hxy
  have h1 : (x/y)^(b/2)≤D^(3*b/2) := (Real.rpow_le_rpow (div_pos hx0 hy0).le hr
    (by linarith [H.exponent])).trans (Real.rpow_le_rpow_of_exponent_le hD (by linarith [H.exponent]))
  have h2 : (x/y)^(3*b/2)≤D^(3*b/2) := Real.rpow_le_rpow (div_pos hx0 hy0).le hr (by linarith [H.exponent])
  exact (div_le_iff₀ (H.positive _ hy)).1
    ((H.ratio _ hx _ hy).trans (mul_le_mul_of_nonneg_left (max_le h1 h2) (zero_le_one.trans H.constant)))

noncomputable def criticalWall (L : ℝ→ℝ) (p a A s : ℝ) :=
  A+a*Real.log (1+s)+(1/p)*Real.log (L (Real.log (Real.exp 1+s)))

theorem criticalWall_exponential {L : ℝ→ℝ} {p a A s : ℝ} (hs : 1≤s)
    (hp : 1<p) (ha : a*(p-1)=1/2) (hL : 0<L (Real.log (Real.exp 1+s))) :
    Real.exp ((p-1)*criticalWall L p a A s)=
      Real.exp ((p-1)*A)*(1+s)^(1/2:ℝ)*(L (Real.log (Real.exp 1+s)))^((p-1)/p) := by
  unfold criticalWall
  rw [show (p-1)*(A+a*Real.log (1+s)+1/p*Real.log (L (Real.log (Real.exp 1+s)))) =
    (p-1)*A+Real.log (1+s)*(a*(p-1))+Real.log (L (Real.log (Real.exp 1+s)))*((p-1)/p) by ring]
  rw [ha,Real.exp_add,Real.exp_add,← Real.rpow_def_of_pos (by linarith : 0<1+s), ← Real.rpow_def_of_pos hL]

theorem criticalWall_density_bound {L : ℝ→ℝ} {Yg Yl X b P d p a A s D₁ D₂ : ℝ}
    (H : PotterControl L X b P) (hp : 1<p) (ha : a*(p-1)=1/2)
    (hs : 1≤s) (hg : Yg=criticalWall L p a A s) (hl : Yl=Real.log (Real.exp 1+s))
    (hd : 0<d) (hdX : d*X≤1) (h₂ : 2≤d*Yg)
    (hlog : X≤Real.log s) (hYl : X≤Yl) (hYg : X≤Yg)
    (hD₁ : 1≤D₁) (hD₂ : 1≤D₂) (h₁ : Yl≤D₁*Real.log s) (h₂' : Real.log s≤D₂*Yg) :
    exponentWeight (fun _=>Yg) (p-1) s * laplaceKernel L d Yg ≤
      (ENNReal.ofReal (Real.exp ((p-1)*A)*Real.sqrt 2*(P*D₁^(3*b/2))^((p-1)/p)*(P*D₂^(3*b/2)))*
        (ENNReal.ofReal P*potterEnvelope b)) *
      ENNReal.ofReal (s⁻¹*(L (Real.log s))^(-1/p)) := by
  let L₀ := L (Real.log s)
  let c₁ := P*D₁^(3*b/2)
  let c₂ := P*D₂^(3*b/2)
  let G := ENNReal.ofReal P*potterEnvelope b
  have hs0 : 0<s := by linarith
  have hL₀ : 0<L₀ := H.positive _ hlog
  have hLg : 0<L Yg := H.positive _ hYg
  have hLl : 0<L Yl := H.positive _ hYl
  have hc₁ : 0≤c₁ := mul_nonneg (zero_le_one.trans H.constant) (Real.rpow_nonneg (zero_le_one.trans hD₁) _)
  have hc₂ : 0≤c₂ := mul_nonneg (zero_le_one.trans H.constant) (Real.rpow_nonneg (zero_le_one.trans hD₂) _)
  have hR₁ : L Yl≤c₁*L₀ := bounded_ratio_from_Potter H hYl hlog hD₁ h₁
  have hR₂ : L₀≤c₂*L Yg := bounded_ratio_from_Potter H hlog hYg hD₂ h₂'
  have hKP : ENNReal.ofReal (L Yg)*laplaceKernel L d Yg ≤ G :=
    (potter_laplace_two_sided H hd hdX hYg h₂).2
  have hK2 : ENNReal.ofReal L₀*laplaceKernel L d Yg ≤ ENNReal.ofReal c₂*G := by
    calc
      _ ≤ ENNReal.ofReal (c₂*L Yg)*laplaceKernel L d Yg :=
        mul_le_mul_right' (ENNReal.ofReal_le_ofReal hR₂) _
      _ = ENNReal.ofReal c₂*(ENNReal.ofReal (L Yg)*laplaceKernel L d Yg) := by
        rw [ENNReal.ofReal_mul hc₂,mul_assoc]
      _ ≤ _ := mul_le_mul_left' hKP _
  have hpow : L Yl^((p-1)/p)≤c₁^((p-1)/p)*L₀^((p-1)/p) := by
    rw [← Real.mul_rpow hc₁ hL₀.le]
    exact Real.rpow_le_rpow hLl.le hR₁ (div_nonneg (by linarith) (by linarith))
  have hsqrt : (1+s)^(1/2:ℝ)≤Real.sqrt 2*s^(1/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.mul_rpow (by norm_num : (0:ℝ)≤2) hs0.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have htime : s^(-(3/2:ℝ))*s^(1/2:ℝ)=s⁻¹ := by
    rw [← Real.rpow_add hs0,show -(3/2:ℝ)+1/2= -1 by norm_num,Real.rpow_neg_one]
  have hscale : L₀^(-1/p)*L₀=L₀^((p-1)/p) := by
    nth_rw 2 [← Real.rpow_one L₀]
    rw [← Real.rpow_add hL₀]
    congr 1
    field_simp
    ring
  have hexp := criticalWall_exponential (A := A) hs hp ha (hl ▸ hLl)
  rw [← hg,← hl] at hexp
  let C := Real.exp ((p-1)*A)*Real.sqrt 2*c₁^((p-1)/p)
  have hC : 0≤C := mul_nonneg (by positivity) (Real.rpow_nonneg hc₁ _)
  have hw : exponentWeight (fun _=>Yg) (p-1) s ≤
      ENNReal.ofReal C * ENNReal.ofReal (s⁻¹*L₀^(-1/p)) * ENNReal.ofReal L₀ := by
    unfold exponentWeight
    simp only
    rw [hexp,← ENNReal.ofReal_mul hC,
      ← ENNReal.ofReal_mul (mul_nonneg hC (mul_nonneg (inv_nonneg.2 hs0.le) (Real.rpow_nonneg hL₀.le _)))]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc C, mul_assoc s⁻¹, hscale, ← htime]
    have hh := mul_le_mul hsqrt hpow (Real.rpow_nonneg hLl.le _) (by positivity : 0≤Real.sqrt 2*s^(1/2:ℝ))
    have hm := mul_le_mul_of_nonneg_left hh (show 0≤s^(-(3/2:ℝ))*Real.exp ((p-1)*A) by exact mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.exp_pos _).le)
    convert hm using 1 <;> dsimp [C] <;> ring
  refine (mul_le_mul_right' hw _).trans ?_
  rw [mul_assoc (ENNReal.ofReal C * ENNReal.ofReal (s⁻¹*L₀^(-1/p)))]
  refine (mul_le_mul_left' hK2 _).trans_eq ?_
  rw [ENNReal.ofReal_mul hC]
  dsimp [G,L₀,c₂]
  ac_rfl

end BBMConvergent
