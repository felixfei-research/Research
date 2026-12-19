import BBMCriticalAngular
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace BBMConvergent

theorem actual_wall_terminal_bounded {L g : ℝ→ℝ} {p a A X b P : ℝ}
    (H : PotterControl L X b P) (hp : 1<p) (ha : a*(p-1)=1/2)
    (hg : Continuous g)
    (hWall : ∀ᶠ s in atTop,g s=criticalWall L p a A s) :
    ∃ U : ℝ,∀ n : ℕ, 1<n → (n:ℝ)^(-(3/2:ℝ))*Real.exp ((p-1)*g n) ≤ U := by
  let r := (p-1)/p
  let k := 3*b/2
  let D := P*L X/(X^k)
  let F := fun s : ℝ => s^(-(3/2:ℝ))*Real.exp ((p-1)*g s)
  have hr : 0≤r := div_nonneg (by linarith) (by linarith)
  have hD : 0<D := div_pos (mul_pos (zero_lt_one.trans_le H.constant) (H.positive _ le_rfl))
    (Real.rpow_pos_of_pos H.threshold _)
  have hy : Tendsto (fun s : ℝ=>Real.log (Real.exp 1+s)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have ho := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k*r) 1 zero_lt_one
  have hehe : ∀ᶠ s : ℝ in atTop,
      (Real.log (Real.exp 1+s))^(k*r)*Real.exp (-(Real.log (Real.exp 1+s)))<1 := by
    simpa only [neg_mul,one_mul] using ((ho.comp hy).eventually_lt_const (by norm_num : (0:ℝ)<1))
  have near : ∀ᶠ s in atTop, F s ≤ 2*Real.exp ((p-1)*A)*Real.sqrt 2*D^r := by
    filter_upwards [hWall, hehe,hy.eventually (eventually_ge_atTop X),
      eventually_ge_atTop (1:ℝ),eventually_ge_atTop (Real.exp 1)] with s hs hpoly hy' hs1 hs2
    let y := Real.log (Real.exp 1+s)
    have hs0 : 0<s := by linarith
    have hy0 : 0<y := H.threshold.trans_le hy'
    have hyX : X≤y := hy'
    have hyL : 0<L y := H.positive _ hyX
    have hz : 1≤y/X := (le_div_iff₀ H.threshold).2 (by simpa using hyX)
    have hup := H.ratio y hyX X le_rfl
    have hpw : (y/X)^(b/2)≤(y/X)^k :=
      Real.rpow_le_rpow_of_exponent_le hz (by dsimp [k]; linarith [H.exponent])
    rw [max_eq_right hpw,Real.div_rpow hy0.le H.threshold.le] at hup
    have hL : L y≤D*y^k := by
      convert (div_le_iff₀ (H.positive _ le_rfl)).1 hup using 1
      dsimp [D]
      ring
    have hLp : (L y)^r≤D^r*y^(k*r) := by
      rw [Real.rpow_mul hy0.le,← Real.mul_rpow hD.le (Real.rpow_nonneg hy0.le _)]
      exact Real.rpow_le_rpow hyL.le hL hr
    have hsqrt : (1+s)^(1/2:ℝ)≤Real.sqrt 2*s^(1/2:ℝ) := by
      rw [Real.sqrt_eq_rpow,← Real.mul_rpow (by norm_num : (0:ℝ)≤2) hs0.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have hneg : s⁻¹≤2*Real.exp (-y) := by
      dsimp [y]
      rw [Real.exp_neg,Real.exp_log (add_pos (Real.exp_pos _) hs0),← div_eq_mul_inv]
      rw [inv_eq_one_div,div_le_div_iff₀ hs0 (add_pos (Real.exp_pos _) hs0)]
      linarith
    have hx := criticalWall_exponential (A:=A) hs1 hp ha hyL
    have hpow : s^(-(3/2:ℝ))*s^(1/2:ℝ)=s⁻¹ := by
      rw [← Real.rpow_add hs0,show -(3/2:ℝ)+1/2= -1 by norm_num,Real.rpow_neg_one]
    change s^(-(3/2:ℝ))*Real.exp ((p-1)*g s) ≤ _
    rw [hs,hx]
    calc
      _ ≤ s^(-(3/2:ℝ))*(Real.exp ((p-1)*A)*(Real.sqrt 2*s^(1/2:ℝ))*(D^r*y^(k*r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (Real.exp_pos _).le)
          hLp (Real.rpow_nonneg hyL.le _) (by positivity)) (Real.rpow_nonneg hs0.le _)
      _ = (Real.exp ((p-1)*A)*Real.sqrt 2*D^r*y^(k*r))*s⁻¹ := by rw [← hpow]; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hneg
          (show 0≤Real.exp ((p-1)*A)*Real.sqrt 2*D^r*y^(k*r) by positivity)
        have h' := mul_le_mul_of_nonneg_left hpoly.le
          (show 0≤2*Real.exp ((p-1)*A)*Real.sqrt 2*D^r by positivity)
        nlinarith only [h,h']
  obtain ⟨S,hS⟩ := eventually_atTop.1 near
  have hc : ContinuousOn F (Icc (1:ℝ) S) := by
    intro s hs
    have hs0 : 0<s := zero_lt_one.trans_le hs.1
    exact ((Real.continuousAt_rpow_const s _ (Or.inl hs0.ne')).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hg.continuousAt))).continuousWithinAt
  obtain ⟨U,hU⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max U (2*Real.exp ((p-1)*A)*Real.sqrt 2*D^r), ?_⟩
  intro n hn
  by_cases hn' : (n:ℝ)≤S
  · exact (hU (mem_image_of_mem F ⟨by exact_mod_cast hn.le, hn'⟩)).trans (le_max_left _ _)
  · exact (hS _ (le_of_not_ge hn')).trans (le_max_right _ _)


theorem actual_chosen_wall_threshold {L g : ℝ→ℝ} {p a A X d Y₀ : ℝ}
    (ha : 0<a) (hd : 0<d)
    (hWall : ∀ᶠ s in atTop,g s=criticalWall L p a A s)
    (hRatio : Tendsto (fun s : ℝ=>g s/Real.log s) atTop (𝓝 a))
    (hg : Continuous g) (hg₀ : ∀ s≥0,0≤g s) :
    ∃ Y G₀ D₁ D₂ : ℝ,
      0≤Y ∧ Y₀≤Y ∧ 0≤G₀ ∧ 1≤D₁ ∧ 1≤D₂ ∧
      (∀ s∈Icc 0 (Real.exp Y),g s≤G₀) ∧
      (∀ s>Real.exp Y,g s=criticalWall L p a A s ∧
        2≤d*g s ∧ X≤Real.log s ∧ X≤Real.log (Real.exp 1+s) ∧ X≤g s ∧
        Real.log (Real.exp 1+s)≤D₁*Real.log s ∧ Real.log s≤D₂*g s) := by
  have hn : ∀ᶠ s : ℝ in atTop, a/2≤g s/Real.log s :=
    (hRatio.eventually_const_lt (show a/2<a by linarith)).mono (fun _ h=>h.le)
  obtain ⟨S,hS⟩ := eventually_atTop.1 (hn.and hWall)
  let Y := max 0 (max Y₀ (max (Real.log (max S (Real.exp 1))) (max X (max (2*(2/d)/a) (2*X/a)))))
  have hY0 : 0≤Y := le_max_left _ _
  have hY₀ : Y₀≤Y := (le_max_left _ _).trans (le_max_right _ _)
  have hY₁ : Real.log (max S (Real.exp 1))≤Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hYX : X≤Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hYd : 2*(2/d)/a≤Y := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hYa : 2*X/a≤Y := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  obtain ⟨G₀,hG₀⟩ := isCompact_Icc.bddAbove_image (f:=g) (K:=Icc 0 (Real.exp Y)) hg.continuousOn
  let D₂ := max 1 (2/a)
  refine ⟨Y,max G₀ 0,2,D₂,hY0,hY₀,le_max_right _ _,by norm_num,le_max_left _ _,?_,?_⟩
  · exact fun s hs => (hG₀ (mem_image_of_mem g hs)).trans (le_max_left _ _)
  · intro s hs
    have hSe : max S (Real.exp 1)≤Real.exp Y := by
      rw [← Real.exp_log ((Real.exp_pos 1).trans_le (le_max_right S _))]
      exact Real.exp_le_exp.2 hY₁
    have hSs : S<s := (le_max_left _ _).trans_lt (hSe.trans_lt hs)
    have hsE : Real.exp 1≤s := (le_max_right _ _).trans (hSe.trans hs.le)
    have hs0 : 0<s := (Real.exp_pos _).trans_le hsE
    have hlog : Y≤Real.log s := by rw [← Real.log_exp Y]; exact Real.log_le_log (Real.exp_pos _) hs.le
    have hlog1 : 1≤Real.log s := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hsE
    have hlog0 : 0<Real.log s := zero_lt_one.trans_le hlog1
    have h1 := (le_div_iff₀ hlog0).1 (hS s hSs.le).1
    have hYl : X≤Real.log (Real.exp 1+s) :=
      (hYX.trans hlog).trans (Real.log_le_log hs0 (by linarith [Real.exp_pos 1]))
    have hdiv : 2/d≤g s := by
      have h := (div_le_iff₀ ha).1 (hYd.trans hlog)
      nlinarith only [h,h1]
    have hXg : X≤g s := by
      have h := (div_le_iff₀ ha).1 (hYa.trans hlog)
      nlinarith only [h,h1]
    have hcmp := Real.log_le_log (by linarith [Real.exp_pos 1]) (show Real.exp 1+s≤Real.exp 1*s from by
      have h2 : 2≤Real.exp 1 := by linarith [Real.add_one_le_exp (x:=1)]
      nlinarith only [h2,mul_nonneg (show 0≤Real.exp 1-1 by linarith) (show 0≤s-2 by linarith)])
    rw [Real.log_mul (Real.exp_ne_zero _) hs0.ne',Real.log_exp] at hcmp
    refine ⟨(hS s hSs.le).2,?_,hYX.trans hlog,hYl,hXg,by linarith,?_⟩
    · exact (div_le_iff₀ hd).1 hdiv |>.trans_eq (by ring)
    · have h1' : Real.log s≤(2/a)*g s := by
        rw [div_mul_eq_mul_div,le_div_iff₀ ha]
        linarith only [h1]
      exact h1'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg₀ _ hs0.le))

end BBMConvergent
