import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace LifshitzSingleSite
noncomputable def cdf (μ : Measure ℝ) (t : ℝ) : ℝ := μ.real (Iic t)
noncomputable def tilt (lam A t y : ℝ) : ℝ := Real.exp (-A*lam*(y/t))
noncomputable def laplace (μ : Measure ℝ) (lam A t : ℝ) : ℝ :=
  ∫ y, tilt lam A t y ∂μ
noncomputable def meshWeight (A lam δ : ℝ) (i : ℕ) : ℝ := Real.exp (-A*lam*((i:ℝ)*δ))
noncomputable def meshTerm (A lam t δ : ℝ) (i : ℕ) (y : ℝ) : ℝ :=
  (Iic (t * (((i:ℝ)+1)*δ))).indicator (fun _ => meshWeight A lam δ i) y

theorem cdf_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ cdf μ t := ENNReal.toReal_nonneg

theorem laplace_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hy : ∀ᵐ y ∂μ, 0 ≤ y)
    {A lam t : ℝ} (hA : 0≤A) (hlam : 0≤lam) (ht : 0<t) : Integrable (tilt lam A t) μ := by
  refine (integrable_const (1:ℝ)).mono' ?_ ?_
  · unfold tilt
    fun_prop
  · filter_upwards [hy] with y hy
    rw [Real.norm_eq_abs,tilt,abs_of_pos (Real.exp_pos _),← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by
      have : 0≤A*lam*(y/t) := by positivity
      linarith)

theorem laplace_lower (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hy : ∀ᵐ y ∂μ, 0 ≤ y)
    {A lam t : ℝ} (hA : 0≤A) (hlam : 0≤lam) (ht : 0<t) (b : ℝ) :
    Real.exp (-A*lam*b)*cdf μ (t*b) ≤ laplace μ lam A t := by
  unfold laplace cdf
  have HH : ∫ y, (Iic (t*b)).indicator (fun _ => Real.exp (-A*lam*b)) y ∂μ =
      Real.exp (-A*lam*b) * μ.real (Iic (t*b)) := by
    rw [integral_indicator_const _ measurableSet_Iic,smul_eq_mul,mul_comm]
  rw [← HH]
  apply integral_mono_ae ((integrable_const _).indicator measurableSet_Iic) (laplace_integrable μ hy hA hlam ht)
  apply Eventually.of_forall
  intro y
  by_cases hb : y ∈ Iic (t*b)
  · rw [indicator_of_mem hb,tilt]
    have hb' : y/t≤b := (div_le_iff₀ ht).mpr (by simpa [mul_comm] using hb)
    have hm := mul_le_mul_of_nonpos_left hb' (show -A*lam≤0 by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) hlam)
    exact Real.exp_le_exp.mpr hm
  · rw [indicator_of_notMem hb]
    exact (Real.exp_pos _).le

theorem mesh_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (A lam t δ : ℝ) (i : ℕ) :
    Integrable (meshTerm A lam t δ i) μ := (integrable_const _).indicator measurableSet_Iic

theorem mesh_sum_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (A lam t δ : ℝ) (N : ℕ) :
    Integrable (fun y => ∑ i ∈ Finset.range N, meshTerm A lam t δ i y) μ :=
  integrable_finset_sum _ (fun i _=>mesh_integrable μ A lam t δ i)

theorem mesh_upper (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hy : ∀ᵐ y ∂μ, 0 ≤ y)
    {A lam t δ : ℝ} (hA : 0≤A) (hlam : 0≤lam) (ht : 0<t) (hδ : 0<δ) (N : ℕ)
    (hμ : μ.real univ ≤ 1) :
    laplace μ lam A t ≤ meshWeight A lam δ N +
      ∑ i ∈ Finset.range N, meshWeight A lam δ i * cdf μ (t*(((i:ℝ)+1)*δ)) := by
  have hsum : ∫ y, meshWeight A lam δ N + ∑ i ∈ Finset.range N, meshTerm A lam t δ i y ∂μ =
      μ.real univ * meshWeight A lam δ N +
        ∑ i ∈ Finset.range N, meshWeight A lam δ i * cdf μ (t*(((i:ℝ)+1)*δ)) := by
    rw [integral_add (integrable_const _) (mesh_sum_integrable μ A lam t δ N),integral_const,smul_eq_mul,
      integral_finset_sum (Finset.range N) (fun i _=>mesh_integrable μ A lam t δ i)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (∫ y, (Iic (t*(((i:ℝ)+1)*δ))).indicator (fun _ => meshWeight A lam δ i) y ∂μ) =
      meshWeight A lam δ i * μ.real (Iic (t*(((i:ℝ)+1)*δ)))
    rw [integral_indicator_const _ measurableSet_Iic,smul_eq_mul,mul_comm]
  have hw : -A * lam ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) hlam
  have hdom : laplace μ lam A t ≤ ∫ y, meshWeight A lam δ N + ∑ i ∈ Finset.range N, meshTerm A lam t δ i y ∂μ := by
    unfold laplace
    apply integral_mono_ae (laplace_integrable μ hy hA hlam ht)
      ((integrable_const _).add (mesh_sum_integrable μ A lam t δ N))
    filter_upwards [hy] with y hy
    have hpos (i : ℕ) : 0≤meshTerm A lam t δ i y := by
      unfold meshTerm
      rw [Set.indicator_apply]
      split <;> simp [meshWeight,Real.exp_nonneg]
    by_cases hcut : (N:ℝ)*δ ≤ y/t
    · have hl : tilt lam A t y ≤ meshWeight A lam δ N := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hcut hw)
      exact hl.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>hpos i))
    · push_neg at hcut
      let k := ⌊(y/t)/δ⌋₊
      have hkn : k<N := by
        rw [Nat.floor_lt (by positivity)]
        exact (div_lt_iff₀ hδ).mpr hcut
      have hmem : k ∈ Finset.range N := Finset.mem_range.mpr hkn
      have hkl : (k:ℝ)*δ ≤ y/t :=
        (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity : 0≤(y/t)/δ))
      have hkr : y/t < ((k:ℝ)+1)*δ :=
        (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((y/t)/δ))
      have hmy : y ∈ Iic (t*(((k:ℝ)+1)*δ)) := by
        exact (show y ≤ _ from ((div_le_iff₀ ht).mp hkr.le).trans_eq (mul_comm _ _))
      have hl : tilt lam A t y ≤ meshTerm A lam t δ k y := by
        rw [meshTerm,indicator_of_mem hmy]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hkl hw)
      exact hl.trans ((Finset.single_le_sum (fun i _=>hpos i) hmem).trans
        (le_add_of_nonneg_left (Real.exp_nonneg _)))
  rw [hsum] at hdom
  exact hdom.trans (add_le_add_right (mul_le_of_le_one_left (Real.exp_nonneg _) hμ) _)

theorem scaled_rate {μ : Measure ℝ} {A : ℝ → ℝ} {al k : ℝ}
    (hF : Tendsto (fun t => -Real.log (cdf μ t)/A t) (𝓝[>] (0:ℝ)) (𝓝 k))
    (hRV : ∀ b > 0, Tendsto (fun t => A (t*b)/A t) (𝓝[>] (0:ℝ)) (𝓝 (b^(-al))))
    (hA : ∀ t>0, 0<A t) (b : ℝ) (hb : 0<b) :
    Tendsto (fun t => -Real.log (cdf μ (t*b))/A t) (𝓝[>] (0:ℝ)) (𝓝 (k*b^(-al))) := by
  have hII : Tendsto (fun t : ℝ => t*b) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun t : ℝ => t*b) := continuous_id.mul continuous_const
      simpa using (hc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos (show 0<t from ht) hb
  have ht := (hF.comp hII).mul (hRV b hb)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp := (hA (t*b) (mul_pos (show 0<t from ht) hb)).ne'
  dsimp [Function.comp_def]
  field_simp

noncomputable def rate (al k lam b : ℝ) : ℝ := lam*b + k*b^(-al)
noncomputable def criticalB (al k lam : ℝ) : ℝ := (al*k/lam)^(1/(al+1))
noncomputable def cost (al k lam : ℝ) : ℝ :=
  (1+al)*al^(-(al/(1+al)))*k^(1/(1+al))*lam^(al/(1+al))

theorem rate_deriv (al k lam b : ℝ) (hb : 0<b) :
    HasDerivAt (rate al k lam) (lam-k*al*b^(-al-1)) b := by
  have h := ((hasDerivAt_id b).const_mul lam).add
    (((hasDerivAt_id b).rpow_const (p:=(-al)) (Or.inl hb.ne')).const_mul k)
  convert h using 1
  simp only [id_eq]
  ring

theorem critical_pos {al k lam : ℝ} (ha : 0<al) (hk : 0<k) (hl : 0<lam) :
    0 < criticalB al k lam := by unfold criticalB; positivity

theorem critical_power {al k lam : ℝ} (ha : 0<al) (hk : 0<k) (hl : 0<lam) :
    (criticalB al k lam)^(al+1)=al*k/lam := by
  unfold criticalB
  rw [← Real.rpow_mul (by positivity : 0≤al*k/lam)]
  have he : (1/(al+1))*(al+1)=1 := by field_simp
  rw [he,Real.rpow_one]

theorem rate_min_pos {al k lam : ℝ} (ha : 0<al) (hk : 0<k) (hl : 0<lam) :
    ∀ b>0, rate al k lam (criticalB al k lam) ≤ rate al k lam b := by
  let c := criticalB al k lam
  have hc := critical_pos ha hk hl
  have hz (x : ℝ) (hx : 0<x) : x^(-al-1)=(x^(al+1))⁻¹ := by
    rw [← Real.rpow_neg hx.le]
    congr 1
    ring
  have hP (x : ℝ) (hx : 0<x) : 0 < x^(al+1) := by positivity
  have hC : lam = k*al*(c^(al+1))⁻¹ := by
    rw [critical_power ha hk hl]
    field_simp
  have hExp : 0 < al+1 := by positivity
  have anti : StrictAntiOn (rate al k lam) (Ioc (0:ℝ) c) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc ..)
    · intro x hx
      exact (rate_deriv al k lam x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(rate_deriv al k lam x hx.1).deriv,hz x hx.1,sub_neg]
      have HH := Real.rpow_lt_rpow hx.1.le hx.2 hExp
      rw [hC]
      exact mul_lt_mul_of_pos_left (inv_strictAnti₀ (hP x hx.1) HH) (by positivity)
  have mono : StrictMonoOn (rate al k lam) (Ici c) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · intro x hx
      exact (rate_deriv al k lam x (hc.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0<x := hc.trans hx
      rw [(rate_deriv al k lam x hx0).deriv,hz x hx0,sub_pos]
      have HH := Real.rpow_lt_rpow hc.le hx hExp
      rw [hC]
      exact mul_lt_mul_of_pos_left (inv_strictAnti₀ (hP c hc) HH) (by positivity)
  intro b hb
  rcases lt_trichotomy b c with hh|hh|hh
  · exact (anti ⟨hb,hh.le⟩ ⟨hc,le_rfl⟩ hh).le
  · simp [hh,c]
  · exact (mono (mem_Ici.mpr le_rfl) (show b ∈ Ici c from hh.le) hh).le

theorem critical_rate_eq {al k lam : ℝ} (ha : 0<al) (hk : 0<k) (hl : 0<lam) :
    rate al k lam (criticalB al k lam)=cost al k lam := by
  let c := criticalB al k lam
  have hc := critical_pos ha hk hl
  have ha1 : 0<al+1 := by positivity
  have hbase : 0<al*k/lam := by positivity
  have hh : c^(-al) = (al*k/lam)^(-(al/(1+al))) := by
    unfold c criticalB
    rw [← Real.rpow_mul hbase.le]
    congr 1
    field_simp
    <;> ring
  have hbudget : lam*c=al*k*c^(-al) := by
    have h := critical_power ha hk hl
    change c^(al+1) = al*k/lam at h
    have h' := congrArg (fun x : ℝ => x*c^(-al)) h
    dsimp at h'
    rw [← Real.rpow_add hc, show al+1+-al=1 by ring,Real.rpow_one] at h'
    change c = al*k/lam*c^(-al) at h'
    nth_rw 1 [h']
    field_simp
  change lam*c+k*c^(-al)=_
  rw [hbudget,← add_mul,← add_one_mul,hh]
  unfold cost
  rw [Real.div_rpow (by positivity : 0≤al*k) hl.le,Real.mul_rpow ha.le hk.le,
    Real.rpow_neg hl.le,div_inv_eq_mul]
  have he : 1 + -(al/(1+al)) = 1/(1+al) := by field_simp; ring
  calc
    (al+1)*k*(al^(-(al/(1+al)))*k^(-(al/(1+al)))*lam^(al/(1+al))) =
      (1+al)*al^(-(al/(1+al)))*(k^((1:ℝ))*k^(-(al/(1+al))))*lam^(al/(1+al)) := by
        rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hk,he]

theorem cost_bounds {al k lam : ℝ} (ha : 0<al) (hk : 0≤k) (hl : 0<lam) :
    (∀ b>0, cost al k lam ≤ rate al k lam b) ∧
      (∀ ε>0, ∃ b>0, rate al k lam b < cost al k lam + ε) := by
  rcases hk.eq_or_lt with hz|hz
  · have hp : (1+al)⁻¹ ≠ 0 := by positivity
    have h0 : cost al k lam=0 := by simp [cost,← hz,one_div,Real.zero_rpow hp]
    refine ⟨?_,?_⟩
    · intro b hb
      rw [h0]
      simpa [rate,← hz] using (mul_nonneg hl.le hb.le)
    · intro ε he
      have hd : 0 < 2*lam := by positivity
      refine ⟨ε/(2*lam),div_pos he hd,?_⟩
      rw [h0]
      simp only [rate,← hz,zero_mul,add_zero,zero_add]
      rw [← mul_div_assoc,div_lt_iff₀ hd]
      nlinarith [mul_pos he hl]
  · rw [← critical_rate_eq ha hz hl]
    exact ⟨rate_min_pos ha hz hl,fun ε hε =>
      ⟨criticalB al k lam,critical_pos ha hz hl,by linarith⟩⟩

noncomputable def logRate (A : ℝ→ℝ) (μ : Measure ℝ) (t : ℝ) : ℝ :=
  -Real.log (cdf μ t)/A t

noncomputable def laplaceRate (A : ℝ→ℝ) (μ : Measure ℝ) (lam t : ℝ) : ℝ :=
  -Real.log (laplace μ lam (A t) t)/A t

theorem exp_rate_cdf (A : ℝ→ℝ) (μ : Measure ℝ) (t b : ℝ)
    (ha : A t≠0) (hf : 0<cdf μ (t*b)) :
    Real.exp (-A t*(-Real.log (cdf μ (t*b))/A t)) = cdf μ (t*b) := by
  rw [show -A t*(-Real.log (cdf μ (t*b))/A t)=Real.log (cdf μ (t*b)) by field_simp <;> ring]
  exact Real.exp_log hf

theorem laplace_upper_rate_from_cdf {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hy : ∀ᵐ y ∂μ, 0≤y) {A : ℝ→ℝ} {lam t : ℝ}
    (hA : 0<A t) (hlam : 0<lam) (ht : 0<t) (b : ℝ)
    (hf : 0<cdf μ (t*b)) :
    laplaceRate A μ lam t ≤ lam*b + -Real.log (cdf μ (t*b))/A t := by
  have hLo := laplace_lower μ hy hA.le hlam.le ht b
  have hpos : 0 < laplace μ lam (A t) t := (mul_pos (Real.exp_pos _) hf).trans_le hLo
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hf) hLo
  rw [Real.log_mul (Real.exp_pos _).ne' hf.ne',Real.log_exp] at hlog
  rw [laplaceRate,← mul_div_cancel_left₀ (lam*b) hA.ne',← add_div,div_le_div_iff_of_pos_right hA]
  linarith

theorem laplace_tendsto_of_scaled_rates {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ.real univ ≤ 1) (hy : ∀ᵐ y ∂μ, 0≤y) {A : ℝ→ℝ}
    {al k lam : ℝ} (ha : 0<al) (hk : 0≤k) (hlam : 0<lam)
    (hA : ∀ t>0, 0<A t) (hInf : Tendsto A (𝓝[>] (0:ℝ)) atTop)
    (hF : ∀ t>0, 0<cdf μ t)
    (hscaled : ∀ b>0, Tendsto (fun t => -Real.log (cdf μ (t*b))/A t)
      (𝓝[>] (0:ℝ)) (𝓝 (k*b^(-al)))) :
    Tendsto (laplaceRate A μ lam) (𝓝[>] (0:ℝ)) (𝓝 (cost al k lam)) := by
  let m := cost al k lam
  have ⟨hmin,halmost⟩ := cost_bounds ha hk hlam
  apply tendsto_order.mpr
  constructor
  · intro v hv
    let ε := (m-v)/4
    have hε : 0<ε := div_pos (sub_pos.mpr hv) (by norm_num)
    let δ := ε/(lam+1)
    have hδ : 0<δ := by dsimp [δ]; positivity
    have hδm : lam*δ<ε := by
      dsimp [δ]
      rw [← mul_div_assoc,div_lt_iff₀ (show 0<lam+1 by positivity)]
      nlinarith
    obtain ⟨N,hN⟩ := exists_nat_gt (m/(lam*δ))
    have hTail : m< lam*((N:ℝ)*δ) := by
      have hh := (div_lt_iff₀ (show 0<lam*δ by positivity)).mp hN
      linarith only [show (N:ℝ)*(lam*δ)=lam*((N:ℝ)*δ) by ring,hh]
    let B (i : ℕ) : ℝ := ((i:ℝ)+1)*δ
    have hB (i : ℕ) : 0<B i := by dsimp [B]; positivity
    have hfam : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ Finset.range N,
        k*(B i)^(-al)-ε < -Real.log (cdf μ (t*(B i)))/A t := by
      apply (Finset.eventually_all _).mpr
      intro i hi
      exact (tendsto_order.mp (hscaled (B i) (hB i))).1 _ (sub_lt_self _ hε)
    have hlarge : ∀ᶠ t in 𝓝[>] (0:ℝ), Real.log ((N:ℝ)+1)/ε < A t :=
      (tendsto_atTop.1 hInf) (Real.log ((N:ℝ)+1)/ε + 1) |>.mono
        (fun _ h => (lt_add_one _).trans_le h)
    filter_upwards [self_mem_nhdsWithin,hfam,hlarge] with t ht hfam hlarge
    have ht' : 0<t := ht
    have ha' := hA t ht'
    let w := Real.exp (-A t*(m-2*ε))
    have hW : 0<w := Real.exp_pos _
    have hterm (i : ℕ) (hi : i ∈ Finset.range N) :
        meshWeight (A t) lam δ i * cdf μ (t*B i) ≤ w := by
      have hfi := hF _ (mul_pos ht' (hB i))
      have hei := exp_rate_cdf A μ t (B i) ha'.ne' hfi
      have hm := hmin (B i) (hB i)
      have hlo := hfam i hi
      have hTotal : m-2*ε ≤ lam*((i:ℝ)*δ) + -Real.log (cdf μ (t*B i))/A t := by
        unfold rate at hm
        have hshift : lam*B i = lam*((i:ℝ)*δ) + lam*δ := by unfold B; ring
        rw [hshift] at hm
        linarith
      calc
        meshWeight (A t) lam δ i * cdf μ (t*B i) =
            Real.exp (-A t*(lam*((i:ℝ)*δ) + -Real.log (cdf μ (t*B i))/A t)) := by
          conv_lhs => rw [← hei,meshWeight,← Real.exp_add]
          congr 1
          ring
        _ ≤ w := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hTotal (by linarith))
    have htail : meshWeight (A t) lam δ N ≤ w := by
      unfold meshWeight w
      apply Real.exp_le_exp.mpr
      have hh : m-2*ε ≤ lam*((N:ℝ)*δ) := by linarith
      have HH := mul_le_mul_of_nonpos_left hh (show -A t≤0 by linarith)
      linarith only [HH,show -A t*lam*((N:ℝ)*δ) = -A t*(lam*((N:ℝ)*δ)) by ring]
    have hLo : 0<laplace μ lam (A t) t :=
      (mul_pos (Real.exp_pos _) (hF (t*1) (mul_pos ht' zero_lt_one))).trans_le
        (laplace_lower μ hy ha'.le hlam.le ht' 1)
    have hTot : laplace μ lam (A t) t ≤ ((N:ℝ)+1)*w := by
      have hh := mesh_upper μ hy ha'.le hlam.le ht' hδ N hμ
      have hsum : (∑ i∈ Finset.range N, meshWeight (A t) lam δ i * cdf μ (t*B i)) ≤ (N:ℝ)*w := by
        calc
          _ ≤ ∑ _i∈Finset.range N, w := Finset.sum_le_sum hterm
          _ = _ := by simp
      exact hh.trans (by change meshWeight (A t) lam δ N + (∑ i∈Finset.range N, meshWeight (A t) lam δ i * cdf μ (t*B i)) ≤ _; linarith)
    have hlog := Real.log_le_log hLo hTot
    rw [Real.log_mul (by positivity : (N:ℝ)+1 ≠ 0) hW.ne',show Real.log w=-A t*(m-2*ε) by simp [w]] at hlog
    have hg := (div_lt_iff₀ hε).mp hlarge
    rw [laplaceRate,lt_div_iff₀ ha']
    have hs : m-3*ε > v := by dsimp [ε]; linarith
    have hh := mul_lt_mul_of_pos_right hs ha'
    nlinarith only [hlog,hg,hh]
  · intro v hv
    let ε := (v-m)/2
    have he : 0<ε := div_pos (sub_pos.mpr hv) (by norm_num)
    obtain ⟨b,hb,hu⟩ := halmost ε he
    have hB : k*b^(-al)<v-lam*b := by unfold rate at hu; dsimp [ε,m] at hu ⊢; linarith
    filter_upwards [self_mem_nhdsWithin,(tendsto_order.mp (hscaled b hb)).2 _ hB] with t ht hv'
    have ht' : 0<t := ht
    have hle := laplace_upper_rate_from_cdf hy (hA t ht') hlam ht' b (hF _ (mul_pos ht' hb))
    linarith

/-- Eq. (5) for the actual energy law restricted to one corner. The measure can have an atom at zero. -/
theorem actual_thin_corner_laplace
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ.real univ ≤ 1)
    (hy : ∀ᵐ y ∂μ, 0≤y)
    (A : ℝ→ℝ) (al k lam : ℝ) (ha : 0<al) (hk : 0≤k) (hl : 0<lam)
    (hA : ∀ t>0, 0<A t) (hInf : Tendsto A (𝓝[>] (0:ℝ)) atTop)
    (hF : ∀ t>0, 0<cdf μ t)
    (hcost : Tendsto (logRate A μ) (𝓝[>] (0:ℝ)) (𝓝 k))
    (hRV : ∀ b>0, Tendsto (fun t => A (t*b)/A t) (𝓝[>] (0:ℝ)) (𝓝 (b^(-al)))) :
    Tendsto (laplaceRate A μ lam) (𝓝[>] (0:ℝ)) (𝓝 (cost al k lam)) :=
  laplace_tendsto_of_scaled_rates hμ hy ha hk hl hA hInf hF (scaled_rate hcost hRV hA)


section CornerLaw
variable {Ω : Type*} [MeasurableSpace Ω]
noncomputable def cornerCDF (ν : Measure Ω) (C : Set Ω) (Y : Ω→ℝ) (t : ℝ) :=
  ν.real (C ∩ Y ⁻¹' Iic t)

noncomputable def cornerLaplace (ν : Measure Ω) (C : Set Ω) (Y : Ω→ℝ)
    (lam A t : ℝ) := ∫ x in C, tilt lam A t (Y x) ∂ν

theorem corner_map_cdf (ν : Measure Ω) (C : Set Ω) (Y : Ω → ℝ)
    (hY : Measurable Y) (t : ℝ) :
    cdf ((ν.restrict C).map Y) t = cornerCDF ν C Y t := by
  unfold cdf cornerCDF Measure.real
  rw [Measure.map_apply hY measurableSet_Iic,
    Measure.restrict_apply (hY measurableSet_Iic),inter_comm]

theorem corner_map_laplace (ν : Measure Ω) (C : Set Ω) (Y : Ω → ℝ)
    (hY : Measurable Y) (lam A t : ℝ) :
    laplace ((ν.restrict C).map Y) lam A t = cornerLaplace ν C Y lam A t := by
  unfold laplace cornerLaplace
  apply integral_map hY.aemeasurable
  unfold tilt
  fun_prop

theorem actual_corner_event_laplace
    (ν : Measure Ω) [IsProbabilityMeasure ν] (C : Set Ω) (Y : Ω→ℝ)
    (hY : Measurable Y) (hy : ∀ᵐ x ∂ν.restrict C, 0 ≤ Y x)
    (A : ℝ→ℝ) (al k lam : ℝ) (ha : 0<al) (hk : 0≤k) (hl : 0<lam)
    (hA : ∀ t>0, 0<A t) (hInf : Tendsto A (𝓝[>] (0:ℝ)) atTop)
    (hF : ∀ t>0, 0<cornerCDF ν C Y t)
    (hcost : Tendsto (fun t => -Real.log (cornerCDF ν C Y t)/A t) (𝓝[>] (0:ℝ)) (𝓝 k))
    (hRV : ∀ b>0, Tendsto (fun t => A (t*b)/A t) (𝓝[>] (0:ℝ)) (𝓝 (b^(-al)))) :
    Tendsto (fun t => -Real.log (cornerLaplace ν C Y lam (A t) t)/A t)
      (𝓝[>] (0:ℝ)) (𝓝 (cost al k lam)) := by
  let μ := (ν.restrict C).map Y
  have hmu : μ.real univ ≤ 1 := by
    unfold μ Measure.real
    rw [Measure.map_apply hY MeasurableSet.univ,preimage_univ,Measure.restrict_apply MeasurableSet.univ,
      univ_inter]
    exact (measureReal_mono (subset_univ C)).trans_eq measureReal_univ_eq_one
  have hya : ∀ᵐ y ∂μ, 0≤y := (ae_map_iff hY.aemeasurable measurableSet_Ici).mpr hy
  have hF' (t : ℝ) (ht : 0<t) : 0<cdf μ t := by
    rw [corner_map_cdf ν C Y hY t]
    exact hF t ht
  have hc : logRate A μ = fun t => -Real.log (cornerCDF ν C Y t)/A t := by
    ext t
    rw [logRate,corner_map_cdf ν C Y hY t]
  have h := actual_thin_corner_laplace μ hmu hya A al k lam ha hk hl hA hInf hF' (hc.symm ▸ hcost) hRV
  refine h.congr (fun t => ?_)
  rw [laplaceRate,corner_map_laplace ν C Y hY lam (A t) t]

end CornerLaw
end LifshitzSingleSite
