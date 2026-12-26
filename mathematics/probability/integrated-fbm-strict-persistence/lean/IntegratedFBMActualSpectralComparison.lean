import IntegratedFBMActualSpectralMoment
namespace IntegratedFBM
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators

/-- Sufficient concrete density class for FFM's finite log-(1+β)
moment condition, using β=1. Its local average density exists and
equals the ordinary value at zero. -/
def AdmissibleSpectralDensity (f:ℝ→ℝ):Prop :=
  Continuous f ∧ (∀ x,f (-x)=f x) ∧ (∀ x,0≤f x) ∧
  Integrable f ∧ Integrable (fun x=>f x*spectralLogWeight x) ∧
  HasSpectralLocalDensity f (f 0)

theorem actual_admissible_of_power_tail {f:ℝ→ℝ} (hc:Continuous f)
    (hn:∀ x,0≤f x) (hev:∀ x,f (-x)=f x)
    {T C p:ℝ} (hT:0<T) (hC:0≤C) (hp:1<p)
    (hTail:∀ x,T≤x→f x≤C*x^(-p)) : AdmissibleSpectralDensity f :=
  ⟨hc,hev,hn,actual_integrable_of_power_tail hc hn hev hT hC hp hTail,
    actual_density_log_moment_of_power_tail hc hn hev hT hC hp hTail,
    actual_continuous_density_local_average hc⟩

def actualLampertiDensity (H κ c x:ℝ):ℝ:=c*normalizedLampertiProduct H κ x

theorem actual_lamperti_density_admissible {H κ c T b:ℝ}
    (hH:0<H) (hH':H<1) (hκ:0<κ) (hc:0<c) (hT:0<T) (hb:0<b)
    (hTail:∀ x,T≤|x|→normalizedLampertiProduct H κ x≤b*|x|^(-(1+2*κ))) :
    AdmissibleSpectralDensity (actualLampertiDensity H κ c) := by
  apply actual_admissible_of_power_tail
    (continuous_const.mul (actual_normalized_product_continuous hH hH' hκ.le))
    (fun x=>mul_nonneg hc.le (actual_normalized_product_positive hH hH' hκ.le).le)
    (fun x=>by rw [actual_normalized_product_even])
    hT (show 0≤c*b by positivity) (show 1<1+2*κ by linarith)
  intro x hx
  have hxp:0<x:=hT.trans_le hx
  have HT:=hTail x (by rwa [abs_of_pos hxp])
  rw [abs_of_pos hxp] at HT
  change c*normalizedLampertiProduct H κ x≤_
  calc
    _≤c*(b*x^(-(1+2*κ))) := mul_le_mul_of_nonneg_left HT hc.le
    _=_:=by ring

theorem actual_lamperti_density_zero {H κ c:ℝ} (hH:0<H) (hH':H<1) :
    actualLampertiDensity H κ c 0=c := by
  unfold actualLampertiDensity
  rw [actual_normalized_product_zero hH hH',mul_one]

def dilatedSpectralDensity (f:ℝ→ℝ) (s c:ℝ) (x:ℝ):ℝ := c*f (x/s)

theorem actual_dilated_density_admissible {f:ℝ→ℝ} (hf:AdmissibleSpectralDensity f)
    {s c T C p:ℝ} (hs:0<s) (hc:0<c) (hT:0<T) (hC:0≤C) (hp:1<p)
    (hTail:∀ x,T≤x→f x≤C*x^(-p)) :
    AdmissibleSpectralDensity (dilatedSpectralDensity f s c) := by
  apply actual_admissible_of_power_tail
    (continuous_const.mul (hf.1.comp (continuous_id.div_const s)))
    (fun x=>mul_nonneg hc.le (hf.2.2.1 _))
    (fun x=>by change c*f ((-x)/s)=c*f (x/s);rw [neg_div,hf.2.1])
    (show 0<T*s by positivity) (show 0≤c*C*s^p by positivity) hp
  intro x hx
  have hxp:0<x:=(mul_pos hT hs).trans_le hx
  have H:T≤x/s:=(le_div_iff₀ hs).2 hx
  change c*f (x/s)≤_
  calc
    _≤c*(C*(x/s)^(-p)):=mul_le_mul_of_nonneg_left (hTail _ H) hc.le
    _=c*C*s^p*x^(-p):=by rw [Real.div_rpow hxp.le hs.le,Real.rpow_neg hs.le,div_inv_eq_mul];ring

theorem actual_nonnegative_difference_density {f ρ:ℝ→ℝ}
    (hf:AdmissibleSpectralDensity f) (hρ:AdmissibleSpectralDensity ρ)
    (hle:∀ x,ρ x≤f x) :
    AdmissibleSpectralDensity (fun x=>f x-ρ x) := by
  have hn:∀ x,0≤f x-ρ x:=fun x=>sub_nonneg.mpr (hle x)
  have hc:Continuous (fun x=>f x-ρ x):=hf.1.sub hρ.1
  refine ⟨hc,?_,hn,hf.2.2.2.1.sub hρ.2.2.2.1,?_,actual_continuous_density_local_average hc⟩
  · intro x
    change f (-x)-ρ (-x)=f x-ρ x
    rw [hf.2.1,hρ.2.1]
  · have H:=hf.2.2.2.2.1.sub hρ.2.2.2.2.1
    simp_rw [sub_mul]
    exact H

/-- Zero-wall survival is provided by the actual spectral Gaussian law.
The definition uses precisely its stationary logarithmic rate. -/
def HasStationaryRate (P:(ℝ→ℝ)→ℝ→ℝ) (f:ℝ→ℝ) (θ:ℝ):Prop :=
  Tendsto (fun T=> -Real.log (P f T)/T) atTop (𝓝 θ)

/-- Actual rate multiplication from the Gaussian law's ordinary
positive-amplitude/time-scale survival identity. -/
theorem actual_stationary_rate_dilation {P:(ℝ→ℝ)→ℝ→ℝ} {f:ℝ→ℝ} {s c θ:ℝ}
    (hs:0<s) (hc:0<c)
    (hprob:∀ T,0<T→P (dilatedSpectralDensity f s c) T=P f (s*T))
    (hRate:HasStationaryRate P f θ) :
    HasStationaryRate P (dilatedSpectralDensity f s c) (s*θ) := by
  have hd:Tendsto (fun T:ℝ=>s*T) atTop atTop:=(tendsto_const_mul_atTop_of_pos hs).2 tendsto_id
  have H:(fun T:ℝ=>s*(-Real.log (P f (s*T))/(s*T))) =ᶠ[atTop]
      (fun T=> -Real.log (P (dilatedSpectralDensity f s c) T)/T) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    rw [hprob T hT]
    field_simp [ne_of_gt hs,ne_of_gt hT]
  have K:Tendsto (fun T:ℝ=>s*(-Real.log (P f (s*T))/(s*T))) atTop (𝓝 (s*θ)):=
    tendsto_const_nhds.mul (hRate.comp hd)
  exact K.congr' H

/-- Explicit external classical Gaussian spectral interfaces. The rate
existence and positivity are FFM Theorem 1 specialized to continuous
nonnegative symmetric Lebesgue densities with finite log² moment; the
comparison is FFM Theorem 3(II). The third field is the actual positive
amplitude and time change of the stationary Gaussian law. No
Lamperti-specific strict comparison is among the assumptions. -/
structure GaussianPersistenceInput (P:(ℝ→ℝ)→ℝ→ℝ) : Prop where
  ffm_one : ∀ f, AdmissibleSpectralDensity f → 0<f 0 →
    ∃ θ : ℝ, 0<θ ∧ HasStationaryRate P f θ
  ffm_three : ∀ (ρ ν:ℝ→ℝ) (a b:ℝ),
    AdmissibleSpectralDensity ρ → AdmissibleSpectralDensity ν →
    0<ρ 0 → ν 0=0 → HasStationaryRate P ρ a →
    HasStationaryRate P (fun x=>ρ x+ν x) b → a≤b
  gaussian_scale : ∀ (f:ℝ→ℝ) (s c:ℝ),
    AdmissibleSpectralDensity f → 0<s → 0<c →
    ∀ T:ℝ,0<T→P (dilatedSpectralDensity f s c) T=P f (s*T)

/-- Tail bounds from the cited classical Gamma-product/Stirling
identification, stated explicitly for the literal normalized products. -/
def ActualStirlingTails : Prop :=
  ∀ H κ : ℝ, 0<H→H<1→0<κ→
    ∃ T lo hi : ℝ, 0<T ∧ 0<lo ∧ 0<hi ∧
    ∀ x,T≤|x|→lo*|x|^(-(1+2*κ))≤normalizedLampertiProduct H κ x ∧
      normalizedLampertiProduct H κ x≤hi*|x|^(-(1+2*κ))

/-- Strict comparison for complementary or equal Hurst indices,
actual constructed densities and genuine zero residual local density.
No supplied strict spectral dilation or relative-rate inequality. -/
theorem actual_strict_lamperti_rates_relative_ffm
    {P:(ℝ→ℝ)→ℝ→ℝ} (G:GaussianPersistenceInput P) (St:ActualStirlingTails)
    {H₁ H₂ κ₁ κ₂ c₁ c₂:ℝ}
    (hH₁:0<H₁) (hH₁':H₁<1) (hH₂:0<H₂) (hH₂':H₂<1)
    (hm:H₂=H₁∨H₂=1-H₁)
    (hκ₁:0<κ₁) (hκ:κ₁<κ₂) (hc₁:0<c₁) (hc₂:0<c₂) :
    ∃ θ₁ θ₂ s : ℝ, 0<θ₂ ∧ 1<s ∧ θ₂<θ₁ ∧ s*θ₂≤θ₁ ∧
      HasStationaryRate P (actualLampertiDensity H₁ κ₁ c₁) θ₁ ∧
      HasStationaryRate P (actualLampertiDensity H₂ κ₂ c₂) θ₂ := by
  have hκ₂:0<κ₂:=hκ₁.trans hκ
  obtain ⟨T₁,l₁,b₁,hT₁,hl₁,hb₁,h₁⟩:=St H₁ κ₁ hH₁ hH₁' hκ₁
  obtain ⟨T₂,l₂,b₂,hT₂,hl₂,hb₂,h₂⟩:=St H₂ κ₂ hH₂ hH₂' hκ₂
  let T:=max T₁ T₂
  have hT:0<T:=hT₁.trans_le (le_max_left _ _)
  have hL:∀ x,T≤|x|→l₁*|x|^(-(1+2*κ₁))≤normalizedLampertiProduct H₁ κ₁ x:=
    fun x hx=>(h₁ x ((le_max_left _ _).trans hx)).1
  have hU:∀ x,T≤|x|→normalizedLampertiProduct H₂ κ₂ x≤b₂*|x|^(-(1+2*κ₂)):=
    fun x hx=>(h₂ x ((le_max_right _ _).trans hx)).2
  have hDil:∃ s:ℝ,1<s∧s≤2∧∀ x,normalizedLampertiProduct H₂ κ₂ (x/s)≤normalizedLampertiProduct H₁ κ₁ x:=by
    rcases hm with h|h
    · rw [h] at hU ⊢
      exact actual_same_hurst_dilation_from_tails hH₁ hH₁' hκ₁.le hκ hT hl₁ hb₂ hL hU
    · rw [h] at hU ⊢
      exact actual_complementary_dilation_from_tails hH₁ hH₁' hκ₁.le hκ hT hl₁ hb₂ hL hU
  obtain ⟨s,hs,hs',hDil⟩:=hDil
  have hsp:0<s:=zero_lt_one.trans hs
  let f₁:=actualLampertiDensity H₁ κ₁ c₁
  let f₂:=actualLampertiDensity H₂ κ₂ c₂
  let ρ:=dilatedSpectralDensity f₂ s (c₁/c₂)
  let ν:=fun x=>f₁ x-ρ x
  have F₁:AdmissibleSpectralDensity f₁:=
    actual_lamperti_density_admissible hH₁ hH₁' hκ₁ hc₁ hT₁ hb₁ (fun x hx=>(h₁ x hx).2)
  have F₂:AdmissibleSpectralDensity f₂:=
    actual_lamperti_density_admissible hH₂ hH₂' hκ₂ hc₂ hT₂ hb₂ (fun x hx=>(h₂ x hx).2)
  have hscalePos:0<c₁/c₂:=div_pos hc₁ hc₂
  have hρ:AdmissibleSpectralDensity ρ:=by
    apply actual_dilated_density_admissible F₂ hsp hscalePos hT₂ (show 0≤c₂*b₂ by positivity)
      (show 1<1+2*κ₂ by linarith)
    intro x hx
    have H:0<x:=hT₂.trans_le hx
    have U:normalizedLampertiProduct H₂ κ₂ x≤b₂*x^(-(1+2*κ₂)):=by
      have E: T₂≤|x|:=by rwa [abs_of_pos H]
      simpa [abs_of_pos H] using (h₂ x E).2
    change c₂*normalizedLampertiProduct H₂ κ₂ x≤_
    calc
      _≤c₂*(b₂*x^(-(1+2*κ₂))):=mul_le_mul_of_nonneg_left U hc₂.le
      _=_:=by ring
  have hρeq(x:ℝ):ρ x=c₁*normalizedLampertiProduct H₂ κ₂ (x/s):=by
    unfold ρ dilatedSpectralDensity f₂ actualLampertiDensity
    field_simp
  have hle(x:ℝ):ρ x≤f₁ x:=by
    rw [hρeq]
    exact mul_le_mul_of_nonneg_left (hDil x) hc₁.le
  have hν:AdmissibleSpectralDensity ν:=actual_nonnegative_difference_density F₁ hρ hle
  have f₁0:f₁ 0=c₁:=actual_lamperti_density_zero hH₁ hH₁'
  have f₂0:f₂ 0=c₂:=actual_lamperti_density_zero hH₂ hH₂'
  have hρ0:ρ 0=c₁:=by rw [hρeq,zero_div,actual_normalized_product_zero hH₂ hH₂',mul_one]
  have hν0:ν 0=0:=by unfold ν;rw [f₁0,hρ0,sub_self]
  obtain ⟨θ₁,hθ₁,R₁⟩:=G.ffm_one f₁ F₁ (f₁0.symm ▸ hc₁)
  obtain ⟨θ₂,hθ₂,R₂⟩:=G.ffm_one f₂ F₂ (f₂0.symm ▸ hc₂)
  have hρRate:HasStationaryRate P ρ (s*θ₂):=
    actual_stationary_rate_dilation hsp hscalePos (G.gaussian_scale f₂ s (c₁/c₂) F₂ hsp hscalePos) R₂
  have E:(fun x=>ρ x+ν x)=f₁:=by funext x;unfold ν;ring
  have hsumRate:HasStationaryRate P (fun x=>ρ x+ν x) θ₁:=E.symm ▸ R₁
  have comp:=G.ffm_three ρ ν (s*θ₂) θ₁ hρ hν (hρ0.symm ▸ hc₁) hν0 hρRate hsumRate
  exact ⟨θ₁,θ₂,s,hθ₂,hs,(by nlinarith [mul_pos (sub_pos.mpr hs) hθ₂]),comp,R₁,R₂⟩

end
end IntegratedFBM
#print axioms IntegratedFBM.actual_admissible_of_power_tail
#print axioms IntegratedFBM.actual_lamperti_density_admissible
#print axioms IntegratedFBM.actual_nonnegative_difference_density
#print axioms IntegratedFBM.actual_stationary_rate_dilation
#print axioms IntegratedFBM.actual_strict_lamperti_rates_relative_ffm
