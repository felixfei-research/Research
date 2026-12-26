import IntegratedFBMActualMolchanEndpoint
namespace IntegratedFBM
noncomputable section
open Filter
open scoped Topology

def HasScalarWallRate (q:ℝ→ℝ) (θ:ℝ):Prop :=
  Tendsto (fun T=> -Real.log (q T)/Real.log T) atTop (𝓝 θ)

theorem actual_log_scale_ratio {a:ℝ} (ha:0<a) :
    Tendsto (fun T:ℝ=>Real.log (a*T)/Real.log T) atTop (𝓝 1) := by
  have hInv:Tendsto (fun T:ℝ=>(Real.log T)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h:Tendsto (fun T:ℝ=>1+Real.log a*(Real.log T)⁻¹) atTop (𝓝 1):=by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hInv)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  rw [Real.log_mul (ne_of_gt ha) (ne_of_gt (zero_lt_one.trans hT))]
  have hlog:Real.log T≠0:=ne_of_gt (Real.log_pos hT)
  field_simp [hlog]
  ring

theorem actual_scalar_wall_rate_time_rescale {q:ℝ→ℝ} {a θ:ℝ}
    (ha:0<a) (R:HasScalarWallRate q θ) :
    Tendsto (fun T:ℝ=> -Real.log (q (a*T))/Real.log T) atTop (𝓝 θ) := by
  have haT:Tendsto (fun T:ℝ=>a*T) atTop atTop:=(tendsto_const_mul_atTop_of_pos ha).2 tendsto_id
  have H:Tendsto (fun T:ℝ=> (-Real.log (q (a*T))/Real.log (a*T))*
        (Real.log (a*T)/Real.log T)) atTop (𝓝 θ):=by
    simpa using (R.comp haT).mul (actual_log_scale_ratio ha)
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ), (haT.eventually (eventually_gt_atTop (1:ℝ)))] with T hT hat
  have h1:Real.log T≠0:=ne_of_gt (Real.log_pos hT)
  have h2:Real.log (a*T)≠0:=ne_of_gt (Real.log_pos hat)
  field_simp [h1,h2]

/-- A strict positive unit-wall survival and the actual fixed-time-scale
sandwich imply exactly the same weak unit-wall logarithmic rate. -/
theorem actual_weak_wall_rate_of_sandwich {q w:ℝ→ℝ} {a θ:ℝ}
    (ha:0<a) (hpos:∀ T,0<T→0<q T)
    (hSand:∀ T,0<T→q T≤w T∧w T≤q (a*T)) (R:HasScalarWallRate q θ) :
    HasScalarWallRate w θ := by
  have scaled:=actual_scalar_wall_rate_time_rescale ha R
  unfold HasScalarWallRate at R ⊢
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' scaled R
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    have hp:0<T:=zero_lt_one.trans hT
    have H:=hSand T hp
    have hw:0<w T:=(hpos T hp).trans_le H.1
    have hlog:=Real.log_le_log hw H.2
    exact div_le_div_of_nonneg_right (neg_le_neg hlog) (Real.log_pos hT).le
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    have hp:0<T:=zero_lt_one.trans hT
    have H:=hSand T hp
    have hlog:=Real.log_le_log (hpos T hp) H.1
    exact div_le_div_of_nonneg_right (neg_le_neg hlog) (Real.log_pos hT).le

/-- The remaining *elementary process* inputs for the ordinary integrated
FBM: literal strict vs weak maximum probabilities and self-similarity.
All rate comparisons are conclusions. -/
structure IntegratedWallInput (Q:ℝ→ℝ→ℝ→ℝ)
    (Strict Weak:ℝ→ℝ→ℝ→ℝ) : Prop where
  unit_strict : ∀ H T,0<H→H<1→Q 2 H T=Strict H T 1
  positivity : ∀ H T,0<H→H<1→0<T→0<Strict H T 1
  wall_order : ∀ H T,0<H→H<1→0<T→
    Strict H T 1≤Weak H T 1 ∧ Weak H T 1≤Strict H T 2
  self_similarity : ∀ H T,0<H→H<1→0<T→
    Strict H T 2=Strict H ((2:ℝ)^(-1/(1+H))*T) 1

theorem actual_integrated_weak_complementary_rates_relative
    {P:(ℝ→ℝ)→ℝ→ℝ} {Q:ℝ→ℝ→ℝ→ℝ} {c:ℝ→ℝ→ℝ}
    {Strict Weak:ℝ→ℝ→ℝ→ℝ}
    (G:GaussianPersistenceInput P) (St:ActualStirlingTails) (M:MolchanRateInput P Q c)
    (W:IntegratedWallInput Q Strict Weak) {H:ℝ} (hH:0<H) (hH':H<1/2) :
    ∃ θ₁ θ₂:ℝ,0<θ₂ ∧ θ₂<θ₁ ∧
      HasScalarWallRate (fun T=>Weak H T 1) θ₁ ∧
      HasScalarWallRate (fun T=>Weak (1-H) T 1) θ₂ := by
  obtain ⟨θ₁,θ₂,hθ₂,hstrict,R₁,R₂⟩:=actual_integrated_complementary_strict_wall_relative G St M hH hH'
  have cv (K θ:ℝ) (hk:0<K) (hk':K<1) (R:HasUnitWallRate Q 2 K θ):
      HasScalarWallRate (fun T=>Weak K T 1) θ:=by
    have A:HasScalarWallRate (fun T=>Strict K T 1) θ:=by
      have E:(fun T=>Q 2 K T)=(fun T=>Strict K T 1):=funext fun T=>W.unit_strict K T hk hk'
      unfold HasUnitWallRate at R
      unfold HasScalarWallRate
      simpa only [W.unit_strict K _ hk hk'] using R
    refine actual_weak_wall_rate_of_sandwich (a:=(2:ℝ)^(-1/(1+K))) (by positivity)
      (fun T hT=>W.positivity K T hk hk' hT) ?_ A
    intro T hT
    have B:=W.wall_order K T hk hk' hT
    exact ⟨B.1,B.2.trans_eq (W.self_similarity K T hk hk' hT)⟩
  exact ⟨θ₁,θ₂,hθ₂,hstrict,cv H θ₁ hH (by linarith) R₁,
    cv (1-H) θ₂ (by linarith) (by linarith) R₂⟩

theorem actual_weak_molchan_khokhlov_disproof_relative
    {P:(ℝ→ℝ)→ℝ→ℝ} {Q:ℝ→ℝ→ℝ→ℝ} {c:ℝ→ℝ→ℝ}
    {Strict Weak:ℝ→ℝ→ℝ→ℝ}
    (G:GaussianPersistenceInput P) (St:ActualStirlingTails) (M:MolchanRateInput P Q c)
    (W:IntegratedWallInput Q Strict Weak) {H:ℝ} (hH:0<H) (hH':H<1/2) :
    ¬ (HasScalarWallRate (fun T=>Weak H T 1) (H*(1-H)) ∧
      HasScalarWallRate (fun T=>Weak (1-H) T 1) ((1-H)*(1-(1-H)))) := by
  obtain ⟨θ₁,θ₂,_,h,R₁,R₂⟩:=actual_integrated_weak_complementary_rates_relative G St M W hH hH'
  rintro ⟨A,B⟩
  have E₁:=tendsto_nhds_unique R₁ A
  have E₂:=tendsto_nhds_unique R₂ B
  have E:H*(1-H)=(1-H)*(1-(1-H)):=by ring
  linarith

end
end IntegratedFBM
#print axioms IntegratedFBM.actual_log_scale_ratio
#print axioms IntegratedFBM.actual_scalar_wall_rate_time_rescale
#print axioms IntegratedFBM.actual_weak_wall_rate_of_sandwich
#print axioms IntegratedFBM.actual_integrated_weak_complementary_rates_relative
#print axioms IntegratedFBM.actual_weak_molchan_khokhlov_disproof_relative
