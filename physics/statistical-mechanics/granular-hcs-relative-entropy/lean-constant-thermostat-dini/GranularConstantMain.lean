import GranularConstantRepair

open Set Metric Filter MeasureTheory
open scoped Topology
namespace GranularLocal

structure ConstantTailData (e a Γ δ lam W C D T b₀ R : ℝ)
    (g ρ₀ ρ₁ b B p Gcold Gtail : Vel→ℝ) (L : ℝ) : Prop where
  hotProfile : ThirdMomentProfile p
  coldProfile : ThirdMomentProfile Gcold
  farProfile : ThirdMomentProfile Gtail
  hot_nonnegative : ∀ v,0≤p v
  cold_nonnegative : ∀ v,0≤Gcold v
  far_nonnegative : ∀ v,0≤Gtail v
  hot_support : ∀ v,p v≠0 → R≤‖v‖ ∧ ‖v‖≤R+1
  cold_support : ∀ v,Gcold v≠0 → ‖v‖≤W
  hot_mass : (∫ v,p v)=Real.exp (-lam*R)
  cold_mass : b₀≤∫ v,Gcold v
  corrected : Gcold+Gtail=correctedBackground g ρ₀ ρ₁ (p+exactFiller lam R b)
  data : let F := Gcold+Gtail+(p+exactFiller lam R b)
    let φ := testLog F g
    (∀ v,0<F v) ∧ Continuous φ ∧ (∀ v, |φ v|≤T*(1+‖v‖)) ∧
      (∀ v,R≤‖v‖ → ‖v‖≤R+1 → φ v≤(Γ+δ)*R) ∧
      (∀ w,‖w‖≤W → φ w≤D) ∧
      -L≤collisionWeak physicalImpact volume e (Gcold+Gtail) φ +
        a*driftFunctional F g B
  weak_solution : let F := Gcold+Gtail+(p+exactFiller lam R b)
    let φ := testLog F g
    ∃ u : ℝ→Vel→ℝ, LocalWeakLogHistory F g
      (collisionWeak physicalImpact volume e F φ + a*driftFunctional F g B) u

set_option maxHeartbeats 500000 in
theorem constant_gaussian_thermostat_positive_entropy_slope
    {e Γ : ℝ} (he : 0≤e) (he1 : e≤1) (hΓ : 0<Γ) (u₀ : UnitSphere) :
    ∃ δ lam k : ℝ, 0<δ ∧ δ<Γ ∧ 0<lam ∧ 0<k ∧
    ∀ {W C D T b₀ H Z a : ℝ}, 0≤W → 0≤C → 0≤D → 0≤T → 0<b₀ →
      0≤H → 0≤Z → 5*((32*T)*physicalArea.real univ)*Z≤k*b₀/8 →
    ∀ {g ρ₀ ρ₁ b B : Vel→ℝ},
    ThirdMomentProfile g → ThirdMomentProfile ρ₀ → ThirdMomentProfile ρ₁ → ThirdMomentProfile b →
    moment 0 ρ₀=1 → moment 0 ρ₁=1 → moment 2 ρ₀<moment 2 ρ₁ →
    (∀ v,0<g v) → (∀ v,0≤b v) → (∀ v,‖v‖≤2 → b v=1) →
    (∀ x,(Γ-δ)*‖x‖-C≤ -Real.log (g x)) →
    ∀ (p Gcold Gtail : ℝ→Vel→ℝ) (L : ℝ→ℝ),
    (∀ᶠ R : ℝ in atTop, ConstantTailData e a Γ δ lam W C D T b₀ R
      g ρ₀ ρ₁ b B (p R) (Gcold R) (Gtail R) (L R)) →
    (∀ᶠ R : ℝ in atTop, weightedNorm volume (Gcold R+Gtail R)≤H ∧
      weightedNorm volume (Gtail R)≤Z) →
    Tendsto (fun R => L R/hotScale lam R) atTop (𝓝 0) →
    ∀ᶠ R : ℝ in atTop,
      let F := Gcold R+Gtail R+(p R+exactFiller lam R b)
      moment 0 F=moment 0 g ∧ moment 2 F=moment 2 g ∧ (∀ v,0<F v) ∧
      ∃ u : ℝ→Vel→ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0,
        k*b₀*hotScale lam R/4<(relativeEntropy volume (u t) g-relativeEntropy volume F g)/t := by
  obtain ⟨δ,lam,k,hδ,hδΓ,hlam,hk,hmain⟩ := constant_thermostat_repaired_tail_dini he he1 hΓ u₀
  refine ⟨δ,lam,k,hδ,hδΓ,hlam,hk,?_⟩
  intro W C D T b₀ H Z a hW hC hD hT hb₀ hH hZ hTail g ρ₀ ρ₁ b B hg h₀ h₁
    hb hm₀ hm₁ hE hg0 hb0 hb1 hCost p Gcold Gtail L hData hWeights hSmall
  obtain ⟨R₀,hR₀⟩ := hmain hW hC hD
  have hp : ∀ᶠ R : ℝ in atTop, ThirdMomentProfile (p R) ∧ (∀ v,0≤p R v) ∧
      (∀ v,p R v≠0 → ‖v‖≤R+1) ∧ (∫ v,p R v)=Real.exp (-lam*R) :=
    hData.mono (fun R d => ⟨d.hotProfile,d.hot_nonnegative,fun v h => (d.hot_support v h).2,d.hot_mass⟩)
  have hbgt := exact_tail_budgets hlam (show 0≤(32*T)*physicalArea.real univ by
    exact mul_nonneg (mul_nonneg (by norm_num) hT) ENNReal.toReal_nonneg) hk hb₀ hH hZ hTail
    p (fun R => Gcold R+Gtail R) Gtail b L hb hb0 hp hWeights hSmall
  filter_upwards [eventually_ge_atTop R₀,eventually_gt_atTop (0:ℝ),hData,hbgt] with R hR hRpos d bu
  let Filler := exactFiller lam R b
  let F := Gcold R+Gtail R+(p R+Filler)
  let P := p R+Filler
  have hFiller : ThirdMomentProfile Filler := (hb.dilate _ hRpos).smul _
  have hS : 0<hotScale lam R := by unfold hotScale; positivity
  have hmS : R^2*(∫ v,p R v)=hotScale lam R := by rw [d.hot_mass,hotScale,mul_comm]
  obtain ⟨hFpos,hφ,hEnv,hIn,hCold,hBase⟩ := d.data
  obtain ⟨hf1,hf2,hf3,hf4⟩ := bu
  rw [← hmS] at hf1 hf2 hf3 hf4 hS
  have hEnd := hR₀ (a:=a) hR hRpos d.hotProfile hFiller d.coldProfile d.farProfile
    hT hb₀ hS d.hot_nonnegative d.cold_nonnegative d.far_nonnegative hg0 hFpos hφ hEnv
    d.hot_support d.cold_support (exactFiller_floor lam R hRpos b hb1) hCost hIn hCold
    d.cold_mass hf1 hf2 hf3 hf4 hBase d.weak_solution
  have hPF : ThirdMomentProfile P := d.hotProfile.add hFiller
  have hP0 : moment 0 P≠0 := by
    have hBn : 0≤∫ v, Filler v := integral_nonneg fun v => by
      rw [show Filler v=Real.exp (-2*lam*R)*b (R⁻¹ • v) from exactFiller_apply lam R hRpos b v]
      exact mul_nonneg (Real.exp_pos _).le (hb0 _)
    have hM : moment 0 P=Real.exp (-lam*R)+(∫ v,Filler v) := by
      change moment 0 (p R+Filler)=_
      rw [moment_add d.hotProfile hFiller (by decide : 0≤3),moment_zero,moment_zero,d.hot_mass]
    rw [hM]
    exact (add_pos_of_pos_of_nonneg (Real.exp_pos _) hBn).ne'
  obtain ⟨hM0,hM2⟩ := corrected_background_actual_moments hg h₀ h₁ hPF hm₀ hm₁ hE hP0
  have hFeq : F=correctedBackground g ρ₀ ρ₁ P+P := by
    dsimp only [F,P,Filler]
    rw [d.corrected]
  rw [hmS] at hEnd
  have h0F : moment 0 F=moment 0 g := by rw [hFeq,hM0]
  have h2F : moment 2 F=moment 2 g := by rw [hFeq,hM2]
  exact ⟨h0F,h2F,hFpos,hEnd⟩

end GranularLocal
