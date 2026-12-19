import GranularCartesianSobolev
import GranularNamedHistory
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace GranularLocal

noncomputable def explicitPartIIIBump (x : ℝ) : ℝ := Real.smoothTransition (x*(1-x))

theorem actual_shell_bump_exists : ShellBump explicitPartIIIBump := by
  refine ⟨Real.smoothTransition.contDiff.comp (by fun_prop),
    fun x=>Real.smoothTransition.nonneg _,?_,?_⟩
  · intro x hx
    unfold explicitPartIIIBump
    apply Real.smoothTransition.zero_of_nonpos
    by_cases hy : x≤0
    · exact mul_nonpos_of_nonpos_of_nonneg hy (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge hy) (by
        have h := show ¬(0<x ∧ x<1) from hx
        exact sub_nonpos.mpr (le_of_not_gt (fun hlt=>h ⟨lt_of_not_ge hy,hlt⟩)))
  · exact ⟨1/2,by norm_num [mem_Ioo], Real.smoothTransition.pos_of_pos (by norm_num)⟩

lemma smooth_compact_third {f : Vel→ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    ThirdMomentProfile f := by
  refine ⟨hc.measurable,?_⟩
  unfold thirdMomentIntegrable
  exact (hc.abs.mul (continuous_const.add (continuous_norm.pow 3))).integrable_of_hasCompactSupport
    hs.abs.mul_right

lemma nonzero_actual_tail_mass {φ : ℝ→ℝ} (hφ : ShellBump φ) (u : UnitSphere)
    {lam R : ℝ} (hR : 1≤R) {b : Vel→ℝ} (hb : ContDiff ℝ (↑(⊤:ℕ∞)) b)
    (hbz : ∀ x : Vel,3≤‖x‖→b x=0) (hb0 : ∀ x,0≤b x) :
    0<moment 0 (actualPartIIITail φ b lam R) := by
  have hfC := (filler_smooth lam hR hb).continuous
  have hfS : HasCompactSupport (exactFiller lam R b) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Vel) (3*R))
      (fun _ h => by apply not_imp_not.mp (fun h' => not_not_intro (filler_support lam hR hbz h')) h)
  have hHC := (hot_shell_smooth hφ hR lam).continuous
  have hHS : HasCompactSupport (normalizedHotShell φ lam R) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Vel) (3*R))
      (fun _ h => by apply not_imp_not.mp (fun h' => not_not_intro (hot_shell_support hφ hR lam h')) h)
  have hF : 0≤moment 0 (exactFiller lam R b) := by
    rw [moment_zero]
    exact integral_nonneg (fun x=>by
      rw [exactFiller_apply lam R (zero_lt_one.trans_le hR)]; exact mul_nonneg (Real.exp_nonneg _) (hb0 (R⁻¹ • x)))
  unfold actualPartIIITail
  rw [moment_add (smooth_compact_third hHC hHS) (smooth_compact_third hfC hfS) (by norm_num),
      actual_normalized_shell_mass hφ u hR]
  exact add_pos_of_pos_of_nonneg (Real.exp_pos _) hF

lemma actual_partIII_initial_readout {g b ρ₀ ρ₁ Gcold Gtail : Vel→ℝ} {φ : ℝ→ℝ}
    (hφ : ShellBump φ) (u : UnitSphere) {lam R : ℝ} (hR : 1≤R)
    (hb : ContDiff ℝ (↑(⊤:ℕ∞)) b) (hbz : ∀ x : Vel,3≤‖x‖→b x=0) (hb0 : ∀ x,0≤b x)
    (hc : Gcold+Gtail=correctedBackground g ρ₀ ρ₁ (actualPartIIITail φ b lam R)) :
    Gcold+Gtail+actualPartIIITail φ b lam R=physicalPartIIIInitial g φ b ρ₀ ρ₁ lam R := by
  rw [hc,corrected_background_explicit (nonzero_actual_tail_mass hφ u hR hb hbz hb0).ne']
  unfold physicalPartIIIInitial physicalPartIIIDifference
  rw [add_assoc]

set_option maxHeartbeats 650000 in
theorem actual_partIII_same_thermostat_sequence
    {e Γ : ℝ} (he : 0≤e) (he1 : e≤1) (hΓ : 0<Γ) (u₀ : UnitSphere) :
    ∃ δ lam k : ℝ,0<δ ∧ δ<Γ ∧ 0<lam ∧ 0<k ∧
    ∀ {W C D T b₀ H Z a : ℝ}, 0≤W → 0≤C → 0≤D → 0≤T → 0<b₀ →
      0≤H → 0≤Z → 5*((32*T)*physicalArea.real univ)*Z≤k*b₀/8 →
    ∀ {g ρ₀ ρ₁ b B : Vel→ℝ},
    ThirdMomentProfile g → ThirdMomentProfile ρ₀ → ThirdMomentProfile ρ₁ → ThirdMomentProfile b →
    moment 0 g=1 → moment 0 ρ₀=1 → moment 0 ρ₁=1 → moment 2 ρ₀<moment 2 ρ₁ →
    (∀ v,0<g v) → (∀ v,0≤b v) → (∀ v,‖v‖≤2 → b v=1) →
    (∀ x,(Γ-δ)*‖x‖-C≤ -Real.log (g x)) →
    ContDiff ℝ (↑(⊤:ℕ∞)) g → ContDiff ℝ (↑(⊤:ℕ∞)) b → (∀ x : Vel,3≤‖x‖→b x=0) →
    SmoothCoreBump ρ₀ → SmoothCoreBump ρ₁ →
    RadialDensity g → RadialDensity b → RadialDensity ρ₀ → RadialDensity ρ₁ →
    ∀ (φ : ℝ→ℝ), ShellBump φ →
    ∀ (Gcold Gtail : ℝ→Vel→ℝ) (L : ℝ→ℝ),
    (∀ᶠ R : ℝ in atTop, ConstantTailData e a Γ δ lam W C D T b₀ R
      g ρ₀ ρ₁ b B (normalizedHotShell φ lam R) (Gcold R) (Gtail R) (L R)) →
    (∀ᶠ R : ℝ in atTop, weightedNorm volume (Gcold R+Gtail R)≤H ∧
      weightedNorm volume (Gtail R)≤Z) →
    Tendsto (fun R => L R/hotScale lam R) atTop (𝓝 0) →
    ∃ s>0,
      Tendsto (fun R=>weightedExpDifference s (physicalPartIIIDifference φ b ρ₀ ρ₁ lam R)) atTop (𝓝 0) ∧
      (∀ j,Tendsto (fun R=>cartesianSobolevSize j (physicalPartIIIDifference φ b ρ₀ ρ₁ lam R)) atTop (𝓝 0)) ∧
      Tendsto (fun R=>relativeEntropy volume (physicalPartIIIInitial g φ b ρ₀ ρ₁ lam R) g) atTop (𝓝 0) ∧
      (∀ᶠ R : ℝ in atTop,
        let F := physicalPartIIIInitial g φ b ρ₀ ρ₁ lam R
        ContDiff ℝ (↑(⊤:ℕ∞)) F ∧ HasCompactSupport (F-g) ∧ RadialDensity F ∧
        (∫ v : Vel,F v • v)=0 ∧ moment 0 F=1 ∧ moment 2 F=moment 2 g ∧
        (∀ v,0<F v) ∧ ∃ hist : ℝ→Vel→ℝ, LocalWeakLogHistory F g
          (collisionWeak physicalImpact volume e F (testLog F g)+a*driftFunctional F g B) hist ∧
          ∀ᶠ t : ℝ in 𝓝[>] 0,
        k*b₀*hotScale lam R/4<(relativeEntropy volume (hist t) g-relativeEntropy volume F g)/t) := by
  obtain ⟨δ,lam,k,hδ,hδΓ,hlam,hk,hmain⟩ :=
    constant_gaussian_thermostat_named_entropy_history he he1 hΓ u₀
  refine ⟨δ,lam,k,hδ,hδΓ,hlam,hk,?_⟩
  intro W C D T b₀ H Z a hW hC hD hT hb₀ hH hZ hTail g ρ₀ ρ₁ b B hg h₀ h₁ hb
    hmg hm₀ hm₁ hE hg0 hb0 hb1 hCost hgS hbS hbz hr₀ hr₁ hgR hbR h₀R h₁R φ hφ Gcold Gtail L hData hWeights hL
  obtain ⟨s,hs,hExp,hSob⟩ := actual_partIII_spatial_proximity hφ u₀ hlam hbS hbz hr₀ hr₁ hE
  let F := physicalPartIIIInitial g φ b ρ₀ ρ₁ lam
  let Δ := physicalPartIIIDifference φ b ρ₀ ρ₁ lam
  let P := actualPartIIITail φ b lam
  have hEq : ∀ᶠ R : ℝ in atTop, Gcold R+Gtail R+P R=F R := by
    filter_upwards [hData,eventually_ge_atTop (1:ℝ)] with R hRd hR
    exact actual_partIII_initial_readout hφ u₀ hR hbS hbz hb0 hRd.corrected
  have hcpt (R : ℝ) (hR : 1≤R) : HasCompactSupport (Δ R) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:Vel) (max 3 (max hr₀.radius hr₁.radius)*R))
    intro x hx
    by_contra h
    exact hx (physical_partIII_diff_support hφ hR hbz hr₀ hr₁ x h)
  have hEntropy : Tendsto (fun R=>relativeEntropy volume (F R) g) atTop (𝓝 0) := by
    apply entropy_proximity_from_weighted hgS.continuous hg0 Δ hs hExp hT
    filter_upwards [hData,hEq,eventually_ge_atTop (1:ℝ)] with R hRd heq hR
    refine ⟨(physical_partIII_diff_smooth hφ hR hbS hr₀ hr₁).continuous,hcpt R hR,?_⟩
    change (∀ v,0<F R v) ∧ ∀ v,|testLog (F R) g v|≤T*(1+‖v‖)
    rw [←heq]
    exact ⟨hRd.data.1,hRd.data.2.2.1⟩
  have hCoord := actual_partIII_cartesian_sobolev Δ
    ((eventually_ge_atTop (1:ℝ)).mono (fun R hR=>⟨physical_partIII_diff_smooth hφ hR hbS hr₀ hr₁,hcpt R hR⟩)) hSob
  refine ⟨s,hs,hExp,hCoord,hEntropy,?_⟩
  have hSlope := hmain hW hC hD hT hb₀ hH hZ hTail hg h₀ h₁ hb hm₀ hm₁ hE hg0 hb0 hb1 hCost
    (normalizedHotShell φ lam) Gcold Gtail L hData hWeights hL
  filter_upwards [hSlope,hEq,eventually_ge_atTop (1:ℝ)] with R hS heq hR
  change _ at hS
  rw [show Gcold R+Gtail R+(normalizedHotShell φ lam R+exactFiller lam R b)=F R from heq] at hS
  have hF := physical_partIII_radial hgR hbR h₀R h₁R φ lam hR
  refine ⟨hgS.add (physical_partIII_diff_smooth hφ hR hbS hr₀ hr₁),?_,hF,radial_density_zero_momentum hF,
    hS.1.trans hmg,hS.2.1,hS.2.2.1,hS.2.2.2⟩
  have hdiff : F R-g=Δ R := by ext x; change g x+Δ R x-g x=Δ R x; ring
  change HasCompactSupport (F R-g)
  rw [hdiff]
  exact hcpt R hR

end GranularLocal
