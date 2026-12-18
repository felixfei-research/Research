import GranularWeakEvolution

open Filter Set MeasureTheory
open scoped Topology
namespace GranularLocal
theorem choose_shell_amplitude {e C₀ : ℝ} (he : 0≤e) (he1 : e<1) (hC : 0≤C₀)
    {η : Vel→ℝ} (hη : ThirdMomentProfile η) (hN : ∀ v,0≤η v)
    (hS : ∀ v,‖v‖<1 → η v=0) (hMass : moment 0 η=1) :
    ∃ M : ℝ, 0<M ∧ C₀+1<(collisionConstant e/(3/2))*M*thirdMom η := by
  have hη' : ∫ v, η v = 1 := (moment_zero η).symm.trans hMass
  have hcompare : ∀ v,η v≤η v*‖v‖^3 := by
    intro v
    by_cases hv : ‖v‖<1
    · simp [hS v hv]
    · exact le_mul_of_one_le_right (hN v) (one_le_pow₀ (le_of_not_gt hv))
  have ht : 1≤thirdMom η := by
    rw [←hη']
    exact integral_mono (density_integrable hη) (moment_integrable hη (by decide : 3≤3)) hcompare
  have hC' : 0<collisionConstant e := by
    unfold collisionConstant
    have hprod := mul_pos (sub_pos.mpr he1) (show 0<1+e by linarith)
    have hsub : 0<1-e^2 := by nlinarith only [hprod]
    positivity
  let d := (collisionConstant e/(3/2))*thirdMom η
  have hd : 0<d := mul_pos (div_pos hC' (by norm_num)) (by linarith)
  refine ⟨(C₀+2)/d,div_pos (by linarith) hd,?_⟩
  rw [mul_right_comm, ← show d = (collisionConstant e / (3/2))*thirdMom η from rfl,
    mul_div_cancel₀ _ hd.ne']
  linarith

set_option maxHeartbeats 500000 in
theorem repaired_shell_positive_right_dini (σ : Measure Impact) [IsFiniteMeasure σ]
    {e : ℝ} (he : 0≤e) (he1 : e≤1)
    (R : ℕ→ℝ) (hR : ∀ j,1≤R j) (hRt : Tendsto R atTop atTop)
    {f g ρ₀ ρ₁ η B : Vel→ℝ} (hf : ThirdMomentProfile f)
    (h₀ : ThirdMomentProfile ρ₀) (h₁ : ThirdMomentProfile ρ₁)
    (hη : ThirdMomentProfile η) (hgm : Measurable g)
    (hN : ∀ v,0≤η v) (hS : ∀ v,‖v‖<1 → η v=0)
    (hMass : (∫ v, f v)=1) (M ε : ℝ)
    {c K U D : ℝ} (hc : 0<c) (hK : 0≤K) (hU : 0<U) (hD : 0≤D)
    (hg : ∀ v,c*Real.exp (-K*‖v‖)≤g v)
    (hfBounds : ∀ v,(1/2)*g v≤f v ∧ f v≤U)
    (htrial : ∀ j v,(1/2)*g v≤repairedTrial f ρ₀ ρ₁ η (R j) (M*ε) v ∧
      repairedTrial f ρ₀ ρ₁ η (R j) (M*ε) v≤U)
    (hbase : Integrable (fun v => (f v-g v)*B v) volume)
    (h0 : Integrable (fun v => ρ₀ v*B v) volume)
    (h1 : Integrable (fun v => ρ₁ v*B v) volume)
    (hShell : ∀ j, Integrable (fun v => dilate (R j) η v*B v) volume)
    (hTail : ∀ j, |∫ v, dilate (R j) η v*B v|≤D*(1+R j))
    (hε : 0<ε) {C₀ : ℝ}
    (hSignal : driftFunctional f g B=ε)
    (hBaseline : -C₀*ε^2≤entropyProduction σ e f g B)
    (hAmplify : C₀+1<(collisionConstant e/(3/2))*M*thirdMom η)
    (hm₀ : moment 0 ρ₀=1) (hm₁ : moment 0 ρ₁=1) (hmη : moment 0 η=1)
    (hE : moment 2 ρ₀<moment 2 ρ₁)
    (history : ∀ j, ∃ u : ℝ→Vel→ℝ, LocalWeakLogHistory
      (repairedTrial f ρ₀ ρ₁ η (R j) (M*ε)) g
      (entropyProduction σ e (repairedTrial f ρ₀ ρ₁ η (R j) (M*ε)) g B) u) :
    ∀ᶠ j in atTop, ∃ u : ℝ→Vel→ℝ,
      let F := repairedTrial f ρ₀ ρ₁ η (R j) (M*ε)
      moment 0 F=1 ∧ moment 2 F=moment 2 f ∧
        (∀ v,0<F v) ∧ (∀ᶠ t : ℝ in 𝓝[>] 0,
          ε^2/2<(relativeEntropy volume (u t) g-relativeEntropy volume F g)/t) := by
  have ht := shell_entropy_production_S8 σ he he1 R hR hRt hf h₀ h₁ hη hgm
     hN hS hMass (M*ε) hc hK hU hD hg hfBounds htrial hbase h0 h1 hShell hTail
  have hpositive : ε^2/2<entropyProduction σ e f g B+
      (collisionConstant e/(3/2))*(M*ε)*thirdMom η*driftFunctional f g B := by
    rw [hSignal]
    have hp := mul_lt_mul_of_pos_right hAmplify (sq_pos_of_pos hε)
    have hb : (0:ℝ)<ε^2 := sq_pos_of_pos hε
    ring_nf at hp hBaseline hb ⊢
    linarith only [hp,hBaseline,hb]
  filter_upwards [ht.eventually_const_lt hpositive] with j hj
  let F := repairedTrial f ρ₀ ρ₁ η (R j) (M*ε)
  have hg0 v : 0<g v := (show 0<c*Real.exp (-K*‖v‖) by positivity).trans_le (hg v)
  have hF0 v : 0<F v := (mul_pos (by norm_num) (hg0 v)).trans_le (htrial j v).1
  obtain ⟨hMass',hEnergy'⟩ := repairedTrial_moments hf h₀ h₁ hη hm₀ hm₁ hmη hE
    (R j) (M*ε) (zero_lt_one.trans_le (hR j))
  obtain ⟨u,hu⟩ := history j
  rw [moment_zero f,hMass] at hMass'
  exact ⟨u,hMass',hEnergy',hF0,localWeakLogHistory_dini hg0 hF0 hu _ hj⟩

end GranularLocal
