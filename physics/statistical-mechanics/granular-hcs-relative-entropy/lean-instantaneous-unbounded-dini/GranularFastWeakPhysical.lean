import GranularFastMain
open Set Filter MeasureTheory
open scoped Topology Interval
namespace GranularLocal

noncomputable def eulerLogFunctional (F g : Vel→ℝ) : ℝ :=
  ∫ v, F v * (fderiv ℝ (testLog F g) v) v

theorem euler_log_density_identity {F g B : Vel→ℝ}
    (hF : Differentiable ℝ F) (hg : Differentiable ℝ g)
    (hF0 : ∀ v,0<F v) (hg0 : ∀ v,0<g v)
    (hB : ∀ v, B v= -(fderiv ℝ (fun w=>Real.log (g w)) v) v) (v : Vel) :
    F v*(fderiv ℝ (testLog F g) v) v =
      (fderiv ℝ (F-g) v) v+(F v-g v)*B v := by
  have htest : testLog F g = (fun w=>Real.log (F w))-(fun w=>Real.log (g w)) := by
    funext w
    unfold testLog
    exact Real.log_div (hF0 w).ne' (hg0 w).ne'
  have hp := (hF v).hasFDerivAt.log (hF0 v).ne'
  have hq := (hg v).hasFDerivAt.log (hg0 v).ne'
  have hsub := (hF v).hasFDerivAt.sub (hg v).hasFDerivAt
  rw [htest,(hp.sub hq).fderiv,hsub.fderiv,hB,hq.fderiv]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  field_simp [(hF0 v).ne',(hg0 v).ne']; ring

theorem euler_log_drift_identification {F g B : Vel→ℝ}
    (hF : Differentiable ℝ F) (hg : Differentiable ℝ g)
    (hF0 : ∀ v,0<F v) (hg0 : ∀ v,0<g v)
    (hB : ∀ v, B v= -(fderiv ℝ (fun w=>Real.log (g w)) v) v)
    (hMass : ∫ v,F v-g v = 0)
    (hD : Integrable (fun v=>(fderiv ℝ (F-g) v) v) volume)
    (hBD : Integrable (fun v=>(F v-g v)*B v) volume)
    (hIBP : (∫ v,(fderiv ℝ (F-g) v) v) = -3*(∫ v,F v-g v)) :
    eulerLogFunctional F g=driftFunctional F g B := by
  unfold eulerLogFunctional driftFunctional
  simp_rw [euler_log_density_identity hF hg hF0 hg0 hB]
  rw [show (∫ v,(fderiv ℝ (F-g) v) v+(F v-g v)*B v)=_ from integral_add hD hBD,
    hIBP,hMass,mul_zero,zero_add]

noncomputable def normalizedWeakRate (σ : Measure Impact) (e : ℝ)
    (X φ : Vel→ℝ) : ℝ :=
  collisionWeak σ volume e X φ+cooling e X*(∫ v,X v*(fderiv ℝ φ v) v)

/-- The actual normalized weak (fixed log-test) evolution. The scalar
integrand is the physical collision and instantaneous cooling rate, not
any entropy difference quotient. No chain rule for entropy is assumed. -/
def PhysicalFixedLogHistory (σ : Measure Impact) (e : ℝ)
    (F g : Vel→ℝ) (u : ℝ→Vel→ℝ) : Prop :=
  let ψ := testLog F g
  let c := fun t=>normalizedWeakRate σ e (u t) ψ
  u 0=F ∧ Measurable c ∧ ContinuousWithinAt c (Ici 0) 0 ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0, (∫ v, (u t v-F v)*ψ v)=∫ s in 0..t, c s) ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v,0≤u t v) ∧
    Integrable (fun v => entropyDensity (g v) (F v)) volume ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0, Integrable (fun v => entropyDensity (g v) (u t v)) volume) ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0, Integrable (fun v => (u t v-F v)*ψ v) volume)

theorem physical_history_to_local_test {σ : Measure Impact} {e : ℝ} {F g B : Vel→ℝ}
    {u : ℝ → Vel → ℝ} (h : PhysicalFixedLogHistory σ e F g u)
    (hEq : eulerLogFunctional F g = driftFunctional F g B) :
    u 0=F ∧ LocalWeakLogHistory F g (entropyProduction σ e F g B) u := by
  rcases h with ⟨h0,hM,hC,hEqn,hPos,hI,hIt,hTest⟩
  refine ⟨h0,⟨fun t=>normalizedWeakRate σ e (u t) (testLog F g),?_,hM,hC,hEqn,hPos,hI,hIt,hTest⟩⟩
  change normalizedWeakRate σ e (u 0) (testLog F g) = _
  rw [h0]
  change collisionWeak σ volume e F (testLog F g)+cooling e F*eulerLogFunctional F g = _
  rw [hEq]
  rfl

/-- Part I §§4–5, with actual physical weak rate and exact compact divergence
inputs, rather than a hypothesis about the initial entropy derivative. -/
theorem actual_instantaneous_granular_unbounded_dini
    (σ : Measure Impact) [IsFiniteMeasure σ] {e : ℝ} (he : 0<e) (he1 : e<1)
    (H : ActualFastHCSSeed σ e)
    (hWeak : ∀ (ε : ℝ) (j : ℕ), 0<ε → ε*H.Qχ≤1/4 →
      let F := fastTrial (H.g+ε•H.χ) H.ρ₀ H.ρ₁ H.η j
      (∀ v,0<F v) → ∃ u, PhysicalFixedLogHistory σ e F H.g u)
    (hCompactDiv : ∀ (ε : ℝ) (j : ℕ), 0<ε → ε*H.Qχ≤1/4 →
      let F := fastTrial (H.g+ε•H.χ) H.ρ₀ H.ρ₁ H.η j
      Integrable (fun v=>(fderiv ℝ (F-H.g) v) v) volume ∧
      (∫ v,(fderiv ℝ (F-H.g) v) v) = -3*(∫ v,F v-H.g v)) :
    ∀ ζ>0, ∀ Λ>0, ∃ (ε : ℝ) (j : ℕ) (F : Vel→ℝ) (u : ℝ→Vel→ℝ),
      0<ε ∧ F=fastTrial (H.g+ε•H.χ) H.ρ₀ H.ρ₁ H.η j ∧ u 0=F ∧
      (∀ v,0<F v) ∧ ContDiff ℝ ⊤ F ∧ RadialOnVelocity F ∧
      (∃ r : ℝ, ∀ v,r≤‖v‖ → F v=H.g v) ∧
      moment 0 F=1 ∧ moment 2 F=3/2 ∧ (∫ v : Vel,F v • v)=0 ∧
      relativeEntropy volume F H.g<ζ ∧
      (∀ᶠ τ : ℝ in 𝓝[>] 0, Λ<(relativeEntropy volume (u τ) H.g-relativeEntropy volume F H.g)/τ) := by
  apply physical_instantaneous_arbitrarily_large_entropy_dini σ he he1 H
  intro ε j hε hsmall F hF0
  let f := H.g+ε•H.χ
  have hG0 v : 0<H.g v := (mul_pos H.gLowerPos (Real.exp_pos _)).trans_le (H.lowerTail v)
  obtain ⟨u,hu⟩ := hWeak ε j hε hsmall hF0
  obtain ⟨hD,hI⟩ := hCompactDiv ε j hε hsmall
  have hf := H.gProfile.add (H.seedProfile.smul ε)
  have hF : ThirdMomentProfile F := fast_trial_profile hf H.correction0Profile H.correction1Profile H.shellProfile j
  have hM : ∫ v,F v-H.g v=0 := by
    rw [integral_sub (density_integrable hF) (density_integrable H.gProfile)]
    change (∫ v,F v)-(∫ v,H.g v)=0
    rw [←moment_zero, ←moment_zero]
    have hm := (repairedTrial_moments hf H.correction0Profile H.correction1Profile H.shellProfile
      H.correction0Mass H.correction1Mass H.shellMass H.correctionEnergyOrder
      (fastR j) (fastN j) (fastR_pos j)).1
    change moment 0 F=moment 0 f at hm
    rw [hm,moment_add H.gProfile (H.seedProfile.smul ε) (by decide),moment_smul,H.seedMass]
    ring
  obtain ⟨hSm,_,_⟩ := smooth_repaired_radial H.gSmooth H.seedSmooth H.correction0Smooth
    H.correction1Smooth H.shellSmooth H.gRadial H.seedRadial H.correction0Radial H.correction1Radial
    H.shellRadial (fastR j) (fastN j/ε) ε (fastR_pos j) H.seedSupport H.correction0Support H.correction1Support
    H.shellSupport
  rw [div_mul_cancel₀ _ hε.ne'] at hSm
  have hBD : Integrable (fun v=>(F v-H.g v)*H.B v) volume := by
    have hi := (((H.signalInt.const_mul ε).add (H.correction0Drift.const_mul
      (γ₀ H.ρ₀ H.ρ₁ H.η (fastR j) (fastN j)))).add (H.correction1Drift.const_mul
      (γ₁ H.ρ₀ H.ρ₁ H.η (fastR j) (fastN j)))).add
      (((H.shellIBP _ (one_le_fastR j)).1).const_mul (fastMass j))
    refine hi.congr (ae_of_all _ (fun v=>?_))
    change _ = (fastTrial f H.ρ₀ H.ρ₁ H.η j v-H.g v)*H.B v
    rw [fast_trial_decompose]
    simp [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hA := euler_log_drift_identification (F:=F) (hSm.differentiable (by simp))
    (H.gSmooth.differentiable (by simp)) hF0 hG0 H.actualScore hM hD hBD hI
  exact ⟨u,physical_history_to_local_test hu hA⟩

end GranularLocal
