import GranularFastPhysicalShell

open Set Filter MeasureTheory
open scoped Topology
namespace GranularLocal

structure ActualFastHCSSeed (σ : Measure Impact) (e : ℝ) where
  g : Vel→ℝ
  χ : Vel→ℝ
  ρ₀ : Vel→ℝ
  ρ₁ : Vel→ℝ
  η : Vel→ℝ
  B : Vel→ℝ
  gProfile : ThirdMomentProfile g
  seedProfile : ThirdMomentProfile χ
  correction0Profile : ThirdMomentProfile ρ₀
  correction1Profile : ThirdMomentProfile ρ₁
  shellProfile : ThirdMomentProfile η
  gSmooth : ContDiff ℝ ⊤ g
  seedSmooth : ContDiff ℝ ⊤ χ
  correction0Smooth : ContDiff ℝ ⊤ ρ₀
  correction1Smooth : ContDiff ℝ ⊤ ρ₁
  shellSmooth : ContDiff ℝ ⊤ η
  gRadial : RadialOnVelocity g
  seedRadial : RadialOnVelocity χ
  correction0Radial : RadialOnVelocity ρ₀
  correction1Radial : RadialOnVelocity ρ₁
  shellRadial : RadialOnVelocity η
  innerRadius : ℝ
  shellRadius : ℝ
  seedSupport : ∀ v, innerRadius ≤ ‖v‖ → χ v=0
  correction0Support : ∀ v, innerRadius ≤ ‖v‖ → ρ₀ v=0
  correction1Support : ∀ v, innerRadius ≤ ‖v‖ → ρ₁ v=0
  shellSupport : ∀ v, shellRadius ≤ ‖v‖ → η v=0
  shellAway : ∀ v, ‖v‖<1 → η v=0
  gMass : moment 0 g=1
  gEnergy : moment 2 g=3/2
  seedMass : moment 0 χ=0
  seedEnergy : moment 2 χ=0
  correction0Mass : moment 0 ρ₀=1
  correction1Mass : moment 0 ρ₁=1
  shellMass : moment 0 η=1
  correctionEnergyOrder : moment 2 ρ₀<moment 2 ρ₁
  signalInt : Integrable (fun v => χ v*B v) volume
  signalOne : (∫ v, χ v*B v)=1
  correction0Drift : Integrable (fun v => ρ₀ v*B v) volume
  correction1Drift : Integrable (fun v => ρ₁ v*B v) volume
  gLower : ℝ
  tailExp : ℝ
  gLowerPos : 0<gLower
  tailExpNonneg : 0≤tailExp
  lowerTail : ∀ v, gLower*Real.exp (-tailExp*‖v‖)≤g v
  U_g : ℝ
  U_η : ℝ
  gUpperPos : 0<U_g
  shellUpperNonneg : 0≤U_η
  gUpper : ∀ v, g v≤U_g
  shellBounds : ∀ v, 0≤η v ∧ η v≤U_η
  Qχ : ℝ
  Q₀ : ℝ
  Q₁ : ℝ
  QχNonneg : 0≤Qχ
  Q₀Nonneg : 0≤Q₀
  Q₁Nonneg : 0≤Q₁
  seedBound : ∀ v, |χ v|≤Qχ*g v
  repair0Bound : ∀ v, |ρ₀ v|≤Q₀*g v
  repair1Bound : ∀ v, |ρ₁ v|≤Q₁*g v
  actualScore : ∀ v, B v = -(fderiv ℝ (fun w=>Real.log (g w)) v) v
  stationary : ∀ φ : Vel→ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ →
    collisionWeak σ volume e g φ + cooling e g*(∫ v,g v*(fderiv ℝ φ v) v)=0
  shellScoreOutside : ∀ v,2<‖v‖ → shellScore η v=0
  shellScoreProfile : ThirdMomentProfile (shellScore η)
  shellIBP : ∀ R≥1,
    Integrable (fun v=>dilate R η v*B v) volume ∧
    (∫ v,dilate R η v*B v) = ∫ v,Real.log (g v)*dilate R (shellScore η) v

set_option maxHeartbeats 900000 in
theorem physical_instantaneous_arbitrarily_large_entropy_dini
    (σ : Measure Impact) [IsFiniteMeasure σ] {e : ℝ} (he : 0<e) (he1 : e<1)
    (H : ActualFastHCSSeed σ e)
    (weak_history : ∀ (ε : ℝ) (j : ℕ), 0<ε → ε*H.Qχ≤1/4 →
      let F := fastTrial (H.g+ε•H.χ) H.ρ₀ H.ρ₁ H.η j
      (∀ v,0<F v) →
      ∃ u : ℝ→Vel→ℝ, u 0=F ∧ LocalWeakLogHistory F H.g (entropyProduction σ e F H.g H.B) u) :
    ∀ ζ>0, ∀ Λ>0, ∃ (ε : ℝ) (j : ℕ) (F : Vel→ℝ) (u : ℝ→Vel→ℝ),
      0<ε ∧ F=fastTrial (H.g+ε•H.χ) H.ρ₀ H.ρ₁ H.η j ∧ u 0=F ∧
      (∀ v,0<F v) ∧ ContDiff ℝ ⊤ F ∧ RadialOnVelocity F ∧
      (∃ r : ℝ, ∀ v,r≤‖v‖ → F v=H.g v) ∧
      moment 0 F=1 ∧ moment 2 F=3/2 ∧ (∫ v : Vel,F v • v)=0 ∧
      relativeEntropy volume F H.g<ζ ∧
      (∀ᶠ τ : ℝ in 𝓝[>] 0, Λ<(relativeEntropy volume (u τ) H.g-relativeEntropy volume F H.g)/τ) := by
  intro ζ hζ Λ hΛ
  have hg v : 0<H.g v := (mul_pos H.gLowerPos (Real.exp_pos _)).trans_le (H.lowerTail v)
  have hη v := (H.shellBounds v).1
  let Cχ := H.Qχ*(∫ v,|H.χ v|)
  have hCχ : 0≤Cχ := mul_nonneg H.QχNonneg (integral_nonneg fun v=>abs_nonneg (H.χ v))
  obtain ⟨ε,hε,_,hsmall,_,hεζ⟩ :=
    choose_seed_strength (A:=0) (ε₀:=1) hζ (by norm_num) hCχ zero_lt_one H.QχNonneg
  let f := H.g+ε•H.χ
  let F j := fastTrial f H.ρ₀ H.ρ₁ H.η j
  have hf : ThirdMomentProfile f := H.gProfile.add (H.seedProfile.smul ε)
  have hM₀ : moment 0 f=1 := by
    dsimp [f]
    rw [moment_add H.gProfile (H.seedProfile.smul ε) (by decide),
      moment_smul,H.seedMass,H.gMass,mul_zero,add_zero]
  have hE₀ : moment 2 f=3/2 := by
    dsimp [f]
    rw [moment_add H.gProfile (H.seedProfile.smul ε) (by decide),
      moment_smul,H.seedEnergy,H.gEnergy,mul_zero,add_zero]
  have hmFG : (∫ v,f v)=∫ v,H.g v := by rw [←moment_zero,←moment_zero,hM₀,H.gMass]
  have hbase : Integrable (fun v => (f v-H.g v)*H.B v) volume := by
    refine (H.signalInt.const_mul ε).congr (Eventually.of_forall fun v => ?_)
    change ε*(H.χ v*H.B v)=(H.g v+ε*H.χ v-H.g v)*H.B v
    ring
  have hsignal : driftFunctional f H.g H.B=ε := by
    unfold driftFunctional
    calc
      _ = ∫ v, ε*(H.χ v*H.B v) := by
        congr 1
        funext v
        change (H.g v+ε*H.χ v-H.g v)*H.B v=_
        ring
      _ = ε := by rw [integral_const_mul,H.signalOne,mul_one]
  have hEnt : relativeEntropy volume f H.g < ζ :=
    (seed_entropy_small H.gProfile H.seedProfile hg H.QχNonneg hε.le H.seedBound
      (lt_of_le_of_lt hsmall (by norm_num))).trans_lt (by simpa only [Cχ,mul_assoc] using hεζ)
  let U₀ := 2*H.U_g
  let U := U₀+H.U_η+1
  have hU : 0<U := by dsimp [U,U₀]; linarith [H.gUpperPos,H.shellUpperNonneg]
  have hseed (v : Vel) : (3/4)*H.g v≤f v ∧ f v≤U₀ := by
    have ht : |ε*H.χ v|≤(1/4)*H.g v := by
      rw [abs_mul,abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (H.seedBound v) hε.le).trans
        (by simpa only [←mul_assoc] using mul_le_mul_of_nonneg_right hsmall (hg v).le)
    rcases abs_le.mp ht with ⟨hLo,hHi⟩
    change _ ≤ H.g v+ε*H.χ v ∧ H.g v+ε*H.χ v ≤ _
    dsimp [U₀]
    exact ⟨by linarith,by linarith [H.gUpper v,H.gUpperPos]⟩
  have hpos := fast_trial_lower_upper hg H.Q₀Nonneg H.Q₁Nonneg hseed H.shellBounds
    H.shellUpperNonneg H.repair0Bound H.repair1Bound
  obtain ⟨D,hD,htail⟩ := shell_drift_bound_actual H.gLowerPos H.tailExpNonneg
    H.lowerTail H.gUpper H.shellScoreOutside H.shellScoreProfile H.gProfile.meas
    (fun R hR=>(H.shellIBP R hR).2)
  have hdrift := fast_drift_limit f H.g H.ρ₀ H.ρ₁ H.η H.B hbase H.correction0Drift H.correction1Drift
    (fun j=>(H.shellIBP _ (one_le_fastR j)).1) (fun j=>htail _ (one_le_fastR j))
  rw [hsignal] at hdrift
  have hεhalf : ε/2<ε := by linarith
  have hcool := fast_cooling_diverges he he1 hf H.gProfile H.correction0Profile H.correction1Profile
    H.shellProfile (fun v=>(hg v).le) hη ((moment_zero H.g).symm.trans H.gMass)
    (shell_third_moment_positive H.shellProfile hη H.shellAway H.shellMass)
    (hpos.mono (fun j hj v=>(hj v).1))
  have hB : ∀ v, (1/2)*H.g v≤f v ∧ f v≤U := fun v =>
    ⟨by linarith [(hseed v).1,hg v],(hseed v).2.trans (by dsimp [U]; linarith [H.shellUpperNonneg])⟩
  have htEnt := fast_entropy_limit hf H.gProfile H.correction0Profile H.correction1Profile H.shellProfile
    hmFG hη H.shellAway H.correction0Mass H.correction1Mass H.shellMass H.correctionEnergyOrder
    H.gLowerPos H.tailExpNonneg hU H.lowerTail hB (hpos.mono (fun j hj v=>⟨(hj v).2.2,(hj v).2.1⟩))
  let A := |Real.log (1/2)|+|Real.log (U/H.gLower)|+H.tailExp
  let C := 16*A*σ.real univ*(5/2)^2
  have hA : 0≤A := by dsimp [A]; linarith [H.tailExpNonneg,abs_nonneg (Real.log (1/2:ℝ)),abs_nonneg (Real.log (U/H.gLower))]
  have hC : 0≤C := by dsimp [C]; positivity
  have hK : 0<(Λ+C)/(ε/2) := div_pos (add_pos_of_pos_of_nonneg hΛ hC) (by positivity)
  obtain ⟨j,hjPos,hjE,hjDrift,hjCool⟩ :=
    (hpos.and ((htEnt.eventually_lt_const hEnt).and
      ((hdrift.eventually_const_lt hεhalf).and (hcool.eventually_gt_atTop ((Λ+C)/(ε/2)))))).exists
  have hF0 v : 0<F j v := (mul_pos (by norm_num) (hg v)).trans_le (hjPos v).2.2
  have hFp : ThirdMomentProfile (F j) := fast_trial_profile hf H.correction0Profile H.correction1Profile H.shellProfile j
  have hMoment := repairedTrial_moments hf H.correction0Profile H.correction1Profile H.shellProfile
    H.correction0Mass H.correction1Mass H.shellMass H.correctionEnergyOrder (fastR j) (fastN j) (fastR_pos j)
  have hm0 : moment 0 (F j)=1 := hMoment.1.trans hM₀
  have hm2 : moment 2 (F j)=3/2 := hMoment.2.trans hE₀
  have hw : weightedNorm volume (F j)=5/2 := by
    rw [weightedNorm_actual_mass_energy hFp (fun v=>(hF0 v).le),hm0,hm2]
    norm_num
  have hcollision := physical_direct_term_bound (σ:=σ) he.le he1.le hA hFp
    ((hFp.meas.div H.gProfile.meas).log : Measurable (testLog (F j) H.g))
    (log_envelope_of_exponential_tail H.gLowerPos H.tailExpNonneg hU H.lowerTail
      (fun v=>⟨(hjPos v).2.2,(hjPos v).2.1⟩))
  rw [hw] at hcollision
  have hCoolPos : 0<cooling e (F j) := hK.trans hjCool
  have hP := mul_lt_mul_of_pos_left hjDrift hCoolPos
  have hQ := (div_lt_iff₀ (show 0<ε/2 by positivity)).mp hjCool
  have hΓ : Λ<entropyProduction σ e (F j) H.g H.B := by
    unfold entropyProduction
    change |collisionWeak σ volume e (F j) (testLog (F j) H.g)|≤C at hcollision
    linarith [(abs_le.mp hcollision).1]
  obtain ⟨u,hu0,hu⟩ := weak_history ε j hε hsmall hF0
  obtain ⟨hSm, hRad,hSupport⟩ := smooth_repaired_radial H.gSmooth H.seedSmooth H.correction0Smooth
    H.correction1Smooth H.shellSmooth H.gRadial H.seedRadial H.correction0Radial H.correction1Radial
    H.shellRadial (fastR j) (fastN j/ε) ε (fastR_pos j) H.seedSupport H.correction0Support H.correction1Support
    H.shellSupport
  have hm : fastN j/ε*ε = fastN j := div_mul_cancel₀ _ hε.ne'
  rw [hm] at hSm hRad hSupport
  exact ⟨ε,j,F j,u,hε,rfl,hu0,hF0,hSm,hRad,⟨_,hSupport⟩,hm0,hm2,
    radial_zero_momentum hRad,hjE,localWeakLogHistory_dini hg hF0 hu Λ hΓ⟩

end GranularLocal
