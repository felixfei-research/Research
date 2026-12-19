import GranularLocalEntropy
import GranularLocalAdmissible
open Filter Set MeasureTheory
open scoped Topology
namespace GranularLocal

structure ActualHCSSeed (σ : Measure Impact) (e : ℝ) where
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
  D : ℝ
  Dnonneg : 0≤D
  shellDrift : ∀ R ≥ 1, Integrable (fun v => dilate R η v*B v) volume ∧
    |∫ v, dilate R η v*B v|≤D*(1+R)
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
  C₀ : ℝ
  ε₀ : ℝ
  ε₀pos : 0<ε₀
  C₀nonneg : 0≤C₀
  stationary_baseline : ∀ ε, 0<ε → ε≤ε₀ →
    -C₀*ε^2≤entropyProduction σ e (g+ε•χ) g B

theorem choose_seed_strength {ζ A C ε₀ Q : ℝ} (hζ : 0<ζ) (hA : 0≤A) (hC : 0≤C)
    (hε₀ : 0<ε₀) (hQ : 0≤Q) :
    ∃ ε : ℝ, 0<ε ∧ ε≤ε₀ ∧ ε*Q≤1/4 ∧ ε*A<ζ ∧ ε^2*C<ζ := by
  let ε := min (min ε₀ (1/2)) (min (1/(4*(Q+1))) (ζ/(2*(A+C+1))))
  have hε : 0<ε := by dsimp [ε]; positivity
  have hs : ε≤ε₀ ∧ ε≤1/2 ∧ ε≤1/(4*(Q+1)) ∧ ε≤ζ/(2*(A+C+1)) := by
    dsimp [ε]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
  have hq := (le_div_iff₀ (show 0<4*(Q+1) by positivity)).1 hs.2.2.1
  have hζq := (le_div_iff₀ (show 0<2*(A+C+1) by positivity)).1 hs.2.2.2
  have hεA := mul_nonneg hε.le hA
  have hεC := mul_nonneg hε.le hC
  have hεC₂ := mul_le_mul_of_nonneg_right hs.2.1 hεC
  refine ⟨ε,hε,hs.1,?_,?_,?_⟩ <;> nlinarith only [hq,hζq,hεA,hεC,hεC₂,hζ,hε]

set_option maxHeartbeats 800000 in
theorem local_granular_third_moment_S2 (σ : Measure Impact) [IsFiniteMeasure σ]
    {e : ℝ} (he : 0<e) (he1 : e<1) (H : ActualHCSSeed σ e)
    (weak_history : ∀ ε M R : ℝ, 0<ε → ε≤H.ε₀ → 0<M → 1≤R →
      let F := repairedTrial (H.g+ε•H.χ) H.ρ₀ H.ρ₁ H.η R (M*ε)
      (∀ v,0<F v) →
      ∃ u : ℝ→Vel→ℝ, LocalWeakLogHistory F H.g (entropyProduction σ e F H.g H.B) u) :
    ∀ ζ>0, ∃ (F : Vel→ℝ) (u : ℝ→Vel→ℝ) (d : ℝ), 0<d ∧
      (∀ v,0<F v) ∧ ContDiff ℝ ⊤ F ∧ RadialOnVelocity F ∧
      (∃ r : ℝ, ∀ v,r≤‖v‖ → F v=H.g v) ∧
      moment 0 F=1 ∧ moment 2 F=3/2 ∧ (∫ v : Vel,F v • v)=0 ∧
      thirdWeightedDistance (F-H.g)<ζ ∧ relativeEntropy volume F H.g<ζ ∧
      (∀ᶠ τ : ℝ in 𝓝[>] 0,d<(relativeEntropy volume (u τ) H.g-relativeEntropy volume F H.g)/τ) := by
  intro ζ hζ
  have ηN (v) := (H.shellBounds v).1
  obtain ⟨M,hM,hAmpl⟩ := choose_shell_amplitude he.le he1 H.C₀nonneg H.shellProfile ηN
    H.shellAway H.shellMass
  have hG v : 0<H.g v := (mul_pos H.gLowerPos (Real.exp_pos _)).trans_le (H.lowerTail v)
  let A := thirdWeightedDistance H.χ+M*moment 3 H.η
  let C := H.Qχ*(∫ v, |H.χ v|)
  have hA : 0≤A := add_nonneg (thirdWeightedDistance_nonneg _) (mul_nonneg hM.le
    (integral_nonneg fun v => mul_nonneg (ηN v) (pow_nonneg (norm_nonneg _) _)))
  have hC : 0≤C := mul_nonneg H.QχNonneg (integral_nonneg fun v => abs_nonneg (H.χ v))
  obtain ⟨ε,hε,hε₀,hsmall,hnear,hent⟩ :=
    choose_seed_strength hζ hA hC H.ε₀pos H.QχNonneg
  let f := H.g+ε•H.χ
  have hf : ThirdMomentProfile f := H.gProfile.add (H.seedProfile.smul ε)
  have hM₀ : moment 0 f=1 := by
    dsimp [f]
    rw [moment_add H.gProfile (H.seedProfile.smul ε) (by decide),
      moment_smul,H.seedMass,H.gMass,mul_zero,add_zero]
  have hE₀ : moment 2 f=3/2 := by
    dsimp [f]
    rw [moment_add H.gProfile (H.seedProfile.smul ε) (by decide),
      moment_smul,H.seedEnergy,H.gEnergy,mul_zero,add_zero]
  have hmF : ∫ v, f v = 1 := (moment_zero f).symm.trans hM₀
  have hmFG : (∫ v,f v)=∫ v,H.g v := hmF.trans ((moment_zero H.g).symm.trans H.gMass).symm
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
    (seed_entropy_small H.gProfile H.seedProfile hG H.QχNonneg hε.le H.seedBound
      (lt_of_le_of_lt hsmall (by norm_num))).trans_lt (by simpa only [C, mul_assoc] using hent)
  let R₀ (n : ℕ) := (n:ℝ)+1
  have hR₀ (n) : 1≤R₀ n := by dsimp [R₀]; have := Nat.cast_nonneg (α:=ℝ) n; linarith
  have tR₀ : Tendsto R₀ atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => by dsimp [R₀]; linarith) (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨hU,hF₀,hF⟩ := compact_seed_repaired_bounds R₀ hR₀ tR₀ hG H.QχNonneg H.Q₀Nonneg
    H.Q₁Nonneg H.gUpper H.gUpperPos H.shellUpperNonneg H.seedBound H.repair0Bound H.repair1Bound
    H.shellBounds hM.le hε.le hsmall
  let U := 2*H.U_g+M*ε*H.U_η+1
  obtain ⟨j₀,hF'⟩ := eventually_atTop.mp hF
  let R (j : ℕ) := R₀ (j₀+j)
  have hR j : 1≤R j := hR₀ _
  have tR : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun j : ℕ => by dsimp [R,R₀]; push_cast; have := Nat.cast_nonneg (α:=ℝ) j₀; linarith)
       (tendsto_natCast_atTop_atTop (R:=ℝ))
  let F j := repairedTrial f H.ρ₀ H.ρ₁ H.η (R j) (M*ε)
  have htrial j v : (1/2)*H.g v≤F j v ∧ F j v≤U := hF' (j₀+j) (Nat.le_add_right _ _) v
  have hFpos j v : 0<F j v := (mul_pos (by norm_num) (hG v)).trans_le (htrial j v).1
  have hWeak := repaired_shell_positive_right_dini σ he.le he1.le R hR tR hf
    H.correction0Profile H.correction1Profile H.shellProfile H.gProfile.meas ηN H.shellAway
    hmF M ε H.gLowerPos H.tailExpNonneg hU H.Dnonneg H.lowerTail
    (fun v => ⟨by linarith [(hF₀ v).1,hG v],(hF₀ v).2⟩)
    htrial hbase H.correction0Drift H.correction1Drift
    (fun j => (H.shellDrift (R j) (hR j)).1) (fun j => (H.shellDrift (R j) (hR j)).2)
    hε hsignal (H.stationary_baseline ε hε hε₀) hAmpl H.correction0Mass H.correction1Mass H.shellMass
    H.correctionEnergyOrder (fun j => weak_history ε M (R j) hε hε₀ hM (hR j) (hFpos j))
  have tendEntropy := repaired_trial_entropy_tendsto R hR tR hf H.gProfile H.correction0Profile
    H.correction1Profile H.shellProfile hmFG ηN H.shellAway H.correction0Mass H.correction1Mass
    H.shellMass H.correctionEnergyOrder (M*ε) H.gLowerPos H.tailExpNonneg hU H.lowerTail
    (fun v => ⟨by linarith [(hF₀ v).1,hG v],(hF₀ v).2⟩) htrial
  have near3 := repaired_trial_third_bound R hR tR H.gProfile H.seedProfile H.correction0Profile
    H.correction1Profile H.shellProfile ηN hε.le hM.le ζ hnear
  obtain ⟨j,⟨⟨hW,hζ3⟩,hζent⟩⟩ := ((hWeak.and near3).and (tendEntropy.eventually_lt_const hEnt)).exists
  obtain ⟨u,huMass,huEnergy,huPos,huDini⟩ := hW
  obtain ⟨hsmooth,hrad,hsupp⟩ := smooth_repaired_radial H.gSmooth H.seedSmooth H.correction0Smooth
    H.correction1Smooth H.shellSmooth H.gRadial H.seedRadial H.correction0Radial H.correction1Radial
    H.shellRadial (R j) M ε (zero_lt_one.trans_le (hR j)) H.seedSupport H.correction0Support
    H.correction1Support H.shellSupport
  exact ⟨F j,u,ε^2/2,by positivity,huPos,hsmooth,hrad,⟨_,hsupp⟩,huMass,
    huEnergy.trans hE₀,radial_zero_momentum hrad,hζ3,hζent,huDini⟩
end GranularLocal
