import RobinCapsuleTransverse
import Mathlib.Tactic

open Filter Set Topology

noncomputable section
namespace RobinCapsule

/-- Physical strip and cap readouts on a normalized sequence of trial
states. The bounds are the exact orthogonal transverse-mode split and
cap/seam trace inequalities, prior to taking the thin limit. -/
structure ProjectionKinematics (d : ℕ) (β : ℝ) where
  ε : ℕ→ℝ
  ℓ : ℕ→ℝ
  shifted : ℕ→ℝ
  profileMass : ℕ→ℝ
  profileAxial : ℕ→ℝ
  remainderMass : ℕ→ℝ
  remainderAxial : ℕ→ℝ
  capMass : Bool→ℕ→ℝ
  capDerivative : Bool→ℕ→ℝ
  capMean : Bool→ℕ→ℝ
  endpoint : Bool→ℕ→ℝ
  meanOfMode : ℕ→ℝ
  capCoeff : ℕ→ℝ
  εpos : ∀ n, 0<ε n
  ℓpos : ∀ n, 0<ℓ n
  thin : Tendsto ε atTop (𝓝 0)
  axialRescale : Tendsto ℓ atTop (𝓝 1)
  transverseMean : Tendsto meanOfMode atTop (𝓝 ((Real.sqrt (omegaCross d))⁻¹))
  profileMass_nonneg : ∀ n, 0≤profileMass n
  profileAxial_nonneg : ∀ n, 0≤profileAxial n
  remainderMass_nonneg : ∀ n, 0≤remainderMass n
  remainderAxial_nonneg : ∀ n, 0≤remainderAxial n
  capMass_nonneg : ∀ j n, 0≤capMass j n
  capDerivative_nonneg : ∀ j n, 0≤capDerivative j n
  normalizedMass : ∀ n, 1=ℓ n*(profileMass n+remainderMass n)+ε n*(capMass false n+capMass true n)
  boundedShift : ∃ M : ℝ, 0≤M ∧ ∀ n, shifted n≤M
  capPoincare : ∃ C : ℝ, 0≤C ∧ ∀ j n,
    capMass j n ≤ C*((capMean j n)^2+capDerivative j n)
  physicalSeam : ∃ C : ℝ, 0≤C ∧ ∀ j n,
    (capMean j n-meanOfMode n*endpoint j n)^2 ≤
      C*(remainderMass n+Real.sqrt (remainderMass n*remainderAxial n))
  profileTrace : ∃ C : ℝ, 0≤C ∧ ∀ j n, (endpoint j n)^2 ≤ C*(profileMass n+profileAxial n)

structure ProjectedModeSequence (d : ℕ) (β : ℝ) extends ProjectionKinematics d β where
  capLeading : Tendsto capCoeff atTop (𝓝 (β*capBulk d))
  coerciveStrip : ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
    (profileAxial n+remainderAxial n)/ℓ n+c*remainderMass n/(ε n)^2+
      capCoeff n*((capMean false n)^2+(capMean true n)^2)+
      (capDerivative false n+capDerivative true n)/(2*ε n) ≤ shifted n

theorem tendsto_zero_of_bound_times_null (f g : ℕ→ℝ) (hf : Tendsto f atTop (𝓝 0))
    {M : ℝ} (hM : ∀ᶠ n in atTop, |g n|≤M) :
    Tendsto (fun n => f n*g n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => |f n| * M) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,norm_zero,zero_mul] using hf.norm.mul_const M
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero,Real.norm_eq_abs,abs_mul]
  exact squeeze_zero' (Eventually.of_forall (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    (hM.mono (fun n hn => mul_le_mul_of_nonneg_left hn (abs_nonneg _))) ht

theorem real_tendsto_eventually_bounded {f : ℕ→ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) :
    ∃ M, 0≤M ∧ ∀ᶠ n in atTop, |f n|≤M := by
  refine ⟨|a|+1,by positivity,?_⟩
  have hh := h.norm.eventually_lt_const (show ‖a‖ < |a|+1 by simp [Real.norm_eq_abs])
  simpa only [Real.norm_eq_abs] using hh.mono (fun _ h => h.le)

theorem tends_sq_zero_imp_tends_zero {f : ℕ→ℝ} (h : Tendsto (fun n => (f n)^2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs : (Real.sqrt ∘ fun n => (f n)^2) = fun n => |f n| :=
    funext (fun n => Real.sqrt_sq_eq_abs _)
  simpa only [hs,Real.sqrt_zero,Real.norm_eq_abs,sub_zero] using hh


set_option maxHeartbeats 600000 in
theorem projected_eventual_bounds {d : ℕ} {β : ℝ} (hβ : 0<β)
    (U : ProjectedModeSequence d β) :
    ∃ M : ℝ, 0≤M ∧
      ∀ᶠ n in atTop,
        U.profileMass n ≤ M ∧ U.profileAxial n ≤ M ∧ U.remainderAxial n ≤ M ∧
        U.remainderMass n ≤ M*(U.ε n)^2 ∧
        (∀ j, U.capDerivative j n≤M*U.ε n ∧ U.capMass j n≤M ∧
          (U.capMean j n)^2≤M ∧ (U.endpoint j n)^2≤M) := by
  obtain ⟨M,hM,hbound⟩ := U.boundedShift
  obtain ⟨c,hc,hcoer⟩ := U.coerciveStrip
  obtain ⟨T,hT,hcap⟩ := U.capPoincare
  obtain ⟨S,hS,htrace⟩ := U.profileTrace
  let k₀ := β*capBulk d/2
  have hk : 0<k₀ := by dsimp [k₀]; exact div_pos (mul_pos hβ (cap_bulk_pos d)) (by norm_num)
  have hK : ∀ᶠ n in atTop, k₀ ≤ U.capCoeff n :=
    (U.capLeading.eventually_const_lt (show k₀<β*capBulk d by
      dsimp [k₀]; linarith [mul_pos hβ (cap_bulk_pos d)])).mono (fun _ h => h.le)
  have hL : ∀ᶠ n in atTop, (1/2 : ℝ) ≤ U.ℓ n ∧ U.ℓ n≤2 :=
    ((U.axialRescale.eventually_const_lt (by norm_num : (1/2:ℝ)<1)).and
      (U.axialRescale.eventually_lt_const (by norm_num : (1:ℝ)<2))).mono (fun _ h => ⟨h.1.le,h.2.le⟩)
  have hε : ∀ᶠ n in atTop, U.ε n≤1 :=
    (U.thin.eventually_lt_const one_pos).mono (fun _ h => h.le)
  refine ⟨2+2*M+M/c+M/k₀+T*(M/k₀+2*M)+S*(2+2*M),by positivity,?_⟩
  filter_upwards [hcoer,hK,hL,hε] with n hTn hKn hLn hεn
  have h1 := U.profileMass_nonneg n
  have h2 := U.profileAxial_nonneg n
  have h3 := U.remainderMass_nonneg n
  have h4 := U.remainderAxial_nonneg n
  have hl := U.ℓpos n
  have he := U.εpos n
  have h5 := U.capMass_nonneg false n
  have h6 := U.capMass_nonneg true n
  have h7 := U.capDerivative_nonneg false n
  have h8 := U.capDerivative_nonneg true n
  have hK0 := hk.le.trans hKn
  have hmass : U.profileMass n≤2 := by
    have hh1 := mul_le_mul_of_nonneg_right hLn.1 h1
    have hh2 : 0≤U.ℓ n*U.remainderMass n := by positivity
    have hh3 : 0≤U.ε n*(U.capMass false n+U.capMass true n) := by positivity
    nlinarith [U.normalizedMass n]
  have hsum := hTn.trans (hbound n)
  have hA : 0≤(U.profileAxial n+U.remainderAxial n)/U.ℓ n := by positivity
  have hR : 0≤c*U.remainderMass n/(U.ε n)^2 := by positivity
  have hB : 0≤U.capCoeff n*((U.capMean false n)^2+(U.capMean true n)^2) := by positivity
  have hG : 0≤(U.capDerivative false n+U.capDerivative true n)/(2*U.ε n) := by positivity
  have ha : U.profileAxial n+U.remainderAxial n≤2*M := by
    have hh : (U.profileAxial n+U.remainderAxial n)/U.ℓ n≤M := by linarith
    exact ((div_le_iff₀ hl).mp hh).trans (by nlinarith [mul_le_mul_of_nonneg_left hLn.2 hM])
  have hr : U.remainderMass n ≤ (M/c)*(U.ε n)^2 := by
    have hh : c*U.remainderMass n/(U.ε n)^2≤M := by linarith
    have hh' := (div_le_iff₀ (by positivity : 0<(U.ε n)^2)).mp hh
    calc
      _ ≤ (M*(U.ε n)^2)/c := (le_div_iff₀ hc).mpr
        (by simpa only [mul_comm c] using hh')
      _ = _ := by ring
  have hmean : ∀ j, (U.capMean j n)^2≤M/k₀ := by
    intro j
    apply (le_div_iff₀ hk).mpr
    have hh := mul_le_mul_of_nonneg_right hKn (sq_nonneg (U.capMean j n))
    cases j
    · nlinarith [mul_nonneg hK0 (sq_nonneg (U.capMean true n))]
    · nlinarith [mul_nonneg hK0 (sq_nonneg (U.capMean false n))]
  have hgrad : ∀ j, U.capDerivative j n ≤ 2*M*U.ε n := by
    intro j
    have hh : (U.capDerivative false n+U.capDerivative true n)/(2*U.ε n)≤M := by linarith
    have hh' := (div_le_iff₀ (by positivity : 0<2*U.ε n)).mp hh
    cases j <;> linarith
  have B1 : 0≤M/c := by positivity
  have B2 : 0≤M/k₀ := div_nonneg hM hk.le
  have B3 : 0≤T*(M/k₀+2*M) := mul_nonneg hT (add_nonneg B2 (by positivity))
  have B4 : 0≤S*(2+2*M) := by positivity
  refine ⟨hmass.trans (by linarith), (show U.profileAxial n≤2*M by linarith).trans (by linarith),
    (show U.remainderAxial n≤2*M by linarith).trans (by linarith),
    hr.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)),?_⟩
  intro j
  have hgrad' : U.capDerivative j n≤2*M := (hgrad j).trans
    (by have h := mul_le_mul_of_nonneg_left hεn (show 0≤2*M by positivity); linarith)
  have hcM : U.capMass j n≤T*(M/k₀+2*M) :=
    (hcap j n).trans (mul_le_mul_of_nonneg_left (add_le_add (hmean j) hgrad') hT)
  have hTr : (U.endpoint j n)^2≤S*(2+2*M) :=
    (htrace j n).trans (mul_le_mul_of_nonneg_left (by linarith) hS)
  exact ⟨(hgrad j).trans (mul_le_mul_of_nonneg_right (by linarith) he.le),
    hcM.trans (by linarith),(hmean j).trans (by linarith),hTr.trans (by linarith)⟩


theorem eventually_abs_bounded_power {f : ℕ → ℝ} {M : ℝ} (hM : 0≤M)
    (h : ∀ᶠ n in atTop, (f n)^2≤M) : ∀ᶠ n in atTop, |f n|≤Real.sqrt M :=
  h.mono (fun n hn => (Real.le_sqrt (abs_nonneg _) hM).mpr (by rwa [sq_abs]))

theorem physical_projection_mass_limit {d : ℕ} {β : ℝ} (hβ : 0<β)
    (U : ProjectedModeSequence d β) : Tendsto U.profileMass atTop (𝓝 1) := by
  obtain ⟨M,hM,h⟩ := projected_eventual_bounds hβ U
  have hW : Tendsto U.remainderMass atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall U.remainderMass_nonneg)
      (h.mono fun _ hh => hh.2.2.2.1)
    simpa using (U.thin.pow 2).const_mul M
  have hCap : Tendsto (fun n => U.ε n*(U.capMass false n+U.capMass true n)) atTop (𝓝 0) := by
    apply tendsto_zero_of_bound_times_null _ _ U.thin (M := 2*M)
    filter_upwards [h] with n hn
    rw [abs_of_nonneg (add_nonneg (U.capMass_nonneg false n) (U.capMass_nonneg true n))]
    linarith [(hn.2.2.2.2 false).2.1,(hn.2.2.2.2 true).2.1]
  have hWL := U.axialRescale.mul hW
  rw [mul_zero] at hWL
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub hCap
  rw [sub_zero] at ht
  have hF := ht.sub hWL
  rw [sub_zero] at hF
  have hF' : Tendsto (fun n => U.ℓ n*U.profileMass n) atTop (𝓝 1) := by
    apply hF.congr
    intro n
    nlinarith [U.normalizedMass n]
  have hh := hF'.div U.axialRescale one_ne_zero
  rw [div_one] at hh
  apply hh.congr
  intro n
  change U.ℓ n*U.profileMass n/U.ℓ n=U.profileMass n
  field_simp [(U.ℓpos n).ne']

theorem physical_seam_gap_tendsto_zero {d : ℕ} {β : ℝ} (hβ : 0<β)
    (U : ProjectedModeSequence d β) (j : Bool) :
    Tendsto (fun n => U.capMean j n-U.meanOfMode n*U.endpoint j n) atTop (𝓝 0) := by
  obtain ⟨M,hM,h⟩ := projected_eventual_bounds hβ U
  obtain ⟨C,hC,hph⟩ := U.physicalSeam
  have hW : Tendsto U.remainderMass atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall U.remainderMass_nonneg)
      (h.mono fun _ hh => hh.2.2.2.1)
    simpa using (U.thin.pow 2).const_mul M
  have hwR : Tendsto (fun n => U.remainderMass n*U.remainderAxial n) atTop (𝓝 0) := by
    apply tendsto_zero_of_bound_times_null _ _ hW (M := M)
    filter_upwards [h] with n hn
    simpa only [abs_of_nonneg (U.remainderAxial_nonneg n)] using hn.2.2.1
  have hs' := Real.continuous_sqrt.continuousAt.tendsto.comp hwR
  rw [Real.sqrt_zero] at hs'
  have ht : Tendsto (fun n => C*(U.remainderMass n+Real.sqrt (U.remainderMass n*U.remainderAxial n)))
      atTop (𝓝 0) := by simpa only [Function.comp_apply,zero_add,mul_zero] using (hW.add hs').const_mul C
  exact tends_sq_zero_imp_tends_zero (squeeze_zero (fun _ => sq_nonneg _) (hph j) ht)

theorem cap_endpoint_energy_error_zero {d : ℕ} {β : ℝ} (hβ : 0<β)
    (U : ProjectedModeSequence d β) (j : Bool) :
    Tendsto (fun n => U.capCoeff n*(U.capMean j n)^2-betaStar d β*(U.endpoint j n)^2)
      atTop (𝓝 0) := by
  obtain ⟨M,hM,h⟩ := projected_eventual_bounds hβ U
  obtain ⟨Q,hQ,hqm⟩ := real_tendsto_eventually_bounded U.transverseMean
  obtain ⟨C,hC,hcm⟩ := real_tendsto_eventually_bounded U.capLeading
  have hM0 := eventually_abs_bounded_power hM (h.mono fun n hn => (hn.2.2.2.2 j).2.2.1)
  have hEnd := eventually_abs_bounded_power hM (h.mono fun n hn => (hn.2.2.2.2 j).2.2.2)
  have hGap : Tendsto (fun n =>
      (U.capMean j n)^2 - (U.meanOfMode n*U.endpoint j n)^2) atTop (𝓝 0) := by
    have ht := tendsto_zero_of_bound_times_null _ _ (physical_seam_gap_tendsto_zero hβ U j)
      (M := (1+Q)*Real.sqrt M) (by
      filter_upwards [hM0,hEnd,hqm] with n hm he hq
      have hh := abs_add_le (U.capMean j n) (U.meanOfMode n*U.endpoint j n)
      rw [abs_mul] at hh
      have hp := mul_le_mul hq he (abs_nonneg _) hQ
      linarith [show (1+Q)*Real.sqrt M=Real.sqrt M+Q*Real.sqrt M by ring])
    apply ht.congr
    intro n
    ring
  have hGap' : Tendsto (fun n =>
      ((U.capMean j n)^2 - (U.meanOfMode n*U.endpoint j n)^2)*U.capCoeff n) atTop (𝓝 0) :=
    tendsto_zero_of_bound_times_null _ _ hGap hcm
  have hω : 0<omegaCross d := (cap_bulk_pos d).trans (cap_bulk_lt_cross_volume d)
  have hβS : β*capBulk d*((Real.sqrt (omegaCross d))⁻¹)^2=betaStar d β := by
    unfold betaStar
    rw [inv_pow,Real.sq_sqrt hω.le,div_eq_mul_inv]
  have hCoef := (U.capLeading.mul (U.transverseMean.pow 2)).sub
    (tendsto_const_nhds (x := betaStar d β))
  rw [hβS,sub_self] at hCoef
  have ht := tendsto_zero_of_bound_times_null _ _ hCoef (M := M) (by
    filter_upwards [h] with n hn
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (hn.2.2.2.2 j).2.2.2)
  have hfinal := hGap'.add ht
  rw [zero_add] at hfinal
  apply hfinal.congr
  intro n
  ring

theorem projected_interval_lower_with_error {d : ℕ} {β : ℝ} (hβ : 0<β)
    (U : ProjectedModeSequence d β) :
    Tendsto U.profileMass atTop (𝓝 1) ∧
    ∃ e : ℕ→ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      U.profileAxial n+betaStar d β*((U.endpoint false n)^2+(U.endpoint true n)^2)
        ≤ U.shifted n+e n := by
  refine ⟨physical_projection_mass_limit hβ U,?_⟩
  obtain ⟨M,hM,h⟩ := projected_eventual_bounds hβ U
  obtain ⟨c,hc,hC⟩ := U.coerciveStrip
  let e := fun n => (1-(U.ℓ n)⁻¹)*U.profileAxial n+
    ((betaStar d β*(U.endpoint false n)^2-U.capCoeff n*(U.capMean false n)^2)+
     (betaStar d β*(U.endpoint true n)^2-U.capCoeff n*(U.capMean true n)^2))
  have hLt := tendsto_const_nhds (x := (1:ℝ)) |>.sub (U.axialRescale.inv₀ one_ne_zero)
  rw [inv_one,sub_self] at hLt
  have h1 := tendsto_zero_of_bound_times_null _ _ hLt (M := M) (by
    filter_upwards [h] with n hn
    rw [abs_of_nonneg (U.profileAxial_nonneg n)]
    exact hn.2.1)
  have h2 := (cap_endpoint_energy_error_zero hβ U false).neg
  have h3 := (cap_endpoint_energy_error_zero hβ U true).neg
  have ht : Tendsto e atTop (𝓝 0) := by
    simpa only [e,zero_add,neg_zero,neg_sub] using h1.add (h2.add h3)
  refine ⟨e,ht,?_⟩
  filter_upwards [hC] with n hn
  have h1' : 0≤U.remainderAxial n/U.ℓ n := div_nonneg (U.remainderAxial_nonneg n) (U.ℓpos n).le
  have h2' : 0≤c*U.remainderMass n/(U.ε n)^2 := by
    exact div_nonneg (mul_nonneg hc.le (U.remainderMass_nonneg n)) (sq_nonneg _)
  have h3' : 0≤(U.capDerivative false n+U.capDerivative true n)/(2*U.ε n) := by
    exact div_nonneg (add_nonneg (U.capDerivative_nonneg false n) (U.capDerivative_nonneg true n))
      (mul_nonneg (by norm_num) (U.εpos n).le)
  dsimp only [e]
  rw [add_div] at hn
  simp_rw [div_eq_mul_inv] at hn h1' h2' h3'
  nlinarith

#print axioms projected_interval_lower_with_error
end RobinCapsule
