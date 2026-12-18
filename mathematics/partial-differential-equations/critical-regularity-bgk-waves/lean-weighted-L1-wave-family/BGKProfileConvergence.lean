import BGKFiniteEnergy

noncomputable section
namespace BGKEnergyOrbit
open MeasureTheory Filter Set
open scoped Topology SchwartzMap

def weightedGap (g : ℝ → ℝ) (z : ℝ×ℝ) : ℝ :=
  ∫ v, (1+v^2)*|z.2*signedBranch g z.1 (z.2*v)-g v|

theorem scaled_signed_pointwise (g : 𝓢(ℝ,ℝ)) (v : ℝ) :
    Tendsto (fun z : ℝ×ℝ => z.2*signedBranch g z.1 (z.2*v)) (𝓝 (0,1)) (𝓝 (g v)) := by
  let s : ℝ := if v<0 then -1 else 1
  let f := fun z : ℝ×ℝ => z.2 * g (s * Real.sqrt (2*((z.2*v)^2/2-z.1)))
  have h : Continuous f := by dsimp [f]; fun_prop
  have e0 : f (0,1) = g v := by
    simpa [f,s,branch] using signed_profile_recovery g v
  have E : f =ᶠ[𝓝 ((0,1):ℝ×ℝ)] (fun z => z.2*signedBranch g z.1 (z.2*v)) := by
    have key : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,1), 0<z.2 :=
      continuous_snd.continuousAt.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [key] with z hz
    have I : z.2*v<0 ↔ v<0 := ⟨fun h => lt_of_not_ge (fun hh => h.not_ge (mul_nonneg hz.le hh)), mul_neg_of_pos_of_neg hz⟩
    simp [f,s,signedBranch,branch,I]
  have H : Tendsto f (𝓝 ((0,1):ℝ×ℝ)) (𝓝 (g v)) := by simpa only [e0] using (show Tendsto f (𝓝 ((0,1):ℝ×ℝ)) (𝓝 (f (0,1))) from h.continuousAt)
  exact H.congr' E

theorem weighted_gap_tendsto (g : 𝓢(ℝ,ℝ)) :
    Tendsto (weightedGap g) (𝓝 (0,1)) (𝓝 0) := by
  obtain ⟨C,hC,hg⟩ := schwartz_fourth_weight g
  let K := (1+2*(1:ℝ))^2 * 4^2
  let D := (2*K+1)*C
  have hDom : Integrable (fun v : ℝ => D/(1+v^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul D
  have hNear : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,1), |z.1|≤1 ∧ (1/2:ℝ)<z.2 ∧ z.2<2 := by
    have H1 : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,1), |z.1| < (1:ℝ) :=
      continuous_fst.abs.continuousAt.eventually (Iio_mem_nhds (by norm_num : |(0:ℝ)|<1))
    have H2 : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,1), (1/2:ℝ)<z.2 :=
      continuous_snd.continuousAt.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1))
    have H3 : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,1), z.2<(2:ℝ) :=
      continuous_snd.continuousAt.eventually (Iio_mem_nhds (by norm_num : (1:ℝ)<2))
    exact (H1.and (H2.and H3)).mono fun z h => ⟨h.1.le,h.2⟩
  let V := fun (z : ℝ×ℝ) (v : ℝ) => (1+v^2)*|z.2*signedBranch g z.1 (z.2*v)-g v|
  have meas : ∀ z, Measurable (V z) := by
    intro z
    have hm := (signed_measurable g z.1).comp (show Measurable (fun v : ℝ => z.2*v) by fun_prop)
    exact (by fun_prop : Measurable (fun v : ℝ => 1+v^2)).mul
      (continuous_abs.measurable.comp (((measurable_const (a:=z.2)).mul hm).sub g.continuous.measurable))
  have uniform : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,1), ∀ᵐ v : ℝ, ‖V z v‖ ≤ D/(1+v^2) := by
    filter_upwards [hNear] with z hz
    refine .of_forall fun v => ?_
    have hb : 0<z.2 := by linarith [hz.2.1]
    let s : ℝ := if z.2*v<0 then -1 else 1
    let w := s * Real.sqrt (2*((z.2*v)^2/2-z.1))
    have hs : |s|=1 := by dsimp [s]; split_ifs <;> norm_num
    have H : 1+v^2 ≤ (4*(1+2*(1:ℝ)))*(1+w^2) := by
      have A := energy_weight_transfer (v:=z.2*v) (by norm_num : (0:ℝ)≤1) hz.1 hs
      change 1+(z.2*v)^2 ≤ _*(1+w^2) at A
      have B : v^2 ≤ 4*(z.2*v)^2 := by
        have B' : (1:ℝ)≤4*z.2^2 := by nlinarith [hz.2.1]
        nlinarith [mul_le_mul_of_nonneg_right B' (sq_nonneg v)]
      linarith
    have H2 : (1+v^2)^2 ≤ K*(1+w^2)^2 := by
      dsimp [K]
      rw [mul_comm ((1+2*(1:ℝ))^2),←mul_pow,←mul_pow]
      gcongr
    have Hgw : ‖g w‖ ≤ K*C/(1+v^2)^2 := (hg w).trans (by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left H2 hC])
    have Hgv := hg v
    have P : 0≤1+v^2 := by positivity
    calc
      ‖V z v‖ = (1+v^2)*‖z.2*g w-g v‖ := by
        change ‖(1+v^2)*|z.2*g w-g v|‖ = _
        simp [Real.norm_eq_abs,abs_mul,abs_of_nonneg (abs_nonneg _),abs_of_nonneg P]
      _ ≤ (1+v^2)*(z.2*‖g w‖+‖g v‖) := by
        apply mul_le_mul_of_nonneg_left _ P
        have T := norm_sub_le (z.2*g w) (g v)
        rwa [norm_mul,Real.norm_of_nonneg hb.le] at T
      _ ≤ (1+v^2)*D/(1+v^2)^2 := by
        have A := mul_le_mul_of_nonneg_left Hgw hb.le
        have B := mul_le_mul_of_nonneg_right hz.2.2.le
          (show 0 ≤ K*C/(1+v^2)^2 by dsimp [K]; positivity)
        have H : z.2*‖g w‖+‖g v‖ ≤ D/(1+v^2)^2 := by
          dsimp [D]
          simp only [Real.norm_eq_abs] at A Hgv ⊢
          linarith [show (2*K+1)*C/(1+v^2)^2 =
             2*(K*C/(1+v^2)^2)+C/(1+v^2)^2 by ring]
        simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left H P
      _ = D/(1+v^2) := by field_simp
  have hlim : ∀ᵐ v : ℝ, Tendsto (fun z => V z v) (𝓝 (0,1)) (𝓝 ((fun _ : ℝ => 0) v)) := by
    refine .of_forall fun v => ?_
    simpa [V] using (((scaled_signed_pointwise g v).sub (tendsto_const_nhds (x:=g v))).abs.const_mul (1+v^2))
  simpa only [weightedGap,integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (fun v : ℝ => D/(1+v^2))
      (.of_forall fun z => (meas z).aestronglyMeasurable) uniform hDom hlim

end BGKEnergyOrbit
