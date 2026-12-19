import GranularFastShell
import GranularContinuity
open Set Filter MeasureTheory
open scoped Topology
namespace GranularLocal

lemma fast_trial_profile {f ρ₀ ρ₁ η : Vel→ℝ} (hf : ThirdMomentProfile f)
    (h₀ : ThirdMomentProfile ρ₀) (h₁ : ThirdMomentProfile ρ₁)
    (hη : ThirdMomentProfile η) (j : ℕ) :
    ThirdMomentProfile (fastTrial f ρ₀ ρ₁ η j) := by
  rw [fast_trial_decompose]
  exact (((hf.add (h₀.smul _)).add (h₁.smul _)).add ((hη.dilate _ (fastR_pos j)).smul _))

theorem fast_trial_weighted_L2 {f ρ₀ ρ₁ η : Vel→ℝ}
    (h₀ : ThirdMomentProfile ρ₀) (h₁ : ThirdMomentProfile ρ₁)
    (hη : ThirdMomentProfile η) (hN : ∀ v,0≤η v) :
    Tendsto (fun j=>weightedNorm volume (fastTrial f ρ₀ ρ₁ η j-f)) atTop (𝓝 0) := by
  let a j := γ₀ ρ₀ ρ₁ η (fastR j) (fastN j)
  let b j := γ₁ ρ₀ ρ₁ η (fastR j) (fastN j)
  obtain ⟨ha,hb⟩ := fast_coefficients_vanish ρ₀ ρ₁ η
  have hB j : weightedNorm volume (fastTrial f ρ₀ ρ₁ η j-f) ≤
      |a j| *weightedNorm volume ρ₀+|b j| *weightedNorm volume ρ₁+
        (fastMass j*moment 0 η+(fastN j)⁻¹*moment 2 η) := by
    have he : fastTrial f ρ₀ ρ₁ η j-f =
        a j • ρ₀+b j • ρ₁+fastMass j • dilate (fastR j) η := by
      rw [fast_trial_decompose]
      ext v
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    refine (weighted_add_bound ((h₀.smul _).add (h₁.smul _)) ((hη.dilate _ (fastR_pos j)).smul _)).trans ?_
    refine (add_le_add_right (weighted_add_bound (h₀.smul _) (h₁.smul _)) _).trans_eq ?_
    rw [weighted_smul,weighted_smul,weighted_smul,weighted_dilate η hη hN _ (fastR_pos j),
      abs_of_pos (fastMass_pos j),mul_add,←mul_assoc,fastMass_energy]
  apply squeeze_zero (fun _=>weighted_norm_nonneg _ _) hB
  have hi := (tendsto_inv_atTop_zero.comp fastN_tendsto).mul_const (moment 2 η)
  simpa [Function.comp_def,a,b] using
    (((ha.abs.mul_const (weightedNorm volume ρ₀)).add (hb.abs.mul_const (weightedNorm volume ρ₁))).add
      ((fastMass_tendsto.mul_const (moment 0 η)).add hi))

theorem fast_trial_pointwise (f ρ₀ ρ₁ η : Vel→ℝ)
    (hS : ∀ v,‖v‖<1 → η v=0) (v : Vel) :
    Tendsto (fun j=>fastTrial f ρ₀ ρ₁ η j v) atTop (𝓝 (f v)) := by
  obtain ⟨ha,hb⟩ := fast_coefficients_vanish ρ₀ ρ₁ η
  have ht := (((tendsto_const_nhds : Tendsto (fun _ : ℕ=>f v) atTop (𝓝 (f v)))).add
    (ha.mul_const (ρ₀ v))).add (hb.mul_const (ρ₁ v))
  refine (show Tendsto (fun j=>f v+γ₀ ρ₀ ρ₁ η (fastR j) (fastN j)*ρ₀ v+
    γ₁ ρ₀ ρ₁ η (fastR j) (fastN j)*ρ₁ v) atTop (𝓝 (f v)) by simpa using ht).congr' ?_
  filter_upwards [fastR_tendsto.eventually_gt_atTop ‖v‖] with j hj
  have he : ‖(fastR j)⁻¹ • v‖<1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (fastR_pos j))]
    exact (inv_mul_lt_iff₀ (fastR_pos j)).mpr (by simpa using hj)
  rw [fast_trial_decompose]
  simp [dilate,hS _ he]

theorem fast_trial_lower_upper {f g ρ₀ ρ₁ η : Vel → ℝ}
    {C₀ C₁ U Uη : ℝ} (hg : ∀ v,0<g v) (h₀ : 0≤C₀) (h₁ : 0≤C₁)
    (hgB : ∀ v, (3/4)*g v≤f v ∧ f v≤U) (hηB : ∀ v,0≤η v ∧ η v≤Uη)
    (hUη : 0≤Uη) (hρ₀ : ∀ v, |ρ₀ v|≤C₀*g v) (hρ₁ : ∀ v, |ρ₁ v|≤C₁*g v) :
    ∀ᶠ j in atTop, ∀ v, (1/2)*g v+fastMass j*dilate (fastR j) η v≤fastTrial f ρ₀ ρ₁ η j v ∧
      fastTrial f ρ₀ ρ₁ η j v≤U+Uη+1 ∧
      (1/2)*g v≤fastTrial f ρ₀ ρ₁ η j v := by
  let a j := γ₀ ρ₀ ρ₁ η (fastR j) (fastN j)
  let b j := γ₁ ρ₀ ρ₁ η (fastR j) (fastN j)
  obtain ⟨ha,hb⟩ := fast_coefficients_vanish ρ₀ ρ₁ η
  have ht : Tendsto (fun j=>|a j| *C₀+|b j| *C₁) atTop (𝓝 0) := by
    simpa using (ha.abs.mul_const C₀).add (hb.abs.mul_const C₁)
  have hab (j : ℕ) (v : Vel) : |a j*ρ₀ v+b j*ρ₁ v|≤ (|a j| *C₀+|b j| *C₁)*g v := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,add_mul]
    exact add_le_add (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hρ₀ v) (abs_nonneg _))
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hρ₁ v) (abs_nonneg _))
  have hsmall : Tendsto (fun j=>|a j|+|b j|) atTop (𝓝 0) := by simpa using ha.abs.add hb.abs
  have hgU (v : Vel) : g v≤(4/3)*U := by linarith [(hgB v).1,(hgB v).2]
  have hUg : 0<U := (mul_pos (by norm_num) (hg 0)).trans_le (le_trans (hgB 0).1 (hgB 0).2)
  have hSU : Tendsto (fun j=>(|a j| *C₀+|b j| *C₁)*((4/3)*U)) atTop (𝓝 0) :=
    by simpa using ht.mul_const ((4/3)*U)
  filter_upwards [ht.eventually_lt_const (show (0:ℝ)<1/4 by norm_num),
    hSU.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with j hj hu
  intro v
  have hcoef : 0≤|a j| *C₀+|b j| *C₁ := by positivity
  have hcomp := abs_le.mp (hab j v)
  have hcompactLo := mul_le_mul_of_nonneg_right hj.le (hg v).le
  have hcompactHi := mul_le_mul_of_nonneg_left (hgU v) hcoef
  have hD : 0≤dilate (fastR j) η v ∧ dilate (fastR j) η v≤Uη := by
    have hb := hηB ((fastR j)⁻¹ • v)
    have hi : ((fastR j)^3)⁻¹≤1 :=
      (inv_le_one₀ (pow_pos (fastR_pos j) _)).mpr (one_le_pow₀ (one_le_fastR j))
    have hn : 0≤((fastR j)^3)⁻¹ := inv_nonneg.mpr (pow_nonneg (fastR_pos j).le _)
    unfold dilate
    constructor
    · exact mul_nonneg hn hb.1
    · exact (mul_le_mul_of_nonneg_left hb.2 hn).trans (mul_le_of_le_one_left hUη hi)
  have hshell : 0≤fastMass j*dilate (fastR j) η v ∧
      fastMass j*dilate (fastR j) η v≤Uη :=
    ⟨mul_nonneg (fastMass_pos j).le hD.1,
      (mul_le_mul_of_nonneg_left hD.2 (fastMass_pos j).le).trans
        (mul_le_of_le_one_left hUη (fastMass_le_one j))⟩
  rw [fast_trial_decompose]
  change (1/2)*g v+fastMass j*dilate (fastR j) η v ≤
    f v+a j*ρ₀ v+b j*ρ₁ v+fastMass j*dilate (fastR j) η v ∧ _
  refine ⟨by linarith [(hgB v).1,hcomp.1,hcompactLo],?_,?_⟩
  · change f v+a j*ρ₀ v+b j*ρ₁ v+fastMass j*dilate (fastR j) η v≤_
    linarith [(hgB v).2,hcomp.2,hcompactHi,hu,hshell.2]
  · change (1/2)*g v ≤ f v+a j*ρ₀ v+b j*ρ₁ v+fastMass j*dilate (fastR j) η v
    linarith [(hgB v).1,hcomp.1,hcompactLo,hshell.1]

end GranularLocal
