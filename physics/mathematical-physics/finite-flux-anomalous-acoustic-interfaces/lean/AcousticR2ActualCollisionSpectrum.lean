import AcousticR2LiteralCircleMoments

noncomputable section
open MeasureTheory

namespace AcousticR2

def basisA (k : ℝ) : ℝ := (1-z k)^2
def basisB (k : ℝ) : ℝ := z k*(1-z k)
def rate (k : ℝ) : ℝ := basisA k + 3*basisB k

/-- The continuous representative of a/R, including the removable zero-rate point. -/
def share (k : ℝ) : ℝ := (1-z k)/(1+2*z k)
def mode (k : ℝ) : ℝ := share k-1/2
def reducedCross (k : ℝ) : ℝ := z k*(1-z k)^2/(1+2*z k)

def collisionMean (f : ℝ → ℝ) : ℝ := (4/3)*circleMean (fun k => rate k*f k)

def kernelW (k l : ℝ) : ℝ := 8*(basisA k*basisB l+basisB k*basisA l)

def collisionAction (f : ℝ → ℝ) (k : ℝ) : ℝ :=
  2*(share k*collisionMean (fun l => (1-share l)*f l) +
    (1-share k)*collisionMean (fun l => share l*f l))

def theta : ℝ := 10-6*Real.sqrt 3

theorem basisA_literal (k : ℝ) : basisA k = Real.sin (k/2)^4 := by
  have hp : 1-Real.cos (k/2)^2 = Real.sin (k/2)^2 := by
    linarith only [Real.sin_sq_add_cos_sq (k/2)]
  rw [basisA, z_eq_cos_sq, hp]
  ring

theorem basisB_literal (k : ℝ) : basisB k = Real.sin (k/2)^2 * Real.cos (k/2)^2 := by
  have hp : 1-Real.cos (k/2)^2 = Real.sin (k/2)^2 := by
    linarith only [Real.sin_sq_add_cos_sq (k/2)]
  rw [basisB, z_eq_cos_sq, hp]
  ring

theorem rate_factor (k : ℝ) : rate k = (1-z k)*(1+2*z k) := by
  unfold rate basisA basisB
  ring

theorem share_denom_pos (k : ℝ) : 0 < 1+2*z k := by
  linarith only [(z_bounds k).1]

theorem rate_nonneg (k : ℝ) : 0 ≤ rate k := by
  rw [rate_factor]
  exact mul_nonneg (sub_nonneg.mpr (z_bounds k).2) (share_denom_pos k).le

theorem share_bounds (k : ℝ) : 0 ≤ share k ∧ share k ≤ 1 := by
  unfold share
  constructor
  · exact div_nonneg (sub_nonneg.mpr (z_bounds k).2) (share_denom_pos k).le
  · rw [div_le_iff₀ (share_denom_pos k)]
    linarith only [(z_bounds k).1]

theorem mode_bound (k : ℝ) : |mode k| ≤ 1/2 := by
  unfold mode
  exact abs_le.mpr ⟨by linarith only [(share_bounds k).1], by linarith only [(share_bounds k).2]⟩

theorem continuous_basisA : Continuous basisA := by
  unfold basisA
  exact (continuous_const.sub continuous_z).pow 2

theorem continuous_basisB : Continuous basisB := by
  unfold basisB
  exact continuous_z.mul (continuous_const.sub continuous_z)

theorem continuous_rate : Continuous rate := by
  unfold rate
  exact continuous_basisA.add (continuous_const.mul continuous_basisB)

theorem continuous_share : Continuous share := by
  unfold share
  exact (continuous_const.sub continuous_z).div
    (continuous_const.add (continuous_const.mul continuous_z)) (fun k => (share_denom_pos k).ne')

theorem continuous_mode : Continuous mode := continuous_share.sub continuous_const

theorem rate_share (k : ℝ) : rate k*share k = basisA k := by
  rw [rate_factor]
  unfold share basisA
  rw [← mul_div_assoc]
  apply (div_eq_iff (share_denom_pos k).ne').2
  ring

theorem rate_complement_share (k : ℝ) : rate k*(1-share k) = 3*basisB k := by
  have h := rate_share k
  unfold rate at *
  nlinarith only [h]

theorem rate_share_cross (k : ℝ) : rate k*(share k*(1-share k)) = 3*reducedCross k := by
  calc
    _ = (rate k*(1-share k))*share k := by ring
    _ = _ := by
      rw [rate_complement_share]
      unfold basisB share reducedCross
      ring

theorem circleMean_basisA : circleMean basisA = 3/8 := by
  have h : basisA = fun k => 1-2*z k+z k^2 := by
    funext k
    unfold basisA
    ring
  rw [h]
  simp only [circleMean_add (continuous_const.sub (continuous_const.mul continuous_z)) (continuous_z.pow 2),
    circleMean_sub continuous_const (continuous_const.mul continuous_z),
    circleMean_const, circleMean_scale, circleMean_z_sq, circleMean_z]
  norm_num

theorem circleMean_basisB : circleMean basisB = 1/8 := by
  have h : basisB = fun k => z k-z k^2 := by
    funext k
    unfold basisB
    ring
  rw [h, circleMean_sub continuous_z (continuous_z.pow 2), circleMean_z, circleMean_z_sq]
  norm_num

theorem circleMean_rate : circleMean rate = 3/4 := by
  unfold rate
  rw [circleMean_add continuous_basisA (continuous_const.mul continuous_basisB),
    circleMean_scale, circleMean_basisA, circleMean_basisB]
  norm_num

theorem reducedCross_division (k : ℝ) :
    reducedCross k = (1/2)*z k^2-(5/4)*z k+9/8-(9/8)*(1/(1+2*z k)) := by
  unfold reducedCross
  apply (div_eq_iff (share_denom_pos k).ne').2
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ (share_denom_pos k).ne']
  ring

theorem circleMean_reducedCross :
    circleMean reducedCross = 11/16 - (3/8)*Real.sqrt 3 := by
  have hd : Continuous (fun k => (9/8)*(1/(1+2*z k))) :=
    continuous_const.mul (continuous_const.div
      (continuous_const.add (continuous_const.mul continuous_z)) (fun k => (share_denom_pos k).ne'))
  have h₂ : Continuous (fun k => (1/2)*z k^2) := continuous_const.mul (continuous_z.pow 2)
  have h₁ : Continuous (fun k => (5/4)*z k) := continuous_const.mul continuous_z
  have h : reducedCross =
      fun k => (1/2)*z k^2-(5/4)*z k+9/8-(9/8)*(1/(1+2*z k)) :=
    funext reducedCross_division
  rw [h, circleMean_sub ((h₂.sub h₁).add continuous_const) hd,
    circleMean_add (h₂.sub h₁) continuous_const, circleMean_sub h₂ h₁]
  simp only [circleMean_scale, circleMean_z, circleMean_z_sq,
    circleMean_inv_one_add_two_z, circleMean_const]
  have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hp : Real.sqrt (3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs.ne'] <;> nlinarith only [hp]

theorem collisionMean_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    collisionMean (fun k => f k+g k) = collisionMean f+collisionMean g := by
  have h : (fun k => rate k*(f k+g k)) = (fun k => rate k*f k+rate k*g k) := by
    funext k
    ring
  unfold collisionMean
  rw [h, circleMean_add (continuous_rate.mul hf) (continuous_rate.mul hg)]
  ring

theorem collisionMean_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    collisionMean (fun k => f k-g k) = collisionMean f-collisionMean g := by
  have h : (fun k => rate k*(f k-g k)) = (fun k => rate k*f k-rate k*g k) := by
    funext k
    ring
  unfold collisionMean
  rw [h, circleMean_sub (continuous_rate.mul hf) (continuous_rate.mul hg)]
  ring

theorem collisionMean_scale (c : ℝ) (f : ℝ → ℝ) :
    collisionMean (fun k => c*f k) = c*collisionMean f := by
  have h : (fun k => rate k*(c*f k)) = (fun k => c*(rate k*f k)) := by
    funext k
    ring
  unfold collisionMean
  rw [h, circleMean_scale]
  ring

theorem collisionMean_one : collisionMean (fun _ => 1) = 1 := by
  unfold collisionMean
  simp only [mul_one]
  rw [circleMean_rate]
  norm_num

theorem collisionMean_const (c : ℝ) : collisionMean (fun _ => c) = c := by
  have h := collisionMean_scale c (fun _ => (1 : ℝ))
  simpa only [mul_one, collisionMean_one] using h

theorem collisionMean_share : collisionMean share = 1/2 := by
  unfold collisionMean
  rw [show (fun k => rate k*share k) = basisA from funext rate_share,
    circleMean_basisA]
  norm_num

theorem collisionMean_mode : collisionMean mode = 0 := by
  unfold mode
  rw [collisionMean_sub continuous_share continuous_const, collisionMean_share, collisionMean_const]
  norm_num

theorem collisionMean_cross :
    collisionMean (fun k => share k*(1-share k)) = 4*circleMean reducedCross := by
  unfold collisionMean
  rw [show (fun k => rate k*(share k*(1-share k))) = (fun k => 3*reducedCross k)
    from funext rate_share_cross, circleMean_scale]
  ring

theorem modeVariance :
    collisionMean (fun k => mode k^2) = 1/4 - 4*circleMean reducedCross := by
  have h : (fun k => mode k^2) = (fun k => 1/4-share k*(1-share k)) := by
    funext k
    unfold mode
    ring
  rw [h, collisionMean_sub continuous_const (continuous_share.mul (continuous_const.sub continuous_share)),
    collisionMean_const, collisionMean_cross]

theorem theta_eq_neg_variance : theta = -4 * collisionMean (fun k => mode k^2) := by
  rw [modeVariance, circleMean_reducedCross]
  unfold theta
  ring

theorem theta_bounds : -1 < theta ∧ theta < 0 := by
  have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hp : Real.sqrt (3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  unfold theta
  constructor <;> nlinarith only [hs, hp]

/-- Exactly the physical W/R transition, at every nonzero-rate mode. -/
theorem collisionAction_kernel (f : ℝ → ℝ) (hf : Continuous f) (k : ℝ) (hr : rate k ≠ 0) :
    circleMean (fun l => kernelW k l*f l)/rate k = collisionAction f k := by
  have hW : (fun l => kernelW k l*f l) =
      (fun l => (8*basisA k)*(basisB l*f l)+(8*basisB k)*(basisA l*f l)) := by
    funext l
    unfold kernelW
    ring
  have ha : collisionMean (fun l => share l*f l) = (4/3)*circleMean (fun l => basisA l*f l) := by
    unfold collisionMean
    have hp : (fun l => rate l*(share l*f l)) = (fun l => basisA l*f l) := by
      funext l
      rw [← mul_assoc, rate_share]
    rw [hp]
  have hb : collisionMean (fun l => (1-share l)*f l) = 4*circleMean (fun l => basisB l*f l) := by
    unfold collisionMean
    have hp : (fun l => rate l*((1-share l)*f l)) = (fun l => 3*(basisB l*f l)) := by
      funext l
      rw [← mul_assoc, rate_complement_share]
      ring
    rw [hp, circleMean_scale]
    ring
  rw [hW, circleMean_add (continuous_const.mul (continuous_basisB.mul hf))
    (continuous_const.mul (continuous_basisA.mul hf)), circleMean_scale, circleMean_scale,
    collisionAction, ha, hb]
  have h1 := rate_share k
  have h2 := rate_complement_share k
  rw [← h1]
  have hb' : basisB k = rate k*(1-share k)/3 := by linarith only [h2]
  rw [hb']
  field_simp [hr] <;> ring

theorem collisionAction_rank_two (f : ℝ → ℝ) (hf : Continuous f) (k : ℝ) :
    collisionAction f k =
      collisionMean f-4*mode k*collisionMean (fun l => mode l*f l) := by
  have hu : (fun l => share l*f l) = (fun l => (1/2)*f l+mode l*f l) := by
    funext l
    unfold mode
    ring
  have hv : (fun l => (1-share l)*f l) = (fun l => (1/2)*f l-mode l*f l) := by
    funext l
    unfold mode
    ring
  rw [collisionAction, hu, hv, collisionMean_add (continuous_const.mul hf) (continuous_mode.mul hf),
    collisionMean_sub (continuous_const.mul hf) (continuous_mode.mul hf),
    collisionMean_scale]
  unfold mode
  ring

theorem collisionAction_one (k : ℝ) : collisionAction (fun _ => 1) k = 1 := by
  rw [collisionAction_rank_two _ continuous_const, collisionMean_one]
  simp only [mul_one, collisionMean_mode, mul_zero, sub_zero]

theorem collisionAction_mode (k : ℝ) : collisionAction mode k = theta*mode k := by
  rw [collisionAction_rank_two mode continuous_mode, collisionMean_mode, theta_eq_neg_variance]
  simp only [pow_two]
  ring

theorem kernelW_symmetric (k l : ℝ) : kernelW k l = kernelW l k := by
  unfold kernelW
  ring

theorem kernelW_nonneg (k l : ℝ) : 0 ≤ kernelW k l := by
  unfold kernelW basisA basisB
  exact mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg (sq_nonneg _) (mul_nonneg (z_bounds l).1 (sub_nonneg.mpr (z_bounds l).2)))
    (mul_nonneg (mul_nonneg (z_bounds k).1 (sub_nonneg.mpr (z_bounds k).2)) (sq_nonneg _)))

theorem kernelW_row_mean (k : ℝ) : circleMean (kernelW k) = rate k := by
  have h : kernelW k = (fun l => (8*basisA k)*basisB l+(8*basisB k)*basisA l) := by
    funext l
    unfold kernelW
    ring
  rw [h, circleMean_add (continuous_const.mul continuous_basisB)
    (continuous_const.mul continuous_basisA), circleMean_scale, circleMean_scale,
    circleMean_basisA, circleMean_basisB]
  unfold rate
  ring

theorem collisionMean_stationary (f : ℝ → ℝ) (hf : Continuous f) :
    collisionMean (collisionAction f) = collisionMean f := by
  have h : collisionAction f = (fun k => collisionMean f -
      (4*collisionMean (fun l => mode l*f l))*mode k) := by
    funext k
    rw [collisionAction_rank_two f hf]
    ring
  rw [h, collisionMean_sub continuous_const (continuous_const.mul continuous_mode),
    collisionMean_const, collisionMean_scale, collisionMean_mode, mul_zero, sub_zero]

end AcousticR2
