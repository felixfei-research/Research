import VBPushEnergy
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroCollapse VirasoroDistance

theorem vb_coeff_add {f g : ℝ→ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    coeff (fun x=>f x+g x) k=coeff f k+coeff g k := by
  unfold coeff
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add ((hf.mul (show Continuous (twist k) by unfold twist; fun_prop)).intervalIntegrable ..)
      ((hg.mul (show Continuous (twist k) by unfold twist; fun_prop)).intervalIntegrable ..)]
  ring

theorem vb_push_critical (g : SmoothLift) : ∃ K : ℝ,0≤K ∧
    ∀ (f : ℝ→ℂ),ContDiff ℝ ∞ f → Periodic f period →
      normSq (1/2) (vbPush g f)≤ENNReal.ofReal K*normSq (1/2) f := by
  obtain ⟨C,hC,hE⟩ := vb_push_energy g
  refine ⟨24*C,by positivity,?_⟩
  intro f hs hp
  let l (n : ℕ) := vbLowFun n f
  let h (n : ℕ) := vbHighFun n f
  have hls (n : ℕ) : ContDiff ℝ ∞ (l n) := vb_low_smooth n f
  have hlp (n : ℕ) : Periodic (l n) period := vb_low_periodic n f
  have hhs (n : ℕ) : ContDiff ℝ ∞ (h n) := hs.sub (hls n)
  have hhp (n : ℕ) : Periodic (h n) period := hp.sub (hlp n)
  have hadd (n : ℕ) (k : ℤ) : coeff (vbPush g f) k=
      coeff (vbPush g (l n)) k+coeff (vbPush g (h n)) k := by
    rw [←vb_coeff_add (vb_push_smooth g (hls n)).continuous (vb_push_smooth g (hhs n)).continuous]
    congr 1
    funext x
    rw [←vb_push_add]
    congr 1
    funext x
    unfold l h vbHighFun
    ring
  have h1 (n : ℕ) : vbSpectral 1 (coeff (vbPush g (l n)))≤ENNReal.ofReal C*vbSpectral 1 (vbLow n (coeff f)) := by
    have H := (hE (l n) (hls n) (hlp n)).2
    change vbSpectral 1 (coeff (vbPush g (l n)))≤ENNReal.ofReal C*vbSpectral 1 (coeff (l n)) at H
    rwa [show coeff (l n)=vbLow n (coeff f) from funext (vb_coeff_low n f)] at H
  have h0 (n : ℕ) : vbSpectral 0 (coeff (vbPush g (h n)))≤ENNReal.ofReal C*vbSpectral 0 (vbHigh n (coeff f)) := by
    have H := (hE (h n) (hhs n) (hhp n)).1
    change vbSpectral 0 (coeff (vbPush g (h n)))≤ENNReal.ofReal C*vbSpectral 0 (coeff (h n)) at H
    rwa [show coeff (h n)=vbHigh n (coeff f) from funext (vb_coeff_high hs.continuous n)] at H
  have H := vb_interpolate_operator (coeff f) (coeff (vbPush g f)) (fun n=>coeff (vbPush g (l n))) (fun n=>coeff (vbPush g (h n))) (ENNReal.ofReal C) hadd h1 h0
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤24),ENNReal.ofReal_ofNat]
  exact H

#print axioms vb_push_critical
end VirasoroFull
