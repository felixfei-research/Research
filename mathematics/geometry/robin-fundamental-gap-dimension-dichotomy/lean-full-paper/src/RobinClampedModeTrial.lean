import RobinBoundedLipschitzProducts
noncomputable section
open Set Filter Real
open scoped Topology NNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1200000
def modeClamp (a b x:ℝ):=min b (max a x)
theorem mode_clamp_lip (a b:ℝ):LipschitzWith 1 (modeClamp a b):=(LipschitzWith.id.const_max a).const_min b
theorem mode_clamp_mem {a b:ℝ} (hab:a≤b) (x:ℝ):modeClamp a b x∈Icc a b:=
  ⟨le_min hab (le_max_left _ _),min_le_left _ _⟩
theorem mode_clamp_eq {a b x:ℝ} (hx:x∈Icc a b):modeClamp a b x=x:=by
  simp [modeClamp,max_eq_right hx.1,min_eq_right hx.2]
def clampedModeTrial (a b : ℝ) (k c g : ℝ→ℝ) (z : Point 2) :=
  g (euclideanX z)*cos (k (modeClamp a b (euclideanX z))*(modeClamp (-1) 1 (euclideanY z)-c (modeClamp a b (euclideanX z))))
theorem clamped_mode_trial_lipschitz {a b : ℝ} (hab:a≤b) {k c g:ℝ→ℝ}
    {Lk Lc Lg : ℝ≥0} (hk:LipschitzOnWith Lk k (Icc a b))
    (hc:LipschitzOnWith Lc c (Icc a b)) (hg:LipschitzWith Lg g)
    {B C G:ℝ} (hB:0≤B) (hC:0≤C) (hG:0≤G)
    (hkb:∀ x∈Icc a b,|k x| ≤B) (hcb:∀ x∈Icc a b,|c x| ≤C) (hgb:∀ x,|g x| ≤G) :
    ∃ L : ℝ≥0,LipschitzWith L (clampedModeTrial a b k c g) := by
  let X (z:Point 2):=modeClamp a b (euclideanX z)
  let Y (z:Point 2):=modeClamp (-1) 1 (euclideanY z)
  have hX : LipschitzWith 1 X:=by simpa [X,Function.comp_def] using (mode_clamp_lip a b).comp euclideanX_lipschitz
  have hY : LipschitzWith 1 Y:=by simpa [Y,Function.comp_def] using (mode_clamp_lip (-1) 1).comp euclideanY_lipschitz
  have hK : LipschitzWith Lk (k∘X):=by
    rw [←lipschitzOnWith_univ]
    simpa only [mul_one] using hk.comp (hX.lipschitzOnWith (s:=univ)) (fun z _=>mode_clamp_mem hab (euclideanX z))
  have hC' : LipschitzWith Lc (c∘X):=by
    rw [←lipschitzOnWith_univ]
    simpa only [mul_one] using hc.comp (hX.lipschitzOnWith (s:=univ)) (fun z _=>mode_clamp_mem hab (euclideanX z))
  have hF:=hY.sub hC'
  have hF' (z:Point 2):|(Y-(c∘X)) z| ≤1+C:=by
    have Hz:=mode_clamp_mem (show (-1:ℝ)≤1 by norm_num) (euclideanY z)
    change |Y z-c (X z)| ≤1+C
    exact (abs_sub _ _).trans (add_le_add (abs_le.mpr ⟨Hz.1,Hz.2⟩) (hcb _ (mode_clamp_mem hab _)))
  have hP:=bounded_lipschitz_mul hK hF hB (by linarith : 0≤1+C)
    (fun z=>hkb _ (mode_clamp_mem hab _)) hF'
  have hCos:=abs_cos_lipschitz.comp hP
  have hG':LipschitzWith Lg (g∘euclideanX):=by simpa using hg.comp euclideanX_lipschitz
  have hT:=bounded_lipschitz_mul hG' hCos hG zero_le_one (fun z=>hgb _) (fun z=>abs_cos_le_one _)
  exact ⟨_,hT⟩
#print axioms mode_clamp_lip
#print axioms mode_clamp_mem
#print axioms mode_clamp_eq
#print axioms clamped_mode_trial_lipschitz
end RobinFull
