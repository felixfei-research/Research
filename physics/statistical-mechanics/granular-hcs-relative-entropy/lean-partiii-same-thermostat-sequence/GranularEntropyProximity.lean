import GranularProximitySequence
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace GranularLocal

lemma local_entropy_two_sided {g f : ℝ} (hg : 0<g) (hf : 0<f) :
    0≤entropyDensity g f ∧ entropyDensity g f≤ |f-g| * |Real.log (f/g)| := by
  have hgg : entropyDensity g g=0 := by simp [entropyDensity,entropyCore,div_self hg.ne']
  constructor
  · have h := entropy_density_support hg hg hf.le
    rwa [hgg,div_self hg.ne',Real.log_one,mul_zero,add_zero] at h
  · have h := entropy_density_support hg hf hg.le
    rw [hgg] at h
    calc
      _ ≤ (f-g)*Real.log (f/g) := by linarith
      _ ≤ _ := by rw [←abs_mul]; exact le_abs_self _

lemma entropy_proximity_from_weighted {g : Vel→ℝ} (hg : Continuous g) (hg0 : ∀ v,0<g v)
    (D : ℝ→Vel→ℝ) {s : ℝ} (hs : 0<s)
    (hL : Tendsto (fun R=>weightedExpDifference s (D R)) atTop (𝓝 0))
    {T : ℝ} (hT : 0≤T)
    (hData : ∀ᶠ R in atTop, Continuous (D R) ∧ HasCompactSupport (D R) ∧
      (∀ v,0<(g+D R) v) ∧ ∀ v,|testLog (g+D R) g v|≤T*(1+‖v‖)) :
    Tendsto (fun R=>relativeEntropy volume (g+D R) g) atTop (𝓝 0) := by
  let K := T*(1+s⁻¹)
  have hK : 0≤K := by dsimp [K]; positivity
  have hLim : Tendsto (fun R=>K*weightedExpDifference s (D R)) atTop (𝓝 0) := by simpa using hL.const_mul K
  refine squeeze_zero' ?_ ?_ hLim
  · filter_upwards [hData] with R hR
    exact integral_nonneg (fun v=>(local_entropy_two_sided (hg0 v) (hR.2.2.1 v)).1)
  · filter_upwards [hData] with R hR
    unfold relativeEntropy
    let f := g+D R
    let w := fun v : Vel=>Real.exp (s*‖v‖)*|D R v|
    have hpt (v : Vel) : entropyDensity (g v) (f v)≤K*w v := by
      have hh := (local_entropy_two_sided (hg0 v) (hR.2.2.1 v)).2
      have hfd : f v-g v=D R v := by dsimp [f]; ring
      rw [hfd] at hh
      refine hh.trans ?_
      have he := Real.add_one_le_exp (s*‖v‖)
      have h1 : 1≤Real.exp (s*‖v‖) := Real.one_le_exp (mul_nonneg hs.le (norm_nonneg _))
      have h2 : ‖v‖≤s⁻¹*Real.exp (s*‖v‖) := by
        apply (le_inv_mul_iff₀ hs).2
        linarith
      have h3 : 1+‖v‖≤(1+s⁻¹)*Real.exp (s*‖v‖) := by linarith
      have h4 := mul_le_mul_of_nonneg_left (hR.2.2.2 v) (abs_nonneg (D R v))
      have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hT) (abs_nonneg (D R v))
      exact h4.trans (h5.trans_eq (by dsimp [K,w]; ring))
    have hi : Integrable w := ((Real.continuous_exp.comp
      (continuous_const.mul continuous_norm)).mul hR.1.abs).integrable_of_hasCompactSupport
        (hR.2.1.abs.mul_left)
    have hmeas : Continuous (fun v=>entropyDensity (g v) (f v)) := by
      have hf : Continuous f := hg.add hR.1
      have hQ := hf.div hg (fun x=>(hg0 x).ne')
      have hlog := hQ.log (fun x=>(div_pos (hR.2.2.1 x) (hg0 x)).ne')
      exact hg.mul (((hQ.mul hlog).sub hQ).add continuous_const)
    have hj : Integrable (fun v=>entropyDensity (g v) (f v)) :=
      (hi.const_mul K).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun v=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (local_entropy_two_sided (hg0 v) (hR.2.2.1 v)).1]
        exact hpt v)
    exact (integral_mono hj (hi.const_mul K) hpt).trans_eq (integral_const_mul K w)

def RadialDensity (f : Vel→ℝ) : Prop := ∀ x y : Vel, ‖x‖=‖y‖ → f x=f y

lemma radial_density_zero_momentum {f : Vel→ℝ} (hf : RadialDensity f) :
    (∫ v : Vel,f v • v)=0 := by
  let G := fun v : Vel=>f v • v
  have h : (∫ x,G (-x))=∫ x,G x := (Measure.measurePreserving_neg (volume : Measure Vel)).integral_comp
    (MeasurableEquiv.neg Vel).measurableEmbedding G
  have he : (fun x=>G (-x)) = fun x=>-G x := by
    funext x; simp [G,hf (-x) x (norm_neg x)]
  rw [he,integral_neg] at h
  change (∫ x,G x)=0
  have H : (2:ℝ) • (∫ x,G x)=0 := by
    rw [two_smul]
    exact (congrArg (fun v : Vel=>v+(∫ x,G x)) h).symm.trans
      (neg_add_cancel _)
  exact (smul_eq_zero.mp H).resolve_left (by norm_num)

lemma physical_partIII_radial {g b ρ₀ ρ₁ : Vel→ℝ} (hg : RadialDensity g)
    (hb : RadialDensity b) (h₀ : RadialDensity ρ₀) (h₁ : RadialDensity ρ₁)
    (φ : ℝ→ℝ) (lam : ℝ) {R : ℝ} (hR : 1≤R) :
    RadialDensity (physicalPartIIIInitial g φ b ρ₀ ρ₁ lam R) := by
  intro x y hxy
  simp only [physicalPartIIIInitial,physicalPartIIIDifference,actualPartIIITail,normalizedHotShell,
    rawRadialShell,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [hg x y hxy,h₀ x y hxy,h₁ x y hxy,hxy]
  simp only [exactFiller_apply lam R (zero_lt_one.trans_le hR),
    hb (R⁻¹•x) (R⁻¹•y) (by simp [norm_smul,hxy])]

end GranularLocal
