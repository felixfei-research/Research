import SemidiskSmoothAbs
import SemidiskSmoothCore
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def absGraph {Ω:Set Point} (δ:ℝ) (hδ:0<δ) (f:Point→ℝ) (hf:ContDiff ℝ ∞ f)
    (hc:HasCompactSupport f) (hs:tsupport f⊆Ω) : H10 Ω :=
  smoothGraph (smoothAbs δ ∘ f) ((smoothAbs_contDiff hδ).comp hf)
    (hc.mono (smoothAbs_support hδ f)) ((closure_mono (smoothAbs_support hδ f)).trans hs)

theorem absGraph_ae {Ω:Set Point} {δ:ℝ} (hδ:0<δ) (f:Point→ℝ) (hf:ContDiff ℝ ∞ f)
    (hc:HasCompactSupport f) (hs:tsupport f⊆Ω) :
    (mass Ω (absGraph δ hδ f hf hc hs):Point→ℝ)=ᵐ[(volume:Measure Point)] smoothAbs δ ∘ f ∧
    (grad Ω (absGraph δ hδ f hf hc hs):Point→EuclideanSpace ℝ (Fin 2))=ᵐ[(volume:Measure Point)] actualGradient (smoothAbs δ ∘ f) :=
  smoothGraph_ae _ _ _ _

theorem absGraph_nonneg {Ω:Set Point} {δ:ℝ} (hδ:0<δ) (f:Point→ℝ) (hf:ContDiff ℝ ∞ f)
    (hc:HasCompactSupport f) (hs:tsupport f⊆Ω) :
    ∀ᵐ z ∂(volume:Measure Point),0≤mass Ω (absGraph δ hδ f hf hc hs) z := by
  filter_upwards [(absGraph_ae hδ f hf hc hs).1] with z hz
  rw [hz];exact (smoothAbs_bounds hδ (f z)).1

theorem absGraph_norm_le {Ω:Set Point} {δ:ℝ} (hδ:0<δ) (f:Point→ℝ) (hf:ContDiff ℝ ∞ f)
    (hc:HasCompactSupport f) (hs:tsupport f⊆Ω) :
    ‖absGraph δ hδ f hf hc hs‖≤‖smoothGraph f hf hc hs‖ := by
  have hm : ‖mass Ω (absGraph δ hδ f hf hc hs)‖≤‖mass Ω (smoothGraph f hf hc hs)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(absGraph_ae hδ f hf hc hs).1,(smoothGraph_ae f hf hc hs).1] with z hz hz'
    rw [hz,hz',Function.comp_apply,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (smoothAbs_bounds hδ (f z)).1]
    exact (smoothAbs_bounds hδ (f z)).2.1
  have hg : ‖grad Ω (absGraph δ hδ f hf hc hs)‖≤‖grad Ω (smoothGraph f hf hc hs)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(absGraph_ae hδ f hf hc hs).2,(smoothGraph_ae f hf hc hs).2] with z hz hz'
    rw [hz,hz']
    exact smoothAbs_gradient_le hδ hf z
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [graph_norm,graph_norm]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hm 2) (pow_le_pow_left₀ (norm_nonneg _) hg 2)

def absDelta (n:ℕ) : ℝ := 1/((n:ℝ)+1)

theorem absDelta_pos (n:ℕ) : 0<absDelta n := by unfold absDelta; positivity

theorem absDelta_tendsto : Tendsto absDelta atTop (𝓝 0) := by
  unfold absDelta
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem absGraph_mass_limit {Ω:Set Point} (f:Point→ℝ) (hf:ContDiff ℝ ∞ f)
    (hc:HasCompactSupport f) (hs:tsupport f⊆Ω) :
    Tendsto (fun n=>‖mass Ω (absGraph (absDelta n) (absDelta_pos n) f hf hc hs)‖)
      atTop (𝓝 ‖mass Ω (smoothGraph f hf hc hs)‖) := by
  let m:=mass Ω (smoothGraph f hf hc hs)
  let a (n:ℕ):=mass Ω (absGraph (absDelta n) (absDelta_pos n) f hf hc hs)
  have hm:MemLp f 2 volume:=hf.continuous.memLp_of_hasCompactSupport hc
  have H : Tendsto (fun n=>∫ z,(smoothAbs (absDelta n) (f z))^2) atTop (𝓝 (∫ z,(f z)^2)) := by
    apply tendsto_integral_of_dominated_convergence (fun z=>(f z)^2)
    · intro n
      exact (((smoothAbs_contDiff (absDelta_pos n)).comp hf).continuous.pow 2).aestronglyMeasurable
    · exact hm.integrable_sq
    · intro n
      filter_upwards with z
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (smoothAbs_bounds (absDelta_pos n) (f z)).1 (smoothAbs_bounds (absDelta_pos n) (f z)).2.1 2).trans_eq (sq_abs _)
    · filter_upwards with z
      have hL:Tendsto (fun n=>|f z|-absDelta n) atTop (𝓝 |f z|) := by simpa using tendsto_const_nhds.sub absDelta_tendsto
      have h:=tendsto_of_tendsto_of_tendsto_of_le_of_le hL tendsto_const_nhds
        (fun n=>(smoothAbs_bounds (absDelta_pos n) (f z)).2.2) (fun n=>(smoothAbs_bounds (absDelta_pos n) (f z)).2.1)
      simpa [sq_abs] using h.pow 2
  have hA(n:ℕ):‖a n‖^2=∫ z,(smoothAbs (absDelta n) (f z))^2 := by
    rw [endo_Lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [(absGraph_ae (absDelta_pos n) f hf hc hs).1] with z hz
    change a n z=_ at hz
    rw [hz];rfl
  have hM:‖m‖^2=∫ z,(f z)^2 := by
    rw [endo_Lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [(smoothGraph_ae f hf hc hs).1] with z hz
    change m z=_ at hz
    rw [hz]
  simp_rw [←hA,←hM] at H
  have H' := Real.continuous_sqrt.continuousAt.tendsto.comp H
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using H'

#print axioms absGraph_nonneg
#print axioms absGraph_norm_le
#print axioms absGraph_mass_limit
end SemidiskPhysical
