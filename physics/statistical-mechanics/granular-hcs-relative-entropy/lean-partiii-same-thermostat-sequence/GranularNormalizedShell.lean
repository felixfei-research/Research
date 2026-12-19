import GranularShellJets
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace GranularLocal

structure ShellBump (φ : ℝ→ℝ) : Prop where
  smooth : ContDiff ℝ (↑(⊤:ℕ∞)) φ
  nonneg : ∀ x,0≤φ x
  outside : ∀ x∉Ioo (0:ℝ) 1, φ x=0
  positive : ∃ u∈Ioo (0:ℝ) 1,0<φ u

lemma ShellBump.zero_le_left {φ : ℝ→ℝ} (h : ShellBump φ) (x : ℝ) (hx : x≤0) : φ x=0 :=
  h.outside x (fun hh=>not_lt_of_ge hx hh.1)

lemma ShellBump.zero_outside_closed {φ : ℝ→ℝ} (h : ShellBump φ) (x : ℝ) (hx : x∉Icc (0:ℝ) 1) :
    φ x=0 := h.outside x (fun hh=>hx ⟨hh.1.le,hh.2.le⟩)

lemma raw_shell_hasCompactSupport {φ : ℝ→ℝ} (hφ : ShellBump φ) (R : ℝ) :
    HasCompactSupport (rawRadialShell φ R) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Vel) (R+1))
  intro v hv
  rw [mem_closedBall_zero_iff]
  by_contra hn
  exact hv (hφ.outside _ (fun ht=>hn (by linarith [ht.2])))

lemma raw_shell_integrable {φ : ℝ→ℝ} (hφ : ShellBump φ) (R : ℝ) :
    Integrable (rawRadialShell φ R) := by
  exact (hφ.smooth.continuous.comp (continuous_norm.sub continuous_const)).integrable_of_hasCompactSupport
    (raw_shell_hasCompactSupport hφ R)

noncomputable def rawShellNormalization (φ : ℝ→ℝ) (R : ℝ) := ∫ v,rawRadialShell φ R v
noncomputable def normalizedHotShell (φ : ℝ→ℝ) (lam R : ℝ) : Vel→ℝ :=
  (Real.exp (-lam*R)/rawShellNormalization φ R) • rawRadialShell φ R

lemma normalization_uniform_positive {φ : ℝ→ℝ} (hφ : ShellBump φ) (e : UnitSphere) :
    ∃ c>0,∀ R≥1,c≤rawShellNormalization φ R := by
  obtain ⟨u,hu,hp⟩ := hφ.positive
  let a := φ u / 2
  have ha : 0<a := by dsimp [a]; positivity
  have he : ‖(e:Vel)‖=1 := by simpa [mem_sphere_iff_norm] using e.property
  obtain ⟨d,hd,hdP⟩ := Metric.continuousAt_iff.mp hφ.smooth.continuous.continuousAt a ha
  let c := a * (volume : Measure Vel).real (ball 0 d)
  have hvb (x : Vel) : (volume : Measure Vel) (ball x d) = volume (ball (0:Vel) d) := by
    rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  have hc : 0<c := mul_pos ha (ENNReal.toReal_pos
    (measure_ball_pos (μ:=volume) (0:Vel) hd).ne'
    (measure_ball_lt_top (μ:=volume) (x:= (0:Vel)) (r:=d)).ne)
  refine ⟨c,hc,fun R hR=>?_⟩
  let z := (R+u) • (e:Vel)
  have hz : ‖z‖=R+u := by
    dsimp [z]; rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos (by linarith [hu.1])]
  have hpt (v : Vel) (hv : v∈ball z d) : a≤rawRadialShell φ R v := by
    have hb : dist (‖v‖-R) u<d := by
      have hi := abs_norm_sub_norm_le v z
      rw [Real.dist_eq,show (‖v‖-R)-u=‖v‖-‖z‖ by rw [hz]; ring]
      exact hi.trans_lt (by simpa [dist_eq_norm] using hv)
    have hh := hdP hb
    rw [Real.dist_eq] at hh
    unfold rawRadialShell
    dsimp [a] at hh ⊢
    linarith [(abs_lt.mp hh).1]
  have hf : Integrable (rawRadialShell φ R) := raw_shell_integrable hφ R
  have hs : Integrable ((ball z d).indicator (fun _=>a)) :=
    (integrableOn_const (μ:=volume) (s:=ball z d) (measure_ball_lt_top (μ:=volume)).ne).integrable_indicator measurableSet_ball
  have hi := integral_mono hs hf (fun v=>by
    by_cases hv : v∈ball z d
    · rw [indicator_of_mem hv]; exact hpt v hv
    · rw [indicator_of_notMem hv]; exact hφ.nonneg _)
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,Measure.real,hvb,mul_comm] at hi
  exact hi

lemma actual_normalized_shell_mass {φ : ℝ→ℝ} (hφ : ShellBump φ) (e : UnitSphere)
    {R : ℝ} (hR : 1≤R) (lam : ℝ) : moment 0 (normalizedHotShell φ lam R)=Real.exp (-lam*R) := by
  obtain ⟨c,hc,hcP⟩ := normalization_uniform_positive hφ e
  unfold normalizedHotShell
  rw [moment_smul,moment_zero]
  change _ / rawShellNormalization φ R * rawShellNormalization φ R=_
  exact div_mul_cancel₀ _ (hc.trans_le (hcP R hR)).ne'

end GranularLocal
