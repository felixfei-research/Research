import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

open Set Filter MeasureTheory
open scoped ENNReal BoundedContinuousFunction
namespace ZwartFixed
noncomputable section

variable {W : Type*} [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [HasOuterApproxClosed W]

def clamp₀₁ (r : ℝ) : ℝ := max 0 (min 1 r)

lemma clamp_mem (r : ℝ) : clamp₀₁ r∈Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

def bandCut (lo hi : W→ℝ) (a b : ℝ) (x : W) :=
  clamp₀₁ (2*lo x/a-1)*clamp₀₁ (b+1-hi x)

lemma band_cut_bound (lo hi : W→ℝ) (a b : ℝ) (x : W) : bandCut lo hi a b x∈Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (clamp_mem _).1 (clamp_mem _).1,
    mul_le_one₀ (clamp_mem _).2 (clamp_mem _).1 (clamp_mem _).2⟩

lemma band_cut_one (lo hi : W→ℝ) {a b : ℝ} (ha : 0<a) {x : W}
    (hl : a≤lo x) (hh : hi x≤b) : bandCut lo hi a b x=1 := by
  have h1 : 1≤2*lo x/a-1 := by
    apply (le_sub_iff_add_le).mpr
    exact (le_div_iff₀ ha).mpr (by linarith)
  have h2 : 1≤b+1-hi x := by linarith
  simp [bandCut,clamp₀₁,min_eq_left h1,min_eq_left h2]

lemma band_cut_zero (lo hi : W→ℝ) {a b : ℝ} (ha : 0<a) {x : W}
    (hx : lo x<a/2 ∨ b+1<hi x) : bandCut lo hi a b x=0 := by
  rcases hx with hx|hx
  · have hh : 2*lo x/a-1≤0 := by
      apply (sub_nonpos.mpr ?_)
      exact (div_le_iff₀ ha).mpr (by linarith)
    simp [bandCut,clamp₀₁,min_eq_right (hh.trans (by norm_num : (0:ℝ)≤1)),max_eq_left hh]
  · have hh : b+1-hi x≤0 := by linarith
    simp [bandCut,clamp₀₁,min_eq_right (hh.trans (by norm_num : (0:ℝ)≤1)),max_eq_left hh]

def bandBound (lo hi : W→ℝ) (hlo : Continuous lo) (hhi : Continuous hi) (a b : ℝ) : W→ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (bandCut lo hi a b) (by unfold bandCut clamp₀₁; fun_prop)
    1 (fun x=>by rw [Real.norm_of_nonneg (band_cut_bound lo hi a b x).1]; exact (band_cut_bound lo hi a b x).2)

variable (P L : Measure W) [IsFiniteMeasure P] [IsFiniteMeasure L]

set_option maxHeartbeats 500000 in
theorem actual_positive_band_separator (lo hi : W→ℝ) (hlo : Continuous lo) (hhi : Continuous hi)
    {a b : ℝ} (ha : 0<a) (E : Set W) (hE : MeasurableSet E)
    (hP : 0<P E) (hL : L E=0) (hBand : ∀ x∈E, a≤lo x ∧ hi x≤b) :
    ∃ F : W→ᵇ ℝ, (∀ x, lo x<a/2 ∨ b+1<hi x → F x=0) ∧
      (∫ x,F x ∂P) ≠ (∫ x,F x ∂L) := by
  let χ := bandBound lo hi hlo hhi a b
  let f := fun x=> Real.toNNReal (χ x)
  let w := fun x => (f x : ℝ≥0∞)
  have hf : Measurable f := χ.continuous.measurable.real_toNNReal
  have hw : Measurable w := hf.coe_nnreal_ennreal
  have hb (x : W) : w x≤1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (band_cut_bound lo hi a b x).2
  have hbd {μ : Measure W} : μ.withDensity w ≤ μ := by
    calc μ.withDensity w ≤ μ.withDensity 1 := withDensity_mono (Filter.Eventually.of_forall hb)
      _ = μ := withDensity_one
  have hfinite (μ : Measure W) [IsFiniteMeasure μ] : IsFiniteMeasure (μ.withDensity w) :=
    isFiniteMeasure_of_le μ hbd
  letI := hfinite P
  letI := hfinite L
  have hUnequal : P.withDensity w≠L.withDensity w := by
    intro he
    have H (x : W) (hx : x∈E) : w x=1 := ENNReal.ofReal_eq_one.mpr
      (band_cut_one lo hi ha (hBand x hx).1 (hBand x hx).2)
    have he₁ : P.withDensity w E=P E := by
      rw [withDensity_apply _ hE]
      rw [setLIntegral_congr_fun hE (fun x hx => H x hx)]
      simp
    exact hP.ne' (he₁.symm.trans ((congrArg (fun μ : Measure W=> μ E) he).trans
      (le_antisymm ((hbd (μ:=L) E).trans_eq hL) bot_le)))
  obtain ⟨U,hU⟩ : ∃ U : W→ᵇ ℝ, (∫ x,U x ∂P.withDensity w) ≠ (∫ x,U x ∂L.withDensity w) := by
    by_contra! hchecked
    exact hUnequal (ext_of_forall_integral_eq_of_IsFiniteMeasure hchecked)
  refine ⟨χ*U, fun x h => ?_,?_⟩
  · change χ x*U x=0
    exact mul_eq_zero_of_left (band_cut_zero lo hi ha h) _
  · have h (μ : Measure W) : (∫ x, (χ*U) x ∂μ) = ∫ x,U x ∂μ.withDensity w := by
      rw [integral_withDensity_eq_integral_smul hf U]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change χ x*U x=(Real.toNNReal (χ x):ℝ)*U x
      have hp : 0≤χ x := (band_cut_bound lo hi a b x).1
      rw [Real.coe_toNNReal _ hp]
    rwa [h,h]
end
end ZwartFixed
