import WassersteinHermiteRankSuffDraft
import WassersteinHermiteTraceDraft

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def gaussianMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (c : ℝ≥0) : Measure E :=
  volume.withDensity fun x=>gaussianShape c x

def gaussianConstant (E : Type*) [AddCommGroup E] [Module ℝ E] : ℝ≥0 :=
  ⟨(2*Real.pi)^(-(Module.finrank ℝ E:ℝ)/2), by positivity⟩

theorem gaussianConstant_pos : 0<gaussianConstant E := by
  change 0<(2*Real.pi)^(-(Module.finrank ℝ E:ℝ)/2)
  positivity

theorem gaussianMeasure_locallyFinite (c : ℝ≥0) : IsLocallyFiniteMeasure (gaussianMeasure E c) := by
  have h := gaussianShape_moment (E:=E) c 0 (by norm_num)
  simp only [Real.rpow_zero] at h
  letI : IsFiniteMeasure (gaussianMeasure E c) :=
    (integrable_const_iff_isFiniteMeasure (show (1:ℝ) ≠ 0 by norm_num)).mp h
  infer_instance

theorem CubicTensor.hermite_integrable (c : ℝ≥0) (p : ℝ) (hp : 0≤p)
    (K : CubicTensor E) (tr : E) :
    Integrable (fun x=>‖K.hermiteField tr x‖^p) (gaussianMeasure E c) := by
  let A := ‖K.leftMap‖+‖tr‖+1
  refine ((gaussianShape_moment (E:=E) c (2*p) (by positivity)).const_mul (A^p)).mono' ?_ ?_
  · exact ((K.hermiteField_smooth tr (m:=1)).continuous.norm.rpow_const (fun _=>.inr hp)).aestronglyMeasurable
  filter_upwards [] with x
  change ‖‖K.hermiteField tr x‖^p‖ ≤ A^p*(1+‖x‖)^(2*p)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact (Real.rpow_le_rpow (norm_nonneg _) (K.hermite_norm_le tr x) hp).trans_eq (by
    rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_two,←Real.rpow_mul (by positivity)])

theorem norm_power_add_integrable (p : ℝ) (hp : 0≤p) (μ : Measure E)
    (V W : E → E) (hV : AEStronglyMeasurable V μ) (hW : AEStronglyMeasurable W μ)
    (hI : Integrable (fun x=>‖V x‖^p) μ) (hJ : Integrable (fun x=>‖W x‖^p) μ) :
    Integrable (fun x=>‖V x+W x‖^p) μ := by
  refine ((hI.add hJ).const_mul ((2:ℝ)^p)).mono' ?_ ?_
  · exact ((hV.add hW).norm).aemeasurable.pow_const _ |>.aestronglyMeasurable
  filter_upwards [] with x
  change ‖‖V x+W x‖^p‖ ≤ (2:ℝ)^p*(‖V x‖^p+‖W x‖^p)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rcases le_total ‖V x‖ ‖W x‖ with h|h
  · have h0 : ‖V x+W x‖≤2*‖W x‖ := (norm_add_le _ _).trans (by linarith)
    exact (Real.rpow_le_rpow (norm_nonneg _) h0 hp).trans (by
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
      gcongr
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))
  · have h0 : ‖V x+W x‖≤2*‖V x‖ := (norm_add_le _ _).trans (by linarith)
    exact (Real.rpow_le_rpow (norm_nonneg _) h0 hp).trans (by
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
      gcongr
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))

theorem dual_pair_integrable (p : ℝ) (hp : 2≤p) (μ : Measure E)
    (V W : E → E) (hV : Continuous V) (hW : AEStronglyMeasurable W μ)
    (hI : Integrable (fun x=>‖V x‖^p) μ) (hJ : Integrable (fun x=>‖W x‖^p) μ) :
    Integrable (fun x=>inner ℝ (dualField p V x) (W x)) μ := by
  have hD : Continuous (dualField p V) :=
    (hV.norm.rpow_const (fun _=>.inr (by linarith))).smul hV
  refine (hI.add hJ).mono' ?_ ?_
  · exact (ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂ hW
      (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp hD).aestronglyMeasurable)
  filter_upwards [] with x
  change ‖inner ℝ (dualField p V x) (W x)‖ ≤ ‖V x‖^p+‖W x‖^p
  simp only [dualField,real_inner_smul_left,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have h0 := mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜:=ℝ) (V x) (W x))
    (Real.rpow_nonneg (norm_nonneg (V x)) (p-2))
  apply h0.trans
  have hPow (r : ℝ) (hr : 0≤r) : r^(p-2)*(r*r)=r^p := by
    by_cases hz : r=0
    · subst r
      simp only [mul_zero,Real.zero_rpow (show p≠0 by linarith)]
    · rw [←pow_two,←Real.rpow_two,←Real.rpow_add (lt_of_le_of_ne hr (Ne.symm hz))]
      congr 1
      ring
  rcases le_total ‖W x‖ ‖V x‖ with h|h
  · calc
      _ ≤ ‖V x‖^(p-2)*(‖V x‖*‖V x‖) := by gcongr
      _ ≤ _ := by rw [hPow _ (norm_nonneg _)]; exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  · calc
      _ ≤ ‖W x‖^(p-2)*(‖W x‖*‖W x‖) := mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) h (by linarith))
        (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ _ := by rw [hPow _ (norm_nonneg _)]; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)

def IsGaussianOpt (c : ℝ≥0) (p : ℝ) (V : E → E) : Prop :=
  ∀ W : E → E, AEStronglyMeasurable W (gaussianMeasure E c) →
    Integrable (fun x=>‖W x‖^p) (gaussianMeasure E c) →
    ZeroWeightedDivergence (gaussianMeasure E c) W →
    momentAction p (gaussianMeasure E c) V ≤ momentAction p (gaussianMeasure E c) (V+W)

theorem CubicTensor.quadratic_optimal (c : ℝ≥0) (K : CubicTensor E) (tr : E) :
    IsGaussianOpt c 2 (K.hermiteField tr) := by
  intro W hW hI hdiv
  let μ := gaussianMeasure E c
  let V := K.hermiteField tr
  have hV := (K.hermiteField_smooth tr (m:=1)).continuous
  have hIn := K.hermite_integrable c 2 (by norm_num) tr
  have hG := (K.potential_diff tr (m:=↑(⊤:ℕ∞))).continuous_fderiv (by simp)
  let A := ‖K.leftMap‖+‖tr‖+1
  have hB (a : ℝ) (ha : 0≤a) := gaussian_moment_mul_of_norm_rpow c 2 a le_rfl ha W hW hI
  have hGrad : Integrable (fun x=>‖fderiv ℝ (K.potential tr) x‖*‖W x‖) μ := by
    refine integrable_weighted_of_power_bound μ hW hG (A:=A) (a:=2) (by dsimp [A]; positivity) ?_ (hB 2 (by norm_num))
    intro x
    rw [K.potential_deriv,innerSL_apply_norm,Real.rpow_two]
    exact K.hermite_norm_le tr x
  have hPot : Integrable (fun x=>‖K.potential tr x‖*‖W x‖) μ := by
    refine integrable_weighted_of_power_bound μ hW (K.potential_diff tr (m:=1)).continuous
      (A:=A) (a:=3) (by dsimp [A]; positivity) ?_ (hB 3 (by norm_num))
    intro x
    rw [show (1+‖x‖)^(3:ℝ)=(1+‖x‖)^(3:ℕ) from Real.rpow_natCast _ _]
    exact K.potential_norm_le tr x
  have hz := divergence_annihilates_smooth_potential μ W hW hdiv _
    (K.potential_diff tr) hGrad hPot
  apply action_minimal_of_dual_annihilation 2 le_rfl μ V W hIn
    (norm_power_add_integrable 2 (by norm_num) μ V W hV.aestronglyMeasurable hW hIn hI)
    (dual_pair_integrable 2 le_rfl μ V W hV hW hIn hI)
  simp only [K.potential_deriv,innerSL_apply] at hz
  simpa [dualField,V] using hz

set_option maxHeartbeats 1800000 in
theorem CubicTensor.gaussian_optimizer_classification [Nontrivial E] {ι : Type*} [Fintype ι]
    (c : ℝ≥0) (hc : 0<c) (p : ℝ) (hp : 2≤p) (K : CubicTensor E) (b : OrthonormalBasis ι ℝ E) :
    IsGaussianOpt c p (K.hermiteField (K.traceIn b)) ↔ p=2 ∨ K.UnitCube := by
  let V := K.hermiteField (K.traceIn b)
  let μ := gaussianMeasure E c
  have hI := K.hermite_integrable c p (by linarith) (K.traceIn b)
  have hV := (K.hermiteField_smooth (K.traceIn b) (m:=1)).continuous
  constructor
  · intro h
    rcases eq_or_lt_of_le hp with hp'|hp'
    · exact Or.inl hp'.symm
    · right
      letI : IsLocallyFiniteMeasure μ := gaussianMeasure_locallyFinite c
      obtain ⟨a,l,hl⟩ := K.rank_one_necessary volume p hp' (gaussianShape c)
        (gaussianShape_continuous c) (gaussianShape_pos c hc) (K.traceIn b)
        (gaussianMeasure_locallyFinite c) hI (fun W hW hK hdiv => by
          apply h W hW.aestronglyMeasurable _ hdiv
          have hs : HasCompactSupport (fun x=>‖W x‖^p) := by
            apply HasCompactSupport.intro (K:=tsupport W) hK
            intro x hx
            simp [image_eq_zero_of_notMem_tsupport hx,Real.zero_rpow (by linarith : p≠0)]
          exact (hW.norm.rpow_const (fun _=>.inr (by linarith))).integrable_of_hasCompactSupport hs)
      exact K.unit_cube_of_linear_cube a l hl
  · rintro (rfl|⟨a,e,he,ha⟩)
    · exact K.quadratic_optimal c (K.traceIn b)
    · intro W hW hWint hdiv
      apply action_minimal_of_dual_annihilation p hp μ V W hI
        (norm_power_add_integrable p (by linarith) μ V W hV.aestronglyMeasurable hW hI hWint)
        (dual_pair_integrable p hp μ V W hV hW hI hWint)
      unfold V
      rw [K.hermite_of_unit_cube b a e he ha]
      exact divergence_annihilates_rank_dual c p (a/6) (-a/6) hp e he W hW hWint hdiv

#print axioms CubicTensor.gaussian_optimizer_classification
end WassersteinHermite
