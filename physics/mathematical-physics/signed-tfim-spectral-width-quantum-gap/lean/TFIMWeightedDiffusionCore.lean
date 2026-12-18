import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace SignedTFIM
open MeasureTheory
open scoped Topology BigOperators

noncomputable def dirD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (f : E → ℝ) (x : E) := fderiv ℝ f x v

noncomputable def gibbsWeight {E : Type*} (V : E → ℝ) (x : E) := Real.exp (-V x)

theorem gibbsWeight_dirD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → ℝ) (hV : Differentiable ℝ V) (v x : E) :
    dirD v (gibbsWeight V) x = -dirD v V x*gibbsWeight V x := by
  have hd := (Real.hasDerivAt_exp (-V x)).comp_hasFDerivAt x (hV x).hasFDerivAt.neg
  change (fderiv ℝ (Real.exp ∘ (-V)) x) v = _
  rw [hd.fderiv]
  simp [dirD,gibbsWeight,mul_comm]

theorem gibbsWeighted_IBP_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (V f g : E → ℝ) (hV : ContDiff ℝ 1 V) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfc : HasCompactSupport f) (v : E) :
    (∫ x, f x*dirD v g x*gibbsWeight V x ∂μ) =
      ∫ x, (f x*dirD v V x-dirD v f x)*g x*gibbsWeight V x ∂μ := by
  let w := gibbsWeight V
  let u := fun x => f x*w x
  have hw : ContDiff ℝ 1 w := by unfold w gibbsWeight; fun_prop
  have hu : ContDiff ℝ 1 u := hf.mul hw
  have huc : HasCompactSupport u := hfc.mul_right
  have hI₁ : Integrable (fun x => fderiv ℝ u x v*g x) μ :=
    ((hu.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const) |>.mul hg.continuous).integrable_of_hasCompactSupport
      ((huc.fderiv_apply ℝ v).mul_right)
  have hI₂ : Integrable (fun x => u x*fderiv ℝ g x v) μ :=
    (hu.continuous.mul ((hg.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
      huc.mul_right
  have hI₃ : Integrable (fun x => u x*g x) μ :=
    (hu.continuous.mul hg.continuous).integrable_of_hasCompactSupport huc.mul_right
  have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hI₁ hI₂ hI₃
    (hu.differentiable le_rfl) (hg.differentiable le_rfl)
  have hu' (x : E) : fderiv ℝ u x v =
      dirD v f x*w x-f x*dirD v V x*w x := by
    have hF := ((hf.differentiable le_rfl x).hasFDerivAt.mul (hw.differentiable le_rfl x).hasFDerivAt).fderiv
    change fderiv ℝ (f*w) x v = _
    rw [hF]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have hd := gibbsWeight_dirD V (hV.differentiable le_rfl) v x
    change fderiv ℝ w x v = _ at hd
    rw [hd]
    change _ = fderiv ℝ f x v*w x-f x*dirD v V x*w x
    ring
  simp_rw [hu'] at H
  rw [← integral_neg] at H
  convert H using 1 <;> apply integral_congr_ae <;> filter_upwards [] with x <;>
    simp only [u,w,dirD] <;> ring


theorem dirD_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : WithTop ℕ∞} (v : E) (f : E → ℝ) (hf : ContDiff ℝ n f) (hmn : m+1 ≤ n) :
    ContDiff ℝ m (dirD v f) :=
  hf.contDiff_fderiv_apply hmn |>.comp (contDiff_id.prodMk contDiff_const)

theorem dirD_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (f : E → ℝ) (hf : ContDiff ℝ 2 f) :
    dirD u (dirD v f) = dirD v (dirD u f) := by
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  funext x
  unfold dirD
  rw [fderiv_clm_apply (hdf x) (differentiableAt_const _),
      fderiv_clm_apply (hdf x) (differentiableAt_const _)]
  have hz (a : E) : fderiv ℝ (fun _ : E => a) x=0 := congrFun (fderiv_const (𝕜 := ℝ) (E := E) a) x
  rw [hz,hz]
  simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)).eq u v

noncomputable def gibbsGenerator {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (basis : I → E) (V f : E → ℝ) (x : E) :=
  ∑ i, (dirD (basis i) V x*dirD (basis i) f x-dirD (basis i) (dirD (basis i) f) x)

theorem dirD_finset_sum {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : I → E → ℝ) (u x : E) (hF : ∀ i, DifferentiableAt ℝ (F i) x) :
    dirD u (fun y => ∑ i, F i y) x=∑ i, dirD u (F i) x := by
  unfold dirD
  rw [fderiv_fun_sum (fun i _ => hF i), ContinuousLinearMap.sum_apply]

/-- The smooth-core Witten commutator: differentiating the scalar generator gives
    the vector generator plus the actual Hessian contraction. -/
theorem gibbsGenerator_gradient_commutator {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (basis : I → E) (V f : E → ℝ)
    (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 3 f) (u x : E) :
    dirD u (gibbsGenerator basis V f) x =
      gibbsGenerator basis V (dirD u f) x+
      ∑ i, dirD u (dirD (basis i) V) x*dirD (basis i) f x := by
  have hdV (v : E) : ContDiff ℝ 1 (dirD v V) := dirD_contDiff v V hV (by norm_num)
  have hdf (v : E) : ContDiff ℝ 2 (dirD v f) := dirD_contDiff v f hf (by norm_num)
  have hddf (v : E) : ContDiff ℝ 1 (dirD v (dirD v f)) := dirD_contDiff v _ (hdf v) (by norm_num)
  unfold gibbsGenerator
  let F : I → E → ℝ := fun i y => dirD (basis i) V y*dirD (basis i) f y - dirD (basis i) (dirD (basis i) f) y
  have hF (i : I) : DifferentiableAt ℝ (F i) x :=
    (((hdV (basis i)).differentiable le_rfl x).mul ((hdf (basis i)).differentiable (by norm_num) x)
    |>.sub ((hddf (basis i)).differentiable le_rfl x))
  have H := dirD_finset_sum F u x hF
  dsimp only [F] at H
  rw [H,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let v := basis i
  have hA := (hdV v).differentiable le_rfl x
  have hB := (hdf v).differentiable (by norm_num) x
  have hC := (hddf v).differentiable le_rfl x
  have hcomm := dirD_commute u v f (hf.of_le (by norm_num))
  have hthird : dirD u (dirD v (dirD v f)) = dirD v (dirD v (dirD u f)) := by
    rw [dirD_commute u v (dirD v f) (hdf v),hcomm]
  change dirD u (fun x => dirD v V x*dirD v f x-dirD v (dirD v f) x) x =
    dirD v V x*dirD v (dirD u f) x-dirD v (dirD v (dirD u f)) x +
      dirD u (dirD v V) x*dirD v f x
  have hD := ((hA.hasFDerivAt.mul hB.hasFDerivAt).sub hC.hasFDerivAt).fderiv
  change (fderiv ℝ (dirD v V*dirD v f-dirD v (dirD v f)) x) u = _
  rw [hD]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change dirD v V x*dirD u (dirD v f) x + dirD v f x*dirD u (dirD v V) x -
      dirD u (dirD v (dirD v f)) x = _
  rw [hcomm,hthird]
  ring


theorem gibbsWeighted_energy_oneDirection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (V f g : E → ℝ)
    (hV : ContDiff ℝ 1 V) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (v : E) :
    (∫ x, f x*(dirD v V x*dirD v g x-dirD v (dirD v g) x)*gibbsWeight V x ∂μ) =
      ∫ x, dirD v f x*dirD v g x*gibbsWeight V x ∂μ := by
  have hdg : ContDiff ℝ 1 (dirD v g) := dirD_contDiff v g hg (by norm_num)
  have h := gibbsWeighted_IBP_compact μ V f (dirD v g) hV hf hdg hfc v
  have cw : Continuous (gibbsWeight V) := Real.continuous_exp.comp hV.continuous.neg
  have cV : Continuous (dirD v V) := by
    exact (hV.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)
  have cf : Continuous (dirD v f) :=
    (hf.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)
  have cgg : Continuous (dirD v (dirD v g)) :=
    (hdg.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)
  have h1 : Integrable (fun x => f x*dirD v V x*dirD v g x*gibbsWeight V x) μ :=
    (((hf.continuous.mul cV).mul hdg.continuous).mul cw).integrable_of_hasCompactSupport
      hfc.mul_right.mul_right.mul_right
  have h2 : Integrable (fun x => dirD v f x*dirD v g x*gibbsWeight V x) μ :=
    ((cf.mul hdg.continuous).mul cw).integrable_of_hasCompactSupport
      (hfc.fderiv_apply ℝ v).mul_right.mul_right
  have h3 : Integrable (fun x => f x*dirD v (dirD v g) x*gibbsWeight V x) μ :=
    ((hf.continuous.mul cgg).mul cw).integrable_of_hasCompactSupport hfc.mul_right.mul_right
  simp only [sub_mul] at h
  rw [integral_sub h1 h2] at h
  have H : (fun x => f x*(dirD v V x*dirD v g x-dirD v (dirD v g) x)*gibbsWeight V x) =
      (fun x => f x*dirD v V x*dirD v g x*gibbsWeight V x-
        f x*dirD v (dirD v g) x*gibbsWeight V x) := by funext x; ring
  rw [H,integral_sub h1 h3,h]
  ring

theorem gibbsGenerator_energy_compact {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (basis : I → E) (V f g : E → ℝ)
    (hV : ContDiff ℝ 1 V) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) :
    (∫ x, f x*gibbsGenerator basis V g x*gibbsWeight V x ∂μ) =
      ∑ i, ∫ x, dirD (basis i) f x*dirD (basis i) g x*gibbsWeight V x ∂μ := by
  unfold gibbsGenerator
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [integral_finset_sum]
  · exact Finset.sum_congr rfl (fun i _ => gibbsWeighted_energy_oneDirection μ V f g hV hf hg hfc _)
  · intro i _
    let v := basis i
    have cw : Continuous (gibbsWeight V) := Real.continuous_exp.comp hV.continuous.neg
    have cV : Continuous (dirD v V) :=
      (hV.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)
    have cg := dirD_contDiff v g hg (m := 1) (by norm_num)
    have cgg : Continuous (dirD v (dirD v g)) :=
      (cg.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)
    exact ((hf.continuous.mul ((cV.mul cg.continuous).sub cgg)).mul cw).integrable_of_hasCompactSupport
      hfc.mul_right.mul_right


noncomputable def wittenOnGradient {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (basis : I → E) (V u : E → ℝ) (i : I) (x : E) :=
  gibbsGenerator basis V (dirD (basis i) u) x+
    ∑ j, dirD (basis i) (dirD (basis j) V) x * dirD (basis j) u x

/-- Exact compact-test Helffer–Sjöstrand identity and differentiated equation for
    a smooth scalar Poisson solution. Existence/closure of such solutions is separate. -/
theorem helfferSjostrand_smooth_solution_core {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (basis : I → E) (V f g u : E → ℝ) (m : ℝ)
    (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hu : ContDiff ℝ 3 u)
    (hfc : HasCompactSupport f) (hP : gibbsGenerator basis V u = fun x => g x-m) :
    (∫ x, f x*(g x-m)*gibbsWeight V x ∂μ) =
        (∑ i, ∫ x, dirD (basis i) f x*dirD (basis i) u x*gibbsWeight V x ∂μ) ∧
      ∀ i x, wittenOnGradient basis V u i x=dirD (basis i) g x := by
  constructor
  · have H := gibbsGenerator_energy_compact μ basis V f u (hV.of_le (by norm_num)) hf (hu.of_le (by norm_num)) hfc
    rw [hP] at H
    exact H
  · intro i x
    have h := gibbsGenerator_gradient_commutator basis V u hV hu (basis i) x
    rw [hP] at h
    have hd : dirD (basis i) (fun x => g x-m) x=dirD (basis i) g x := by
      change fderiv ℝ (g-(fun _ : E => m)) x (basis i) = _
      have hz : fderiv ℝ (fun _ : E => m) x=0 := congrFun (fderiv_const (𝕜 := ℝ) (E := E) m) x
      rw [fderiv_sub (hg.differentiable le_rfl x) (differentiableAt_const _),hz,sub_zero]
      rfl
    rw [hd] at h
    exact h.symm

#print axioms helfferSjostrand_smooth_solution_core
#print axioms gibbsGenerator_energy_compact
#print axioms gibbsGenerator_gradient_commutator
#print axioms gibbsWeighted_IBP_compact
end SignedTFIM
