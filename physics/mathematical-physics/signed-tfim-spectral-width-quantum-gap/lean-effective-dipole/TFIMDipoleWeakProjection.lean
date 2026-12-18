import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Mul
namespace SignedTFIM
open MeasureTheory Filter Set Metric
open scoped Topology
abbrev DipoleE := EuclideanSpace ℝ (Fin 3)
theorem integral_directional_eq_zero_of_compact (f : DipoleE → ℝ)
    (hC : ContDiff ℝ 1 f) (hK : HasCompactSupport f) (v : DipoleE) :
    (∫ x, fderiv ℝ f x v) = 0 := by
  let F := fun (t : ℝ) (x : DipoleE) => f (x + t • v)
  let F' := fun (t : ℝ) (x : DipoleE) => fderiv ℝ f (x + t • v) v
  have hcD : Continuous (fderiv ℝ f) := hC.continuous_fderiv le_rfl
  have hKD : HasCompactSupport (fderiv ℝ f) := hK.fderiv ℝ
  obtain ⟨b,hb⟩ := hcD.norm.bddAbove_range_of_hasCompactSupport (hKD.mono (by simp [Function.support]))
  obtain ⟨R,hR⟩ := hKD.isBounded.subset_closedBall (0:DipoleE)
  let S := closedBall (0:DipoleE) (R+‖v‖)
  let bound := S.indicator (fun _ => max b 0 * ‖v‖)
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet
  have hBI : Integrable bound := by
    rw [integrable_indicator_iff hS]
    exact integrableOn_const (measure_closedBall_lt_top).ne
  have hdiff (t : ℝ) (x : DipoleE) : HasDerivAt (F · x) (F' t x) t := by
    have hg := ((hasDerivAt_id t).smul_const v).const_add x
    simpa [F,F',Function.comp_def] using
      ((hC.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t hg)
  have hbound : ∀ᵐ x ∂(volume : Measure DipoleE), ∀ t ∈ ball (0:ℝ) 1, ‖F' t x‖ ≤ bound x := by
    apply ae_of_all
    intro x t ht
    by_cases hx : x∈S
    · rw [show bound x = max b 0 * ‖v‖ from indicator_of_mem hx _]
      exact ((fderiv ℝ f (x+t•v)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((hb (mem_range_self _)).trans (le_max_left _ _)) (norm_nonneg _))
    · rw [show bound x = 0 from indicator_of_notMem hx _]
      have hz : fderiv ℝ f (x+t•v)=0 := by
        by_contra hne
        have hx' := hR ((subset_tsupport (f := fderiv ℝ f)) (show (x+t•v)∈Function.support (fderiv ℝ f) from hne))
        have hnorm : ‖x+t•v‖ ≤ R := by simpa using hx'
        have ht' : ‖t‖ < 1 := by simpa [mem_ball,dist_zero_right] using ht
        apply hx
        simp only [S,mem_closedBall,dist_zero_right]
        calc
          ‖x‖ = ‖(x+t•v)-t•v‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖x+t•v‖ + ‖t•v‖ := norm_sub_le _ _
          _ ≤ _ := by rw [norm_smul]; exact add_le_add hnorm (mul_le_of_le_one_left (norm_nonneg _) ht'.le)
      simp [F',hz]
  have h0 : Integrable (F 0) := by simpa [F] using hC.continuous.integrable_of_hasCompactSupport hK
  have hM : ∀ᶠ t in 𝓝 (0:ℝ), AEStronglyMeasurable (F t) volume :=
    .of_forall (fun t => (hC.continuous.comp (by fun_prop : Continuous (fun x : DipoleE => x+t•v))).aestronglyMeasurable)
  have hMD : AEStronglyMeasurable (F' 0) volume :=
    ((hcD.comp (by fun_prop : Continuous (fun x : DipoleE => x+(0:ℝ)•v))).clm_apply continuous_const).aestronglyMeasurable
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (by norm_num : (0:ℝ)<1) hM h0 hMD hbound hBI
      (ae_of_all _ (fun x t _ => hdiff t x))).2
  have hconst : (fun t : ℝ => ∫ x, F t x) = (fun _ => ∫ x, f x) := by
    funext t
    unfold F
    have he := integral_map (μ := (volume : Measure DipoleE))
      (by fun_prop : Measurable (fun x : DipoleE => x+t•v)).aemeasurable
      (f := f) hC.continuous.aestronglyMeasurable
    rw [map_add_right_eq_self] at he
    exact he.symm
  rw [hconst] at h
  have hz := h.unique (hasDerivAt_const (0:ℝ) (∫ x, f x))
  simpa [F'] using hz
#print axioms integral_directional_eq_zero_of_compact
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Filter Set Metric
theorem dipole_directional_integration_by_parts (f g : DipoleE → ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hK : HasCompactSupport g) (v : DipoleE) :
    (∫ x, f x * fderiv ℝ g x v) = -∫ x, fderiv ℝ f x v * g x := by
  have h1 : Integrable (fun x => f x * fderiv ℝ g x v) := by
    apply (hf.continuous.mul ((hg.continuous_fderiv le_rfl).clm_apply continuous_const)).integrable_of_hasCompactSupport
    apply (hK.fderiv ℝ).mono
    intro x hx hn
    exact hx (by simp [hn])
  have h2 : Integrable (fun x => fderiv ℝ f x v * g x) := by
    apply (((hf.continuous_fderiv le_rfl).clm_apply continuous_const).mul hg.continuous).integrable_of_hasCompactSupport
    exact hK.mul_left
  have h := integral_directional_eq_zero_of_compact (f*g) (hf.mul hg) hK.mul_left v
  have hd (x : DipoleE) : fderiv ℝ (f*g) x v =
      f x * fderiv ℝ g x v + fderiv ℝ f x v * g x := by
    rw [fderiv_mul (hf.differentiable le_rfl x) (hg.differentiable le_rfl x)]
    simp [mul_comm]
  simp_rw [hd] at h
  rw [integral_add h1 h2] at h
  linarith
#print axioms dipole_directional_integration_by_parts
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
noncomputable def dipoleWeakGradient (u : DipoleE → ℝ) (x : DipoleE) : DipoleE :=
  (InnerProductSpace.toDual ℝ DipoleE).symm (fderiv ℝ u x)
noncomputable def dipoleWeakLaplacian (u : DipoleE → ℝ) (x : DipoleE) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 3) ℝ i)) x
    (EuclideanSpace.basisFun (Fin 3) ℝ i)
theorem dipole_weak_laplacian_ip (u g : DipoleE → ℝ)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) (hK : HasCompactSupport g) :
    (∫ x, ⟪dipoleWeakGradient u x,dipoleWeakGradient g x⟫) =
      -∫ x, dipoleWeakLaplacian u x * g x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let U (i : Fin 3) := fun x : DipoleE => fderiv ℝ u x (e i)
  have hU (i : Fin 3) : ContDiff ℝ 1 (U i) :=
    (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiff_const
  have h1 (i : Fin 3) : Integrable (fun x => U i x * fderiv ℝ g x (e i)) := by
    apply ((hU i).continuous.mul ((hg.continuous_fderiv le_rfl).clm_apply continuous_const)).integrable_of_hasCompactSupport
    apply (hK.fderiv ℝ).mono
    intro x hx hn
    exact hx (by simp [hn])
  have h2 (i : Fin 3) : Integrable (fun x => fderiv ℝ (U i) x (e i) * g x) := by
    apply ((((hU i).continuous_fderiv le_rfl).clm_apply continuous_const).mul hg.continuous).integrable_of_hasCompactSupport
    exact hK.mul_left
  have hcoord (w : DipoleE → ℝ) (x : DipoleE) (i : Fin 3) :
      dipoleWeakGradient w x i = fderiv ℝ w x (e i) := by
    rw [← EuclideanSpace.inner_basisFun_real (Fin 3) (dipoleWeakGradient w x) i]
    exact InnerProductSpace.toDual_symm_apply
  have hreal (a b : ℝ) : inner ℝ a b = a*b := by change b*a=a*b; exact mul_comm _ _
  simp only [PiLp.inner_apply,hreal,hcoord,dipoleWeakLaplacian]
  change (∫ x, ∑ i : Fin 3, U i x * fderiv ℝ g x (e i)) =
    -∫ x, (∑ i : Fin 3, fderiv ℝ (U i) x (e i))*g x
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ => h1 i),integral_finset_sum _ (fun i _ => h2 i),←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => dipole_directional_integration_by_parts _ _ (hU i) hg hK (e i))
#print axioms dipole_weak_laplacian_ip
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
noncomputable abbrev DipoleL2 := MeasureTheory.Lp DipoleE 2 (volume : Measure DipoleE)
noncomputable def dipoleWeakTestGradients : Set DipoleL2 :=
  {v | ∃ g : DipoleE → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g ∧ HasCompactSupport g ∧
    ∃ h : MemLp (dipoleWeakGradient g) 2 volume, h.toLp _ = v}
noncomputable def dipoleWeakEnergySpace : Submodule ℝ DipoleL2 :=
  (Submodule.span ℝ dipoleWeakTestGradients).topologicalClosure
theorem dipole_weak_projection_norm (G H : DipoleL2) (hG : G ∈ dipoleWeakEnergySpace)
    (hweak : ∀ v ∈ dipoleWeakTestGradients, ⟪G,v⟫ = ⟪H,v⟫) : ‖G‖ ≤ ‖H‖ := by
  let L : DipoleL2 →L[ℝ] ℝ := (innerSL ℝ) (G-H)
  have hk : dipoleWeakEnergySpace ≤ LinearMap.ker L := by
    apply Submodule.topologicalClosure_minimal
    · refine Submodule.span_le.mpr (fun v hv => ?_)
      change ⟪G-H,v⟫=0
      rw [inner_sub_left,hweak v hv,sub_self]
    · exact ContinuousLinearMap.isClosed_ker L
  have hh : ⟪G-H,G⟫=0 := hk hG
  rw [inner_sub_left,sub_eq_zero,real_inner_self_eq_norm_sq] at hh
  have hb := real_inner_le_norm H G
  rw [←hh] at hb
  by_cases hz : ‖G‖=0
  · rw [hz]; exact norm_nonneg _
  · have hpos : 0 < ‖G‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    by_contra! hcontra
    nlinarith [mul_pos (sub_pos.mpr hcontra) hpos]
#print axioms dipole_weak_projection_norm
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
noncomputable def dipoleWeakDiv (H : DipoleE → DipoleE) (x : DipoleE) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => H y i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)
theorem dipole_weak_divergence_ip (H : DipoleE → DipoleE) (g : DipoleE → ℝ)
    (hH : ContDiff ℝ 1 H) (hg : ContDiff ℝ 1 g) (hK : HasCompactSupport g) :
    (∫ x, ⟪H x,dipoleWeakGradient g x⟫) = -∫ x, dipoleWeakDiv H x * g x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let U (i : Fin 3) := fun x : DipoleE => H x i
  have hU (i : Fin 3) : ContDiff ℝ 1 (U i) := by
    have hEq : (⇑((innerSL ℝ) (e i)) ∘ H) = U i := by
      funext x
      exact EuclideanSpace.basisFun_inner (Fin 3) ℝ (H x) i
    rw [← hEq]
    exact ((innerSL ℝ) (e i)).contDiff.comp hH
  have h1 (i : Fin 3) : Integrable (fun x => U i x * fderiv ℝ g x (e i)) := by
    apply ((hU i).continuous.mul ((hg.continuous_fderiv le_rfl).clm_apply continuous_const)).integrable_of_hasCompactSupport
    apply (hK.fderiv ℝ).mono
    intro x hx hn
    exact hx (by simp [hn])
  have h2 (i : Fin 3) : Integrable (fun x => fderiv ℝ (U i) x (e i) * g x) := by
    apply ((((hU i).continuous_fderiv le_rfl).clm_apply continuous_const).mul hg.continuous).integrable_of_hasCompactSupport
    exact hK.mul_left
  have hcoord (x : DipoleE) (i : Fin 3) :
      dipoleWeakGradient g x i = fderiv ℝ g x (e i) := by
    rw [← EuclideanSpace.inner_basisFun_real (Fin 3) (dipoleWeakGradient g x) i]
    exact InnerProductSpace.toDual_symm_apply
  have hreal (a b : ℝ) : inner ℝ a b = a*b := by change b*a=a*b; exact mul_comm _ _
  simp only [PiLp.inner_apply,hreal,hcoord,dipoleWeakDiv]
  change (∫ x, ∑ i : Fin 3, U i x * fderiv ℝ g x (e i)) =
    -∫ x, (∑ i : Fin 3, fderiv ℝ (U i) x (e i))*g x
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ => h1 i),integral_finset_sum _ (fun i _ => h2 i),←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => dipole_directional_integration_by_parts _ _ (hU i) hg hK (e i))
theorem dipole_weak_norm_from_laplacian_eq_div (u : DipoleE → ℝ) (H : DipoleE → DipoleE)
    (hu : ContDiff ℝ 2 u) (hH : ContDiff ℝ 1 H)
    (hG2 : MemLp (dipoleWeakGradient u) 2 volume) (hH2 : MemLp H 2 volume)
    (hcl : hG2.toLp _ ∈ dipoleWeakEnergySpace)
    (hP : dipoleWeakLaplacian u = dipoleWeakDiv H) :
    ‖hG2.toLp _‖ ≤ ‖hH2.toLp _‖ := by
  apply dipole_weak_projection_norm _ _ hcl
  rintro v ⟨g,hg,hK,hg2,rfl⟩
  repeat rw [MeasureTheory.L2.inner_def]
  have h1 : (∫ x : DipoleE, ⟪(hG2.toLp _) x,(hg2.toLp _) x⟫)
      = ∫ x : DipoleE, ⟪dipoleWeakGradient u x,dipoleWeakGradient g x⟫ := by
    apply integral_congr_ae
    filter_upwards [hG2.coeFn_toLp,hg2.coeFn_toLp] with x hx hx'
    rw [hx,hx']
  have h2 : (∫ x : DipoleE, ⟪(hH2.toLp _) x,(hg2.toLp _) x⟫)
      = ∫ x : DipoleE, ⟪H x,dipoleWeakGradient g x⟫ := by
    apply integral_congr_ae
    filter_upwards [hH2.coeFn_toLp,hg2.coeFn_toLp] with x hx hx'
    rw [hx,hx']
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  rw [h1,h2,dipole_weak_laplacian_ip u g hu hg1 hK,dipole_weak_divergence_ip H g hH hg1 hK,hP]
#print axioms dipole_weak_norm_from_laplacian_eq_div
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Filter Set Metric
open scoped Topology RealInnerProductSpace
abbrev DipSmooth := (↑(⊤ : ℕ∞) : WithTop ℕ∞)
noncomputable def dipoleBump (x : DipoleE) : ℝ := Real.smoothTransition (2 - ‖x‖^2)
theorem dipoleBump_smooth : ContDiff ℝ DipSmooth dipoleBump :=
  Real.smoothTransition.contDiff.comp ((contDiff_const : ContDiff ℝ DipSmooth (fun _ : DipoleE => (2:ℝ))).sub (contDiff_norm_sq ℝ))
theorem dipoleBump_compact : HasCompactSupport dipoleBump := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:DipoleE) 2)
  intro x hx
  apply Real.smoothTransition.zero_of_nonpos
  have h : 2 < ‖x‖ := not_le.mp (by simpa using hx)
  nlinarith
noncomputable def dipoleCutoff (n : ℕ) (x : DipoleE) : ℝ := dipoleBump (((n:ℝ)+1)⁻¹ • x)
theorem dipoleCutoff_smooth (n : ℕ) : ContDiff ℝ DipSmooth (dipoleCutoff n) :=
  dipoleBump_smooth.comp (contDiff_const.smul contDiff_id)
theorem dipoleCutoff_compact (n : ℕ) : HasCompactSupport (dipoleCutoff n) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:DipoleE) (2*((n:ℝ)+1)))
  intro x hx
  apply Real.smoothTransition.zero_of_nonpos
  have ht : 0 < (n:ℝ)+1 := by positivity
  have hn : 2*((n:ℝ)+1) < ‖x‖ := not_le.mp (by simpa using hx)
  have hh : 2 ≤ ‖((n:ℝ)+1)⁻¹ • x‖ := by
    simpa [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_eq_div] using (le_div_iff₀ ht).2 hn.le
  nlinarith
theorem dipoleCutoff_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ‖fderiv ℝ (dipoleCutoff n) x‖ ≤ C := by
  have hfc : Continuous (fderiv ℝ dipoleBump) :=
    dipoleBump_smooth.continuous_fderiv (by norm_num [DipSmooth])
  have hcs : HasCompactSupport (fun x => ‖fderiv ℝ dipoleBump x‖) :=
    (dipoleBump_compact.fderiv ℝ).mono (by simp [Function.support])
  obtain ⟨b,hb⟩ := hfc.norm.bddAbove_range_of_hasCompactSupport hcs
  let C := max b 0
  refine ⟨C,le_max_right _ _,fun n x => ?_⟩
  let t : ℝ := ((n:ℝ)+1)⁻¹
  have ht : 0≤t := by dsimp [t]; positivity
  let T : DipoleE →L[ℝ] DipoleE := t • ContinuousLinearMap.id ℝ DipoleE
  have hT : (fun z : DipoleE => t • z) = T := rfl
  change ‖fderiv ℝ (dipoleBump ∘ fun z : DipoleE => t • z) x‖ ≤ C
  rw [hT,fderiv_comp x (dipoleBump_smooth.differentiable (by simp [DipSmooth]) _)
    T.differentiableAt,T.fderiv]
  calc
    _ ≤ ‖fderiv ℝ dipoleBump (T x)‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C := by
      apply (mul_le_of_le_one_right (norm_nonneg _) _).trans ((hb (Set.mem_range_self _)).trans (le_max_left _ _))
      unfold T
      rw [norm_smul,Real.norm_of_nonneg ht,ContinuousLinearMap.norm_id,mul_one]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
theorem dipoleCutoff_eventually_one (x : DipoleE) :
    ∀ᶠ n : ℕ in atTop, dipoleCutoff n x = 1 ∧ fderiv ℝ (dipoleCutoff n) x = 0 := by
  have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  filter_upwards [htop.eventually (eventually_gt_atTop ‖x‖)] with n hn
  have hnear : dipoleCutoff n =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
    filter_upwards [(continuous_norm.tendsto x).eventually_lt_const hn] with y hy
    have ht : 0 < (n:ℝ)+1 := by positivity
    have hh : ‖((n:ℝ)+1)⁻¹ • y‖ ≤ 1 := by
      simpa [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_eq_div] using (div_le_iff₀ ht).2 (by simpa using hy.le)
    apply Real.smoothTransition.one_of_one_le
    nlinarith [norm_nonneg (((n:ℝ)+1)⁻¹ • y : DipoleE)]
  exact ⟨hnear.eq_of_nhds, hnear.fderiv_eq.trans (fderiv_const_apply _)⟩
theorem dipoleGradient_continuous {u : DipoleE → ℝ} (hu : ContDiff ℝ DipSmooth u) :
    Continuous (dipoleWeakGradient u) :=
  (InnerProductSpace.toDual ℝ DipoleE).symm.continuous.comp
    (hu.continuous_fderiv (by norm_num [DipSmooth]))
theorem dipoleGradient_cutoff_mul {u : DipoleE → ℝ} (hu : ContDiff ℝ DipSmooth u) (n : ℕ) (x : DipoleE) :
    dipoleWeakGradient (dipoleCutoff n * u) x =
      dipoleCutoff n x • dipoleWeakGradient u x + u x • dipoleWeakGradient (dipoleCutoff n) x := by
  unfold dipoleWeakGradient
  rw [fderiv_mul ((dipoleCutoff_smooth n).differentiable (by simp [DipSmooth]) x)
    (hu.differentiable (by simp [DipSmooth]) x)]
  simp [add_comm]
theorem dipoleGradient_cutoff_error (u : DipoleE → ℝ) (hu : ContDiff ℝ DipSmooth u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x,
      ‖dipoleWeakGradient (dipoleCutoff n * u) x - dipoleWeakGradient u x‖ ≤
        ‖dipoleWeakGradient u x‖ + C*‖u x‖ := by
  obtain ⟨C,hC,hb⟩ := dipoleCutoff_fderiv_bound
  refine ⟨C,hC,fun n x => ?_⟩
  let c := dipoleCutoff n x
  rw [dipoleGradient_cutoff_mul hu]
  have he (v w : DipoleE) (b : ℝ) : c • v + b • w - v = (c-1) • v + b • w := by
    rw [sub_smul,one_smul]; abel
  rw [he]
  have hc0 : 0≤c := Real.smoothTransition.nonneg _
  have hc1 : c≤1 := Real.smoothTransition.le_one _
  have hd : ‖dipoleWeakGradient (dipoleCutoff n) x‖ ≤ C := by
    unfold dipoleWeakGradient
    rw [LinearIsometryEquiv.norm_map]
    exact hb n x
  calc
    _ ≤ ‖(c-1) • dipoleWeakGradient u x‖ + ‖u x • dipoleWeakGradient (dipoleCutoff n) x‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs (c-1),abs_of_nonpos (sub_nonpos.mpr hc1)]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
        (by simpa [mul_comm] using (mul_le_mul_of_nonneg_left hd (norm_nonneg (u x))))
theorem dipoleGradient_cutoff_eventually_eq (u : DipoleE → ℝ) (hu : ContDiff ℝ DipSmooth u) (x : DipoleE) :
    ∀ᶠ n : ℕ in atTop, dipoleWeakGradient (dipoleCutoff n*u) x = dipoleWeakGradient u x := by
  filter_upwards [dipoleCutoff_eventually_one x] with n hn
  rw [dipoleGradient_cutoff_mul hu,hn.1]
  have hz : dipoleWeakGradient (dipoleCutoff n) x = 0 := by
    unfold dipoleWeakGradient; rw [hn.2]; exact map_zero _
  rw [hz,smul_zero,add_zero,one_smul]
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Filter Set Metric
open scoped Topology RealInnerProductSpace
theorem dipoleGradient_cutoff_closure (u : DipoleE → ℝ) (hu : ContDiff ℝ DipSmooth u)
    (hu2 : MemLp u 2 volume) (hG : MemLp (dipoleWeakGradient u) 2 volume) :
    hG.toLp (dipoleWeakGradient u) ∈ dipoleWeakEnergySpace := by
  let U := fun n : ℕ => dipoleCutoff n * u
  have hU (n : ℕ) : ContDiff ℝ DipSmooth (U n) := (dipoleCutoff_smooth n).mul hu
  have hK (n : ℕ) : HasCompactSupport (U n) := (dipoleCutoff_compact n).mul_right
  have hUn (n : ℕ) : MemLp (dipoleWeakGradient (U n)) 2 volume := by
    apply (dipoleGradient_continuous (hU n)).memLp_of_hasCompactSupport
    apply ((hK n).fderiv ℝ).mono
    intro x hx hn
    exact hx (by unfold dipoleWeakGradient; rw [hn]; exact map_zero _)
  let w (n : ℕ) : DipoleL2 := (hUn n).toLp _
  let v : DipoleL2 := hG.toLp _
  have hwm (n : ℕ) : w n ∈ dipoleWeakEnergySpace := by
    apply Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
    exact ⟨U n,hU n,hK n,hUn n,rfl⟩
  suffices hh : Tendsto w atTop (𝓝 v) by
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hh (.of_forall hwm)
  have hnorm (n : ℕ) :
      ‖w n-v‖^2 = ∫ x : DipoleE, ‖dipoleWeakGradient (U n) x - dipoleWeakGradient u x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (w n) v,(hUn n).coeFn_toLp,hG.coeFn_toLp] with x h1 h2 h3
    rw [h1]
    change (‖w n x - v x‖ ^ 2 : ℝ) = _
    rw [show w n x = dipoleWeakGradient (U n) x from h2, show v x = dipoleWeakGradient u x from h3]
  obtain ⟨C,hC,hb⟩ := dipoleGradient_cutoff_error u hu
  let bound := fun x => 2*‖dipoleWeakGradient u x‖^2 + 2*C^2*‖u x‖^2
  have hInt : Integrable bound := ((hG.integrable_norm_pow (p := 2) (by decide)).const_mul 2).add
     ((hu2.integrable_norm_pow (p := 2) (by decide)).const_mul (2*C^2))
  have hd := tendsto_integral_filter_of_dominated_convergence
    (f := fun _ : DipoleE => (0:ℝ)) (F := fun n : ℕ => fun x => ‖dipoleWeakGradient (U n) x - dipoleWeakGradient u x‖^2)
    bound
    (.of_forall (fun n => (((dipoleGradient_continuous (hU n)).sub (dipoleGradient_continuous hu)).norm.pow 2).aestronglyMeasurable))
    (.of_forall (fun n => ae_of_all _ (fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      have hh := hb n x
      change ‖dipoleWeakGradient (U n) x - dipoleWeakGradient u x‖ ≤ _ at hh
      have hq := pow_le_pow_left₀ (norm_nonneg _) hh 2
      unfold bound
      nlinarith [sq_nonneg (‖dipoleWeakGradient u x‖ - C*‖u x‖)])))
    hInt (ae_of_all _ (fun x => by
      apply tendsto_const_nhds.congr'
      filter_upwards [dipoleGradient_cutoff_eventually_eq u hu x] with n hn
      change 0=‖dipoleWeakGradient (U n) x - dipoleWeakGradient u x‖^2
      change dipoleWeakGradient (U n) x = _ at hn
      simp [hn]))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp : Tendsto (fun n => ‖w n-v‖^2) atTop (𝓝 0) := by
    simpa only [hnorm,integral_zero] using hd
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hp
  change Tendsto (fun n => Real.sqrt (‖w n-v‖^2)) atTop (𝓝 (Real.sqrt 0)) at h
  simpa [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] using h
theorem dipole_weak_norm_from_smooth_laplacian_eq_div (u : DipoleE → ℝ) (H : DipoleE → DipoleE)
    (hu : ContDiff ℝ DipSmooth u) (hH : ContDiff ℝ 1 H)
    (hu2 : MemLp u 2 volume) (hG2 : MemLp (dipoleWeakGradient u) 2 volume) (hH2 : MemLp H 2 volume)
    (hP : dipoleWeakLaplacian u = dipoleWeakDiv H) :
    ‖hG2.toLp _‖ ≤ ‖hH2.toLp _‖ :=
  dipole_weak_norm_from_laplacian_eq_div u H (hu.of_le (show (2 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) from (WithTop.coe_le_coe (a := (2 : ℕ∞)) (b := ⊤)).mpr le_top)) hH hG2 hH2
    (dipoleGradient_cutoff_closure u hu hu2 hG2) hP
#print axioms dipoleGradient_cutoff_closure
#print axioms dipole_weak_norm_from_smooth_laplacian_eq_div
end SignedTFIM

