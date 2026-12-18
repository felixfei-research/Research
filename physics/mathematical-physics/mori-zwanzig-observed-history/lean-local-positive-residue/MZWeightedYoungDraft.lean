import MZCutoffGramOpDraft
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open Set Filter MeasureTheory
open scoped Topology BigOperators Interval
namespace MZResidue.Weighted
set_option maxHeartbeats 1200000

section Young
variable {B : Type*} [NormedRing B] [NormedSpace ℝ B] [CompleteSpace B]

noncomputable def ordered (A G : ℝ → B) (t : ℝ) : B :=
  ∫ s : ℝ in 0..t,A s*G (t-s)

noncomputable def causalL1 (A : ℝ → B) : ℝ := ∫ t : ℝ in Ioi 0, ‖A t‖

noncomputable def realConvolution (C E : ℝ → B) (t : ℝ) : ℝ :=
  ∫ u : ℝ in 0..t,‖C u‖*‖E (t-u)‖

private noncomputable def realMul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  (LinearMap.mul ℝ ℝ).mkContinuous₂ 1 (fun a b => by simp [abs_mul])

@[simp] private lemma realMul_apply (a b : ℝ) : realMul a b=a*b := rfl

theorem exact_scalar_majorant_mass (C E : ℝ → B)
    (hC : IntegrableOn (fun s => ‖C s‖) (Ioi 0))
    (hE : IntegrableOn (fun s => ‖E s‖) (Ioi 0)) :
    IntegrableOn (realConvolution C E) (Ioi 0) ∧
      (∫ s in Ioi 0,realConvolution C E s)=causalL1 C*causalL1 E := by
  have hi := integrable_posConvolution hC hE realMul (μ := volume) (ν := volume)
  have hs := integral_posConvolution hC hE realMul
  refine ⟨?_,?_⟩
  · apply hi.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro s ht
    rw [posConvolution,indicator_of_mem ht]
    simp only [realMul_apply,realConvolution]
  · simpa only [realMul_apply,realConvolution,causalL1] using hs

theorem realConvolution_nonneg (C E : ℝ → B) (s : ℝ) (hs : 0≤s) :
    0≤realConvolution C E s :=
  intervalIntegral.integral_nonneg hs (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem ordered_norm_majorant (C E : ℝ → B) (s : ℝ) (hs : 0≤s)
    (hCE : IntervalIntegrable (fun u => C u*E (s-u)) volume 0 s)
    (hCEn : IntervalIntegrable (fun u => ‖C u‖*‖E (s-u)‖) volume 0 s) :
    ‖ordered C E s‖≤realConvolution C E s :=
  (intervalIntegral.norm_integral_le_integral_norm hs).trans
    (intervalIntegral.integral_mono_on hs hCE.norm hCEn (fun u _ => norm_mul_le _ _))

/-- Exact half-line Young bound for the two ordered convolutions, with no dimension factor. -/
theorem ordered_double_bound (C E X : ℝ → B) (t L : ℝ) (ht : 0≤t) (hL : 0≤L)
    (hCi : IntegrableOn (fun s => ‖C s‖) (Ioi 0))
    (hEi : IntegrableOn (fun s => ‖E s‖) (Ioi 0))
    (hCE : ∀ s≥0, IntervalIntegrable (fun u => C u*E (s-u)) volume 0 s)
    (hCEn : ∀ s≥0, IntervalIntegrable (fun u => ‖C u‖*‖E (s-u)‖) volume 0 s)
    (hAX : IntervalIntegrable (fun s => ordered C E s*X (t-s)) volume 0 t)
    (hX : ∀ s∈Icc (0:ℝ) t, ‖X s‖≤L) :
    ‖ordered (ordered C E) X t‖≤(causalL1 C*causalL1 E)*L := by
  obtain ⟨hi, hMass⟩ := exact_scalar_majorant_mass C E hCi hEi
  have hi' : IntervalIntegrable (realConvolution C E) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 (hi.mono_set Ioc_subset_Ioi_self)
  calc
    _ ≤ ∫ s in (0:ℝ)..t,‖ordered C E s*X (t-s)‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s in (0:ℝ)..t,L*realConvolution C E s := by
      apply intervalIntegral.integral_mono_on ht hAX.norm (hi'.const_mul L)
      intro s hs
      have hu : t-s∈Icc (0:ℝ) t := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
      exact (norm_mul_le _ _).trans ((mul_le_mul
        (ordered_norm_majorant C E s hs.1 (hCE s hs.1) (hCEn s hs.1))
        (hX _ hu) (norm_nonneg _) (realConvolution_nonneg C E s hs.1)).trans_eq (mul_comm _ _))
    _ = L*(∫ s in Ioc (0:ℝ) t,realConvolution C E s) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le ht]
    _ ≤ L*(∫ s in Ioi (0:ℝ),realConvolution C E s) :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
        (ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => realConvolution_nonneg C E s hs.le))
        (Eventually.of_forall (fun _ hs => hs.1))) hL
    _ = _ := by rw [hMass,mul_comm]

/-- Both M.9 inequalities at every nonnegative time with the exact product q. -/
theorem pointwise_exact_contraction (C E X : ℝ → B) (M : ℝ) (hM : 0≤M)
    (hX : ContinuousOn X (Ici 0)) (hCmax : ∀ t≥0,‖C t‖≤M)
    (hCi : IntegrableOn (fun t => ‖C t‖) (Ioi 0))
    (hEi : IntegrableOn (fun t => ‖E t‖) (Ioi 0))
    (hCE : ∀ s≥0,IntervalIntegrable (fun u => C u*E (s-u)) volume 0 s)
    (hCEn : ∀ s≥0,IntervalIntegrable (fun u => ‖C u‖*‖E (s-u)‖) volume 0 s)
    (hAX : ∀ t≥0,IntervalIntegrable (fun s => ordered C E s*X (t-s)) volume 0 t)
    (hvar : ∀ t≥0,X t=C t+ordered (ordered C E) X t)
    (hq : causalL1 C*causalL1 E<1) :
    ∀ t≥0,‖X t‖≤M/(1-causalL1 C*causalL1 E) ∧
      ‖X t-C t‖≤(causalL1 C*causalL1 E)*M/(1-causalL1 C*causalL1 E) := by
  intro t ht
  let q := causalL1 C*causalL1 E
  have hq0 : 0≤q := mul_nonneg (integral_nonneg (fun _ => norm_nonneg _))
    (integral_nonneg (fun _ => norm_nonneg _))
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) t).Nonempty from ⟨0,le_rfl,ht⟩) ((hX.mono fun x hx => hx.1).norm)
  let L := ‖X u‖
  have hL : 0≤L := norm_nonneg _
  have hm (s : ℝ) (hs : s∈Icc (0:ℝ) t) : ‖X s‖≤L := hmax hs
  have hdiff (s : ℝ) (hs : s∈Icc (0:ℝ) t) : ‖X s-C s‖≤q*L := by
    rw [hvar s hs.1,add_sub_cancel_left]
    exact ordered_double_bound C E X s L hs.1 hL hCi hEi hCE hCEn (hAX s hs.1)
      (fun v hv => hm v ⟨hv.1,hv.2.trans hs.2⟩)
  have hU : L≤M+q*L := by
    calc
      _ = ‖(X u-C u)+C u‖ := by dsimp [L]; rw [sub_add_cancel]
      _ ≤ ‖X u-C u‖+‖C u‖ := norm_add_le _ _
      _ ≤ q*L+M := add_le_add (hdiff u hu) (hCmax u hu.1)
      _ = _ := add_comm _ _
  have hL' : L≤M/(1-q) := (le_div_iff₀ (sub_pos.mpr hq)).mpr (by nlinarith)
  exact ⟨(hm t ⟨ht,le_rfl⟩).trans hL', (hdiff t ⟨ht,le_rfl⟩).trans
    ((mul_le_mul_of_nonneg_left hL' hq0).trans_eq (mul_div_assoc _ _ _).symm)⟩

end Young
end MZResidue.Weighted
