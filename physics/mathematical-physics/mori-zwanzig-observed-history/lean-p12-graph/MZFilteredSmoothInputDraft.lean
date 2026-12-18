import MZFilteredRapidGraphDraft
import MZStripAsymptoticDraft
import MZVolterraDraft
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I]
local notation "E" => EuclideanSpace ℂ I

theorem compact_iteratedDeriv_support (f : ℝ → E) (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem causal_smooth_zero_jet (f : ℝ → E) (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ t≤0,f t=0) (k : ℕ) (t : ℝ) (ht : t≤0) :
    iteratedDeriv k f t=0 := by
  have hc (k : ℕ) : Continuous (iteratedDeriv k f) :=
    hf.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)
  have hv (k : ℕ) : ∀ s<0,iteratedDeriv k f s=0 := by
    induction k with
    | zero =>
      intro s hs; simpa using h0 s hs.le
    | succ k ih =>
      intro s hs
      rw [iteratedDeriv_succ]
      have he : iteratedDeriv k f =ᶠ[𝓝 s] fun _ => (0:E) :=
        Filter.Eventually.mono (isOpen_Iio.mem_nhds hs : ∀ᶠ x in 𝓝 s, x ∈ Iio (0:ℝ)) (fun x hx => ih x hx)
      rw [he.deriv_eq,deriv_const]
  rcases ht.lt_or_eq with hh | rfl
  · exact hv k t hh
  · have hC : IsClosed {t : ℝ | iteratedDeriv k f t=0} := isClosed_eq (hc k) continuous_const
    have hz : (0:ℝ) ∈ closure (Iio (0:ℝ)) := by simp [closure_Iio]
    exact (closure_minimal (fun x hx => hv k x hx) hC) hz

set_option maxHeartbeats 700000 in
theorem smooth_compact_causal_laplace_decay (f : ℝ → E) (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport f) (h0 : ∀ t≤0,f t=0) (m : ℕ) {b : ℝ} (hb : 0<b) :
    SymbolDecay b m (vectorLaplace f) := by
  let g := fun k => iteratedDeriv k f
  have hc (k : ℕ) : Continuous (g k) := hf.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)
  have hB (k : ℕ) := (compact_iteratedDeriv_support f hcomp k).exists_bound_of_continuous (hc k)
  choose M hM using hB
  have hM0 (k : ℕ) : 0≤M k := (norm_nonneg (g k 0)).trans (hM k 0)
  have hgz (k : ℕ) : g k 0=0 := causal_smooth_zero_jet f hf h0 k 0 le_rfl
  have h0g : g 0=f := iteratedDeriv_zero
  refine ⟨fun z hz => ambient_vector_laplace_analytic f (M 0) 0 hf.continuous.continuousOn (hM0 0)
     (fun t _ => by simpa [h0g] using hM 0 t) z (by simpa using hb.trans_le hz),M m/b,div_nonneg (hM0 m) hb.le,?_⟩
  intro z hz h1
  have hz' : 0<z.re := hb.trans_le hz
  have he : z^m • vectorLaplace f z = vectorLaplace (g m) z := by
    ext i
    have hci (k : ℕ) : Continuous (fun t => g k t i) := (EuclideanSpace.proj i).continuous.comp (hc k)
    have hdi (k : ℕ) (t : ℝ) : HasDerivAt (fun s => g k s i) (g (k+1) t i) t := by
      have hm := (hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k)) t).hasDerivAt
      rw [←iteratedDeriv_succ] at hm
      exact (((EuclideanSpace.proj i : E →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t hm
    have hd (k : ℕ) (t : ℝ) : ‖g k t i‖≤M k := (PiLp.norm_apply_le _ _).trans (hM k t)
    have hs := laplace_iterated_ibp (fun k t=> g k t i) M 0 z hM0 (by simpa using hz') m
      (fun k _ => (hci k).continuousOn) (fun k _ t _ => hdi k t)
      (fun k _ t _ => by simpa using hd k t)
    simp only [hgz,PiLp.zero_apply,mul_zero,Finset.sum_const_zero,zero_add] at hs
    have hcm : ContinuousOn (g m) (Ioi 0) := (hc m).continuousOn
    have hcf : ContinuousOn f (Ioi 0) := hf.continuous.continuousOn
    change z^m * (vectorLaplace f z) i = (vectorLaplace (g m) z) i
    rw [vectorLaplace_component f (M 0) hcf (fun t _ => by simpa [h0g] using hM 0 t) z hz' i,
      vectorLaplace_component (g m) (M m) hcm (fun t _=>hM m t) z hz' i]
    simpa only [h0g] using hs
  have hn : ‖z‖^m * ‖vectorLaplace f z‖ = ‖vectorLaplace (g m) z‖ := by
    rw [← he,norm_smul,norm_pow]
  apply (le_div_iff₀ (by positivity : 0<‖z‖^m)).mpr
  rw [mul_comm,hn]
  exact (vectorLaplace_bound (g m) (M m) (hc m).continuousOn (fun t _=>hM m t) z hz').trans
    (div_le_div_of_nonneg_left (hM0 m) hb hz)

set_option maxHeartbeats 700000 in
theorem smooth_compact_recovered_by_contour (f : ℝ → E) (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport f) (h0 : ∀ t≤0,f t=0) {b : ℝ} (hb : 0<b) :
    inverseContour (vectorLaplace f) b = f := by
  have h := (smooth_compact_causal_laplace_decay f hf hcomp h0 4 hb).contour
  have htime := contour_admissible_time h
  obtain ⟨ha,A,hA,R,hR⟩ := h
  obtain ⟨hc,hneg,⟨D,hD,hdec⟩,hLap⟩ := actual_contour_inverse_basic hA hR ha
  let c := b+1
  have hcb : b<c := by dsimp [c]; linarith
  have hc0 : 0<c := hb.trans hcb
  let u := inverseContour (vectorLaplace f) b
  obtain ⟨B,hB⟩ := hcomp.exists_bound_of_continuous hf.continuous
  have hFi := vectorLaplace_input_integrable f B hf.continuous.continuousOn
    (fun t _=>hB t) (c:ℂ) (by simpa)
  have hU := (weightedHalf_integrable c b D hcb u hc hdec).1
  have hU_all (z : ℂ) (hz : b<z.re) : IntegrableOn (weightLaplace z u) (Ioi 0) := by
    have hg := (integrableOn_exp_mul_Ioi (a:=b-z.re) (sub_neg.mpr hz) 0).const_mul D
    apply hg.mono'
    · exact (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).smul
        hc.continuousOn).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [weightLaplace,norm_smul,Complex.norm_exp]
      simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      exact (mul_le_mul_of_nonneg_left (hdec t) (Real.exp_nonneg _)).trans_eq (by
        rw [show (b-z.re)*t= -z.re*t+b*t by ring,Real.exp_add]; ring)
  have hUi : IntegrableOn (weightLaplace (c:ℂ) u) (Ioi 0) := hU_all _ (by simpa)
  have hi : IntegrableOn (weightLaplace (c:ℂ) (fun t => u t-f t)) (Ioi 0) := by
    have he : weightLaplace (c:ℂ) (fun t => u t-f t) =
        weightLaplace (c:ℂ) u - weightLaplace (c:ℂ) f := by funext t; simp [weightLaplace,smul_sub]
    rw [he]
    exact hUi.sub hFi
  have hL (y : ℝ) : vectorLaplace (fun t => u t-f t) ((c:ℂ)+(y:ℂ)*Complex.I)=0 := by
    let z := (c:ℂ)+(y:ℂ)*Complex.I
    have hz : z.re=c := by simp [z,Complex.add_re,Complex.mul_re]
    have hpos : 0<z.re := hz.symm ▸ hc0
    have hUb := hU_all z (hz.symm ▸ hcb)
    unfold vectorLaplace
    simp only [smul_sub]
    change (∫ t in Ioi (0:ℝ), weightLaplace z u t-weightLaplace z f t)=_
    have hFb : IntegrableOn (weightLaplace z f) (Ioi 0) :=
      vectorLaplace_input_integrable f B hf.continuous.continuousOn (fun t _=>hB t) z hpos
    have he : (∫ t in Ioi (0:ℝ), weightLaplace z u t)=vectorLaplace f z := hLap z (hz.symm ▸ hcb)
    rw [integral_sub hUb hFb,he]
    exact sub_self _
  have hzero := laplace_unique_positive_time (fun t => u t-f t) c hi
    (hc.sub hf.continuous).continuousOn hL
  funext t
  by_cases ht : 0<t
  · exact sub_eq_zero.mp (hzero t ht)
  · rw [htime.2 t (le_of_not_gt ht), h0 t (le_of_not_gt ht)]

#print axioms smooth_compact_causal_laplace_decay
#print axioms smooth_compact_recovered_by_contour
end MZResidue
