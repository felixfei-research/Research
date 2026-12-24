import LiebActualWeakMollifierContraction
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Strong L² approximate identity on arbitrary Hilbert fields:
density of continuous compactly supported fields, the just-proved
literal convolution contraction, and the actual compact smooth
approximate identity. No derivative or Sobolev density premise. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology Metric ContinuousLinearMap Function
open scoped ENNReal ContDiff Convolution Pointwise RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {E H:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume:Measure E).IsAddHaarMeasure]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem actual_mollify_L2_sub (g f:E→H) (hg:MemLp g 2) (hf:MemLp f 2) (r:ℝ) (hr:0<r) (x:E) :
    actualMollify r hr (fun y=>g y-f y) x=actualMollify r hr g x-actualMollify r hr f x := by
  let k:=(actualSmoothBump r hr : ContDiffBump (0:E)).normed volume
  change (∫ t,k t • (g (x-t)-f (x-t)))=(∫ t,k t • g (x-t))-(∫ t,k t • f (x-t))
  simp_rw [smul_sub]
  rw [integral_sub (actual_mollify_integrand_integrable g hg r hr x) (actual_mollify_integrand_integrable f hf r hr x)]

theorem actual_mollify_L2_error_compare (g f:E→H) (hg:MemLp g 2) (hf:MemLp f 2) (r:ℝ) (hr:0<r) :
    (∫ x,‖actualMollify r hr g x-g x‖^2)≤
      3*((∫ x,‖actualMollify r hr f x-f x‖^2)+2*(∫ x,‖g x-f x‖^2)) := by
  let A:=actualMollify r hr g
  let B:=actualMollify r hr f
  have ha:MemLp A 2:=(actual_mollify_arbitrary_L2_contraction g hg r hr).1
  have hb:MemLp B 2:=(actual_mollify_arbitrary_L2_contraction f hf r hr).1
  have hAB:MemLp (fun x=>A x-B x) 2:=ha.sub hb
  have hBf:MemLp (fun x=>B x-f x) 2:=hb.sub hf
  have hgf:MemLp (fun x=>g x-f x) 2:=hg.sub hf
  have hfA:MemLp (fun x=>A x-g x) 2:=ha.sub hg
  have hI (u:E→H) (hu:MemLp u 2) : Integrable (fun x=>‖u x‖^2) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  let C1 x:=‖A x-B x‖^2
  let C2 x:=‖B x-f x‖^2
  let C3 x:=‖g x-f x‖^2
  have hC1:Integrable C1:=hI _ hAB
  have hC2:Integrable C2:=hI _ hBf
  have hC3:Integrable C3:=hI _ hgf
  have hBound x:‖A x-g x‖^2≤3*(C1 x+C2 x+C3 x) := by
    have hT:‖A x-g x‖≤‖A x-B x‖+‖B x-f x‖+‖g x-f x‖ := by
      calc
        _≤‖A x-f x‖+‖f x-g x‖:=by
          simpa only [sub_add_sub_cancel] using norm_add_le (A x-f x) (f x-g x)
        _≤_ := by
          rw [norm_sub_rev (f x) (g x)]
          exact add_le_add_right (by simpa only [sub_add_sub_cancel] using norm_add_le (A x-B x) (B x-f x)) _
    have hsq:=pow_le_pow_left₀ (norm_nonneg _) hT 2
    change ‖A x-g x‖^2≤3*(‖A x-B x‖^2+‖B x-f x‖^2+‖g x-f x‖^2)
    nlinarith only [hsq,sq_nonneg (‖A x-B x‖-‖B x-f x‖),
      sq_nonneg (‖A x-B x‖-‖g x-f x‖),sq_nonneg (‖B x-f x‖-‖g x-f x‖)]
  have hC: (∫ x,C1 x)≤∫ x,C3 x := by
    have he (x:E):A x-B x=actualMollify r hr (fun y=>g y-f y) x :=
      (actual_mollify_L2_sub g f hg hf r hr x).symm
    simpa only [C1,C3,he] using (actual_mollify_arbitrary_L2_contraction (fun y=>g y-f y) hgf r hr).2
  have ht:=integral_mono (hI _ hfA) (((hC1.add hC2).add hC3).const_mul 3) hBound
  change (∫ x,‖A x-g x‖^2)≤∫ x,3*((C1+C2) x+C3 x) at ht
  rw [integral_const_mul,integral_add (hC1.add hC2) hC3] at ht
  change (∫ x,‖A x-g x‖^2)≤3*((∫ x,C1 x+C2 x)+(∫ x,C3 x)) at ht
  rw [integral_add hC1 hC2] at ht
  change (∫ x,‖A x-g x‖^2)≤3*((∫ x,C2 x)+2*(∫ x,C3 x))
  linarith only [ht,hC]

theorem actual_mollify_arbitrary_L2_strong (g:E→H) (hg:MemLp g 2)
    (r:ℕ→ℝ) (hr:∀ n,0<r n) (hT:Tendsto r atTop (𝓝 0)) (R:ℝ) (hR:0<R) (hB:∀ n,r n≤R) :
    Tendsto (fun n=>∫ x,‖actualMollify (r n) (hr n) g x-g x‖^2) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hg' : MemLp g (ENNReal.ofReal (2:ℝ)) volume := by simpa using hg
  obtain ⟨f,hfC,hgf,hf,hfm⟩:=hg'.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : 0<(2:ℝ)) (show 0<ε/12 by positivity)
  have hgf' : (∫ x,‖g x-f x‖^2)≤ε/12 := by simpa only [Real.rpow_two] using hgf
  have hfm':MemLp f 2:=by simpa using hfm
  let K:=tsupport f
  have hF:=actual_mollify_L2 f hf K hfC.isCompact (fun x hx=>by by_contra h;exact hx (subset_closure h)) r hr hT R hR hB
  obtain ⟨n0,hn0⟩:=Metric.tendsto_atTop.mp hF (ε/12) (by positivity)
  refine ⟨n0,fun n hn=>?_⟩
  have hSmall := hn0 n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _=>sq_nonneg _)] at hSmall
  have hMain:=actual_mollify_L2_error_compare g f hg hfm' (r n) (hr n)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _=>sq_nonneg _)]
  linarith only [hMain,hSmall,hgf',hε]

#print axioms actual_mollify_L2_sub
#print axioms actual_mollify_L2_error_compare
#print axioms actual_mollify_arbitrary_L2_strong
end LiebFiniteSpinSewing
