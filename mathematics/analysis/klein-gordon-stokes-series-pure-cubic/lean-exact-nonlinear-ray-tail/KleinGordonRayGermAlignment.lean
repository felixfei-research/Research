import KleinGordonRayVolterraForcing
import KleinGordonFullAnalyticSource

open scoped ENNReal NNReal Convolution
open MeasureTheory Set Filter intervalIntegral
namespace KGActual

local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

/-- With f(t)=p U(tp), the j-fold real-ray convolution is exactly
p times the actual j-fold straight-segment complex Borel convolution.
Only values along the known segment matter. -/
theorem actual_rayFold_matches_complex (u : ℂ→Wiener) (p : ℂ) (f : ℝ→Wiener) (T : ℝ)
    (hfc : Causal f) (he : ∀ s∈Icc 0 T, f s=p • u ((s:ℂ)*p)) (j : ℕ) :
    ∀ t∈Icc 0 T, rayFold f j t=p • analyticBorelFold u j ((t:ℂ)*p) := by
  induction j with
  | zero => intro t ht;simp [rayFold,analyticBorelFold]
  | succ j ih =>
    cases j with
    | zero => exact he
    | succ j =>
      intro t ht
      change rayConv f (rayFold f (j+1)) t =
        p • ∫ s : ℝ in 0..1,((t:ℂ)*p) • wienerConvolution (u ((s:ℂ)*((t:ℂ)*p)))
          (analyticBorelFold u (j+1) (((1-s:ℝ):ℂ)*((t:ℂ)*p)))
      rw [rayConv_interval _ _ hfc (rayFold_causal f hfc _) t ht.1]
      let H : ℝ→Wiener := fun s=>wienerConvolution (u ((s:ℂ)*p))
        (analyticBorelFold u (j+1) (((t-s:ℝ):ℂ)*p))
      have hconv : (∫ s : ℝ in 0..t,wienerConvolution (f s) (rayFold f (j+1) (t-s))) =
          ∫ s in 0..t,(p*p) • H s := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le ht.1] at hs
        have hsT : s∈Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
        have htsT : t-s∈Icc 0 T := ⟨by linarith [hs.2],by linarith [hs.1,ht.2]⟩
        dsimp only [H]
        rw [he s hsT,ih (t-s) htsT,wienerConvolution_smul_left,wienerConvolution_smul_right,smul_smul]
      have hscale : t • (∫ s in 0..1,H (s*t)) = ∫ s in 0..t,H s := by
        simpa only [zero_mul,one_mul] using (intervalIntegral.smul_integral_comp_mul_right (a:=0) (b:=1) H t)
      rw [hconv,intervalIntegral.integral_smul,←hscale]
      rw [←intervalIntegral.integral_smul,←intervalIntegral.integral_smul,←intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp [H]
      rw [show ((s*t:ℝ):ℂ)*p=(s:ℂ)*((t:ℂ)*p) by push_cast;ring,
        show ((t-s*t:ℝ):ℂ)*p=((1-s:ℝ):ℂ)*((t:ℂ)*p) by push_cast;ring]
      let v : Wiener := wienerConvolution (u ((s:ℂ)*((t:ℂ)*p))) (analyticBorelFold u (j+1) (((1-s:ℝ):ℂ)*((t:ℂ)*p)))
      change (p*p) • ((t:ℂ) • v) = p • (((t:ℂ)*p) • v)
      rw [smul_smul,smul_smul]
      congr 1
      ring

def shiftedOddCoefficient (c : ℕ→ℂ) (n : ℕ) : ℂ :=
  if Odd (n+3) then c (n+3) else 0

/-- The full real-ray source is exactly the scaled full complex nonlinear
source, including every odd degree, with the original index shift. -/
theorem actual_ray_source_matches_complex (c : ℕ→ℂ) (u : ℂ→Wiener) (p : ℂ) (f : ℝ→Wiener)
    (T : ℝ) (hfc : Causal f) (he : ∀ s∈Icc 0 T, f s=p • u ((s:ℂ)*p))
    (t : ℝ) (ht : t∈Icc 0 T)
    (hs : Summable (fun j=>‖if 3≤j ∧ Odd j then c j • analyticBorelFold u j ((t:ℂ)*p) else 0‖)) :
    rayNonlinear (shiftedOddCoefficient c) f t=p • nonlinearAnalyticSource c u ((t:ℂ)*p) := by
  let a : ℕ→Wiener := fun j=>if 3≤j ∧ Odd j then c j • analyticBorelFold u j ((t:ℂ)*p) else 0
  have ha : Summable a := hs.of_norm
  have ha3 : Summable (fun n=>a (n+3)) := (summable_nat_add_iff 3).2 ha
  have hzero : ∑ j∈Finset.range 3,a j=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj3 : j<3 := Finset.mem_range.mp hj
    simp [a,not_le_of_gt hj3]
  have hshift : ∑' j,a (j+3)=∑' j,a j := by
    simpa only [hzero,zero_add] using ha.sum_add_tsum_nat_add 3
  unfold rayNonlinear nonlinearAnalyticSource
  change (∑' n,shiftedOddCoefficient c n • rayFold f (n+3) t)=p • ∑' n,a n
  rw [←hshift]
  change (∑' n,shiftedOddCoefficient c n • rayFold f (n+3) t)=
    (ContinuousLinearMap.lsmul ℂ ℂ p : Wiener→L[ℂ] Wiener) (∑' n,a (n+3))
  rw [ContinuousLinearMap.map_tsum _ ha3]
  apply tsum_congr
  intro n
  change shiftedOddCoefficient c n • rayFold f (n+3) t=p • a (n+3)
  rw [actual_rayFold_matches_complex u p f T hfc he _ t ht]
  by_cases ho : Odd (n+3)
  · simp [shiftedOddCoefficient,a,ho,show 3≤n+3 by omega,smul_smul,mul_comm]
  · simp [shiftedOddCoefficient,a,ho]

end KGActual
#print axioms KGActual.actual_rayFold_matches_complex

#print axioms KGActual.actual_ray_source_matches_complex
