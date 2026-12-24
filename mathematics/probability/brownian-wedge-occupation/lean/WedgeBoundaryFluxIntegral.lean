import WedgeBoundaryFluxTail
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
open Real Set MeasureTheory intervalIntegral Filter
noncomputable section
namespace BrownianWedgeOccupation

def fluxConstant (α K C : ℝ) :=
  C*(α/slack α)^α*(powerConstant K α (slack α)+
    (Real.sqrt (Real.log 3)/α+logWeightConstant (slack α)/(max (α-1) 0+slack α))*
      powerConstant K (max (α-1) 0+slack α) (slack α))

/-- The full positive ray integral is integrable in time, given the
paper's actual near-zero free-kernel bound, logarithmic q bound, and
semigroup three-piece estimate with Gaussian tail. -/
theorem actual_time_flux_integrable (P q : ℝ → ℝ) (α K C C0 C1 C2 : ℝ)
    (hα : 0<α) (hK : 1≤K) (hC : 0≤C)
    (hC0 : 0≤C0) (hC1 : 0≤C1) (hC2 : 0≤C2)
    (hPmeas : Measurable P) (hPpos : ∀ s>0, 0≤P s)
    (hnear : ∀ s∈Ioc (0:ℝ) timeStart, P s≤C0*s^(α/2-1))
    (hq0 : ∀ s>timeStart, 0≤q s)
    (hq : ∀ s>timeStart, q s≤C*s^(-α/2)*(Real.log s)^α)
    (hfar : ∀ s>timeStart, P s≤C1*(s⁻¹*q s*boundaryBracket α K s)+C2*s^(-2:ℝ)) :
    IntegrableOn P (Ioi 0) volume := by
  let A := fluxConstant α K C
  have ht : 0<timeStart := Real.exp_pos _
  have hd : 0<slack α := (flux_exponent_slack α hα).1
  have hi0 : IntegrableOn (fun s:ℝ => s^(α/2-1)) (Ioc 0 timeStart) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
      (intervalIntegrable_rpow' (show -1<α/2-1 by linarith))
  have hiP0 : IntegrableOn P (Ioc 0 timeStart) volume := by
    apply (hi0.integrable.const_mul C0).mono' hPmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=timeStart))] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (hPpos s hs.1)]
    exact hnear s hs
  have hi1 : IntegrableOn (fun s:ℝ => s^(-1-slack α)) (Ioi timeStart) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ht
  have hi2 : IntegrableOn (fun s:ℝ => s^(-2:ℝ)) (Ioi timeStart) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ht
  have hiMajor := (hi1.integrable.const_mul (C1*A)).add (hi2.integrable.const_mul C2)
  have hiPt : IntegrableOn P (Ioi timeStart) volume := by
    apply hiMajor.mono' hPmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=timeStart))] with s hs
    have hst : timeStart<s := hs
    obtain ⟨a,ha,heq,hBound⟩ := actual_flux_tail_bound α K C s (q s) hα hK hC hst.le (hq0 s hst) (hq s hst)
    change a=A at heq
    rw [heq] at hBound
    rw [Real.norm_eq_abs,abs_of_nonneg (hPpos s (ht.trans hst))]
    have hh := hfar s hst
    have hm := mul_le_mul_of_nonneg_left hBound hC1
    change P s≤C1*A*s^(-1-slack α)+C2*s^(-2:ℝ)
    linarith
  have hset : Ioc (0:ℝ) timeStart ∪ Ioi timeStart=Ioi 0 := by
    ext s
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact ht.trans h
    · intro h
      by_cases hs : s≤timeStart
      · exact Or.inl ⟨h,hs⟩
      · exact Or.inr (lt_of_not_ge hs)
  rw [← hset]
  exact hiP0.union hiPt

/-- A positive physical flux throughout the positive-time half-line gives
a strictly positive total flux, in addition to integrability. -/
theorem positive_total_flux (P : ℝ → ℝ) (hi : IntegrableOn P (Ioi 0) volume)
    (hpos : ∀ s>0, 0<P s) :
    0<(∫ s in Ioi (0:ℝ),P s) := by
  have hae : 0≤ᶠ[ae (volume.restrict (Ioi (0:ℝ)))] P := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    exact (hpos s hs).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hae hi]
  have hsub : Ioc (0:ℝ) 1⊆Function.support P ∩ Ioi 0 := by
    intro s hs
    exact ⟨(hpos s hs.1).ne',hs.1⟩
  have hme := measure_mono (μ:=volume) hsub
  rw [Real.volume_Ioc,sub_zero,ENNReal.ofReal_one] at hme
  exact lt_of_lt_of_le zero_lt_one hme

/-- Direct positive-measure monotonicity of the time-truncated boundary
flux, as in the physical identity P_t^Vh(0)=∫_0^t P(s)ds. -/
theorem boundary_flux_monotone (P : ℝ → ℝ) (s t : ℝ)
    (hs : 0≤s) (hst : s≤t)
    (hi : IntegrableOn P (Ioi 0) volume) (hp : ∀ r>0, 0≤P r) :
    (∫ r in (0:ℝ)..s,P r)≤∫ r in (0:ℝ)..t,P r := by
  rw [intervalIntegral.integral_of_le hs,intervalIntegral.integral_of_le (hs.trans hst)]
  apply setIntegral_mono_set (hi.mono_set (fun x hx => hx.1)) (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hr
    exact hp r hr.1)
  exact Filter.Eventually.of_forall (fun x hx => ⟨hx.1,hx.2.trans hst⟩)

#print axioms actual_time_flux_integrable
#print axioms positive_total_flux
#print axioms boundary_flux_monotone
end BrownianWedgeOccupation

