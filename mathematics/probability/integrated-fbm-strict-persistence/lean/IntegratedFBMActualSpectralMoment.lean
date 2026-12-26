import IntegratedFBMActualNormalizedDilation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace IntegratedFBM
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped Topology BigOperators

def spectralLogWeight (x : ℝ) : ℝ := 1+Real.log (2+|x|)^2

theorem actual_log_weight_continuous : Continuous spectralLogWeight := by
  unfold spectralLogWeight
  exact continuous_const.add ((Continuous.log (continuous_const.add continuous_abs)
    (fun x => ne_of_gt (by positivity : 0<2+|x|))).pow 2)

theorem actual_log_weight_nn (x : ℝ) : 0≤spectralLogWeight x := by unfold spectralLogWeight; positivity

theorem actual_log_weight_ge_one (x : ℝ) : 1≤spectralLogWeight x := by unfold spectralLogWeight; nlinarith

theorem actual_log_weight_even (x : ℝ) : spectralLogWeight (-x)=spectralLogWeight x := by
  simp [spectralLogWeight]

theorem actual_log_weight_power_tail {r : ℝ} (hr : 0<r) :
    ∃ R : ℝ, 2≤R ∧ ∀ x, R≤x → spectralLogWeight x≤(1+(2:ℝ)^r)*x^r := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((isLittleO_log_rpow_rpow_atTop (2:ℝ) hr).eventuallyLE)
  refine ⟨max 2 R,le_max_left _ _,?_⟩
  intro x hx
  have h2 : 2≤x := (le_max_left _ _).trans hx
  have hxp : 0<x := by linarith
  have hz := hR (x+2) (by linarith [(le_max_right (2:ℝ) R).trans hx])
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by positivity :0≤x+2) _),
    abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith : 1≤x+2)) _)] at hz
  have hz' : Real.log (x+2)^(2:ℕ)≤(x+2)^r := by
    simpa only [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hz
  have hp : (x+2)^r≤(2*x)^r := Real.rpow_le_rpow (by positivity) (by linarith) hr.le
  rw [Real.mul_rpow (by norm_num :0≤(2:ℝ)) hxp.le] at hp
  have h1 : 1≤x^r := by
    simpa using Real.rpow_le_rpow (show 0≤(1:ℝ) by norm_num) (show 1≤x by linarith) hr.le
  unfold spectralLogWeight
  rw [abs_of_pos hxp,add_comm (2:ℝ) x]
  calc
    _≤x^r+(2:ℝ)^r*x^r := add_le_add h1 (hz'.trans hp)
    _=_ := by ring

set_option maxHeartbeats 900000 in
/-- Integrability of a continuous even nonnegative density with a
strictly integrable absolute power tail, including the negative axis. -/
theorem actual_integrable_of_power_tail {f : ℝ→ℝ} (hc:Continuous f)
    (hn:∀ x,0≤f x) (hev:∀ x,f (-x)=f x)
    {R C p:ℝ} (hR:0<R) (hC:0≤C) (hp:1<p)
    (hT:∀ x,R≤x→f x≤C*x^(-p)) :
    Integrable f := by
  have hP : IntegrableOn (fun x : ℝ => C*x^(-p)) (Set.Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (a:= -p) (by linarith) hR).const_mul C
  have hpos : IntegrableOn f (Set.Ioi R) := by
    apply hP.mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hn x)]
    exact hT x hx.le
  have hneg : IntegrableOn f (Set.Iio (-R)) := by
    have H := ((Measure.measurePreserving_neg (volume:Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2 hpos
    simpa only [Function.comp_def,neg_preimage,neg_Ioi,hev] using H
  have hmid : IntegrableOn f (Set.Icc (-R) R) := hc.continuousOn.integrableOn_compact isCompact_Icc
  have H : Set.Iio (-R) ∪ Set.Icc (-R) R ∪ Set.Ioi R = (Set.univ:Set ℝ) := by
    ext x
    simp only [Set.mem_union,Set.mem_Iio,Set.mem_Icc,Set.mem_Ioi,Set.mem_univ,iff_true]
    by_cases hx:x< -R
    · exact Or.inl (Or.inl hx)
    · by_cases hx':R<x
      · exact Or.inr hx'
      · exact Or.inl (Or.inr ⟨le_of_not_gt hx,le_of_not_gt hx'⟩)
  rw [←integrableOn_univ,←H]
  exact (hneg.union hmid).union hpos

theorem actual_density_log_moment_of_power_tail {f:ℝ→ℝ} (hc:Continuous f)
    (hn:∀ x,0≤f x) (hev:∀ x,f (-x)=f x)
    {R C p:ℝ} (hR:0<R) (hC:0≤C) (hp:1<p)
    (hT:∀ x,R≤x→f x≤C*x^(-p)) :
    Integrable (fun x=>f x*spectralLogWeight x) := by
  let r:ℝ := (p-1)/2
  have hr : 0<r := by unfold r;linarith
  obtain ⟨L,hL,hlog⟩ := actual_log_weight_power_tail hr
  have hRp : 0<max R L := hR.trans_le (le_max_left _ _)
  apply actual_integrable_of_power_tail (hc.mul actual_log_weight_continuous)
    (fun x=>mul_nonneg (hn x) (actual_log_weight_nn x))
    (fun x=>by rw [hev,actual_log_weight_even]) hRp
    (show 0≤C*(1+(2:ℝ)^r) by positivity) (show 1<p-r by unfold r;linarith)
  intro x hx
  have hxp:0<x:=hRp.trans_le hx
  calc
    _≤(C*x^(-p))*((1+(2:ℝ)^r)*x^r) :=
      mul_le_mul (hT x ((le_max_left _ _).trans hx)) (hlog x ((le_max_right _ _).trans hx))
        (actual_log_weight_nn x) (by positivity)
    _=C*(1+(2:ℝ)^r)*x^(-(p-r)) := by
      rw [show -(p-r)= -p+r by ring,Real.rpow_add hxp]; ring

/-- Actual local average of a continuous Lebesgue spectral density. -/
def spectralLocalAverage (f:ℝ→ℝ) (a:ℝ):ℝ :=
  (∫ x in -a..a, f x)/(2*a)

def HasSpectralLocalDensity (f:ℝ→ℝ) (d:ℝ):Prop :=
  ∀ ε>0, ∃ δ>0, ∀ a, 0<a→a<δ→ |spectralLocalAverage f a-d|≤ε

theorem actual_continuous_density_local_average {f:ℝ→ℝ} (hc:Continuous f) :
    HasSpectralLocalDensity f (f 0) := by
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=0)) ε hε
  refine ⟨δ,hδ,?_⟩
  intro a ha had
  have hfi : IntervalIntegrable f volume (-a) a := hc.intervalIntegrable _ _
  have hci : IntervalIntegrable (fun _ : ℝ=>f 0) volume (-a) a := continuous_const.intervalIntegrable _ _
  have hnorm : ∀ x ∈ Set.uIoc (-a) a, ‖f x-f 0‖≤ε := by
    intro x hx
    rw [uIoc_of_le (by linarith : -a≤a)] at hx
    have ht : dist x (0:ℝ)<δ := by
      rw [Real.dist_eq,sub_zero]
      exact (abs_le.mpr ⟨hx.1.le,hx.2⟩).trans_lt had
    simpa [Real.dist_eq,Real.norm_eq_abs] using (H ht).le
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rw [Real.norm_eq_abs,show a- -a=2*a by ring,abs_of_pos (by positivity :0<2*a)] at hI
  have heq : spectralLocalAverage f a-f 0=(∫ x in -a..a, f x-f 0)/(2*a) := by
    unfold spectralLocalAverage
    rw [intervalIntegral.integral_sub hfi hci,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [heq,abs_div,abs_of_pos (by positivity :0<2*a)]
  exact (div_le_iff₀ (by positivity :0<2*a)).2 (by linarith [hI])

end
end IntegratedFBM
#print axioms IntegratedFBM.actual_log_weight_power_tail
#print axioms IntegratedFBM.actual_integrable_of_power_tail
#print axioms IntegratedFBM.actual_density_log_moment_of_power_tail
#print axioms IntegratedFBM.actual_continuous_density_local_average
