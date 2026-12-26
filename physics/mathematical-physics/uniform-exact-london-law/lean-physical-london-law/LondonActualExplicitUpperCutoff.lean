import LondonActualUniformFermionUpper
import LondonActualC6UnconditionalSource
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000

lemma london_positive_part_square_deriv (x:ℝ):HasDerivAt londonPositivePartSquare (x+|x|) x:=by
  unfold londonPositivePartSquare
  convert (((hasDerivAt_id x).pow 2).add (london_x_abs_x_derivative x)).div_const 2 using 1 <;> simp only [id_eq] <;> ring

def londonUpperCutoff (t:ℝ):ℝ:=800*(londonPositivePartSquare (1/10-t)-2*londonPositivePartSquare (3/40-t)+londonPositivePartSquare (1/20-t))
def londonUpperCutoffDeriv (t:ℝ):ℝ:= -800*((1/10-t+|1/10-t|)-2*(3/40-t+|3/40-t|)+(1/20-t+|1/20-t|))

/-- Fully explicit C¹ radial cutoff for the upper theorem; no
cutoff existence assumption remains. Compact transition and uniform
40 derivative bound follow from its quadratic spline formula. -/
theorem actual_london_upper_cutoff_properties:
    Continuous londonUpperCutoff ∧ Continuous londonUpperCutoffDeriv ∧
    (∀t,HasDerivAt londonUpperCutoff (londonUpperCutoffDeriv t) t) ∧
    (∀t,0≤londonUpperCutoff t) ∧ (∀t,londonUpperCutoff t≤1) ∧
    (∀t≤(1/20:ℝ),londonUpperCutoff t=1) ∧ (∀t≥(1/10:ℝ),londonUpperCutoff t=0) ∧
    (∀t≥(1/10:ℝ),londonUpperCutoffDeriv t=0) ∧ (∀t≤(1/20:ℝ),londonUpperCutoffDeriv t=0) ∧
    (∀t,|londonUpperCutoffDeriv t|≤40):=by
  have hd:∀t,HasDerivAt londonUpperCutoff (londonUpperCutoffDeriv t) t:=by
    intro t
    have hF:∀c:ℝ,HasDerivAt (fun x:ℝ=>londonPositivePartSquare (c-x)) (-((c-t)+|c-t|)) t:=by
      intro c
      convert (london_positive_part_square_deriv (c-t)).comp t ((hasDerivAt_const t c).sub (hasDerivAt_id t)) using 1 <;> (try simp only [Function.comp_apply,id_eq,zero_sub]) <;> ring
    unfold londonUpperCutoff londonUpperCutoffDeriv
    convert (((hF (1/10)).sub ((hF (3/40)).const_mul 2)).add (hF (1/20))).const_mul 800 using 1 <;> ring
  have hc:Continuous londonUpperCutoff:=continuous_iff_continuousAt.mpr (fun t=>(hd t).continuousAt)
  have hc':Continuous londonUpperCutoffDeriv:=by
    unfold londonUpperCutoffDeriv;fun_prop
  have h0:∀x:ℝ,x≤0→londonPositivePartSquare x=0:=by
    intro x h;unfold londonPositivePartSquare;rw [abs_of_nonpos h];ring
  have hpos:∀x:ℝ,0≤x→londonPositivePartSquare x=x^2:=by
    intro x h;unfold londonPositivePartSquare;rw [abs_of_nonneg h];ring
  have h1P:∀t≤(1/20:ℝ),londonUpperCutoff t=1 ∧ londonUpperCutoffDeriv t=0:=by
    intro t ht
    have ha:0≤(1/20:ℝ)-t:=by linarith
    have hm:0≤(3/40:ℝ)-t:=by linarith
    have hb:0≤(1/10:ℝ)-t:=by linarith
    unfold londonUpperCutoff londonUpperCutoffDeriv
    rw [hpos _ ha,hpos _ hm,hpos _ hb,abs_of_nonneg ha,abs_of_nonneg hm,abs_of_nonneg hb]
    constructor <;> ring
  have h0P:∀t≥(1/10:ℝ),londonUpperCutoff t=0 ∧ londonUpperCutoffDeriv t=0:=by
    intro t ht
    have ha:(1/20:ℝ)-t≤0:=by linarith
    have hm:(3/40:ℝ)-t≤0:=by linarith
    have hb:(1/10:ℝ)-t≤0:=by linarith
    unfold londonUpperCutoff londonUpperCutoffDeriv
    rw [h0 _ ha,h0 _ hm,h0 _ hb,abs_of_nonpos ha,abs_of_nonpos hm,abs_of_nonpos hb]
    constructor <;> ring
  have hAM:∀t:ℝ,1/20≤t→t≤3/40→londonUpperCutoff t=1-800*(t-1/20)^2 ∧ londonUpperCutoffDeriv t= -1600*(t-1/20):=by
    intro t hat hmt
    have ha:(1/20:ℝ)-t≤0:=by linarith
    have hm:0≤(3/40:ℝ)-t:=by linarith
    have hb:0≤(1/10:ℝ)-t:=by linarith
    unfold londonUpperCutoff londonUpperCutoffDeriv
    rw [h0 _ ha,hpos _ hm,hpos _ hb,abs_of_nonpos ha,abs_of_nonneg hm,abs_of_nonneg hb]
    constructor <;> ring
  have hMB:∀t:ℝ,3/40≤t→t≤1/10→londonUpperCutoff t=800*(1/10-t)^2 ∧ londonUpperCutoffDeriv t= -1600*(1/10-t):=by
    intro t hmt hbt
    have ha:(1/20:ℝ)-t≤0:=by linarith
    have hm:(3/40:ℝ)-t≤0:=by linarith
    have hb:0≤(1/10:ℝ)-t:=by linarith
    unfold londonUpperCutoff londonUpperCutoffDeriv
    rw [h0 _ ha,h0 _ hm,hpos _ hb,abs_of_nonpos ha,abs_of_nonpos hm,abs_of_nonneg hb]
    constructor <;> ring
  have hRange:∀t,0≤londonUpperCutoff t ∧ londonUpperCutoff t≤1 ∧ |londonUpperCutoffDeriv t|≤40:=by
    intro t
    by_cases ha:t≤1/20
    · rw [(h1P t ha).1,(h1P t ha).2];norm_num
    by_cases hm:t≤3/40
    · rw [(hAM t (le_of_not_ge ha) hm).1,(hAM t (le_of_not_ge ha) hm).2]
      have H:0≤t-1/20:=by linarith
      have H2:t-1/20≤1/40:=by linarith
      have HB:=pow_le_pow_left₀ H H2 2
      refine ⟨by nlinarith only [HB],by nlinarith only [sq_nonneg (t-1/20)],?_⟩
      rw [abs_of_nonpos (by linarith only [H])];linarith only [H2]
    by_cases hb:t≤1/10
    · rw [(hMB t (le_of_not_ge hm) hb).1,(hMB t (le_of_not_ge hm) hb).2]
      have H:0≤1/10-t:=by linarith
      have H2:1/10-t≤1/40:=by linarith
      have HB:=pow_le_pow_left₀ H H2 2
      refine ⟨by positivity,by nlinarith only [HB],?_⟩
      rw [abs_of_nonpos (by linarith only [H])];linarith only [H2]
    · rw [(h0P t (le_of_not_ge hb)).1,(h0P t (le_of_not_ge hb)).2];norm_num
  exact ⟨hc,hc',hd,fun t=>(hRange t).1,fun t=>(hRange t).2.1,fun t h=>(h1P t h).1,
    fun t h=>(h0P t h).1,fun t h=>(h0P t h).2,fun t h=>(h1P t h).2,fun t=>(hRange t).2.2⟩

#print axioms actual_london_upper_cutoff_properties
end
end LondonLower
