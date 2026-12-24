import CapillarySignedTangent
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

open Real Set MeasureTheory
noncomputable section
namespace CapillarySigned

def gauge (c q Q T : ℝ) : ℝ := (c*Real.sqrt T+Real.sqrt (T+q*Q))/q
def rho (c Q : ℝ) : ℝ := max (Real.sqrt (max (1-Q) 0)-c) 0

theorem gauge_positive (c q Q T : ℝ) (hc : 0<c) (hq : 0<q) (hQ : 0<Q) (hT : 0<T) :
    0<gauge c q Q T := by unfold gauge; positivity

theorem gauge_squared (c q Q T : ℝ) (hq : 0<q) (hQ : 0<Q) (hT : 0<T) :
    gauge c q Q T^2 = 2*W c q Q T := by
  have h1 := Real.sq_sqrt hT.le
  have h2 := Real.sq_sqrt (show 0≤T+q*Q by positivity)
  unfold gauge W M
  rw [Real.sqrt_mul hT.le]
  field_simp [hq.ne']
  nlinarith only [h1,h2,congrArg (fun x : ℝ => c^2*x) h1]

theorem gauge_quadratic (c q Q T : ℝ) (hcq : q=1-c^2)
    (hq : 0<q) (hQ : 0<Q) (hT : 0<T) :
    q*(gauge c q Q T)^2-2*c*Real.sqrt T*gauge c q Q T-(Q+T)=0 := by
  have h1 := Real.sq_sqrt hT.le
  have h2 := Real.sq_sqrt (show 0≤T+q*Q by positivity)
  unfold gauge
  field_simp [hq.ne']
  ring_nf
  rw [h1,h2]
  rw [hcq]; ring

theorem lens_roof_bound (c q Q T : ℝ) (hc : 0<c) (hc1 : c≤1)
    (hcq : q=1-c^2) (hq : 0<q) (hQ : 0<Q) (hT : 0<T)
    (hW : 2*W c q Q T≤1) : T≤rho c Q^2 := by
  let P := gauge c q Q T
  have hP0 : 0<P := gauge_positive c q Q T hc hq hQ hT
  have hp2 : P^2≤1 := by unfold P; rw [gauge_squared c q Q T hq hQ hT]; exact hW
  have hp1 : P≤1 := (sq_le_sq₀ hP0.le (by norm_num)).mp (by simpa using hp2)
  have hquad := gauge_quadratic c q Q T hcq hq hQ hT
  change q*P^2-2*c*Real.sqrt T*P-(Q+T)=0 at hquad
  have hs0 := Real.sqrt_nonneg T
  have hs2 := Real.sq_sqrt hT.le
  have hcoef : 0≤q*P-2*c*Real.sqrt T := by
    unfold P gauge
    have hroot : Real.sqrt T≤Real.sqrt (T+q*Q) :=
      Real.sqrt_le_sqrt (by linarith [mul_pos hq hQ])
    have hsmall : c*Real.sqrt T≤Real.sqrt T := mul_le_of_le_one_left hs0 hc1
    have e : q*((c*Real.sqrt T+Real.sqrt (T+q*Q))/q)-2*c*Real.sqrt T =
        Real.sqrt (T+q*Q)-c*Real.sqrt T := by field_simp [hq.ne']; ring
    rw [e]
    exact sub_nonneg.mpr (hsmall.trans hroot)
  have hex : 0≤(1-P)*(q*(1+P)-2*c*Real.sqrt T) :=
    mul_nonneg (sub_nonneg.mpr hp1) (by linarith only [hcoef,hq])
  have hball : Q+(Real.sqrt T+c)^2≤1 := by
    nlinarith only [hex,hquad,hcq,hs2]
  have hsq : (Real.sqrt T+c)^2≤1-Q := by linarith only [hball]
  have h1Q : 0≤1-Q := (sq_nonneg _).trans hsq
  have hr : Real.sqrt T+c≤Real.sqrt (1-Q) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt h1Q]
    exact hsq
  have hrho : Real.sqrt T≤rho c Q := by
    unfold rho
    rw [max_eq_left h1Q]
    exact (le_sub_iff_add_le.mpr hr).trans (le_max_left _ _)
  have hs := pow_le_pow_left₀ hs0 hrho 2
  rwa [hs2] at hs

theorem signed_tangent_roof_bound (c q X Z Q T : ℝ)
    (hc : 0<c) (hc1 : c≤1) (hcq : q=1-c^2) (hq : 0<q)
    (hX : 0<X) (hZ : 0<Z) (hQ : 0<Q) (hT : 0<T)
    (hpolar : tangent c q X Z Q T≤1) : T≤rho c Q^2 :=
  lens_roof_bound c q Q T hc hc1 hcq hq hQ hT
    ((actual_signed_tangent c q X Z Q T hc hq hX hZ hQ hT).1.trans hpolar)

theorem comparison_equality_ray (c q X Q t s : ℝ)
    (hc : 0<c) (hq : 0<q) (hX : 0<X) (hQ : 0<Q) (ht : 0<t) (hs : 0<s) :
    (tangent c q X (s^2) Q (t*s)=2*W c q Q (t*s) ↔ Q/X=t/s) := by
  rw [(actual_signed_tangent c q X (s^2) Q (t*s) hc hq hX (sq_pos_of_pos hs) hQ (mul_pos ht hs)).2]
  rw [div_eq_div_iff hX.ne' hs.ne']
  constructor
  · intro h
    apply (mul_right_cancel₀ hs.ne')
    nlinarith only [h]
  · intro h
    nlinarith only [congrArg (fun v : ℝ => v*s) h]

/-- The actual preimage fiber need not be an interval. Pointwise polar
membership puts it in the reference vertical interval; its genuine
Lebesgue measure, not an assumed interval length, is bounded. -/
theorem actual_signed_horizontal_fiber_bound (c q X Q t : ℝ) (S : Set ℝ)
    (hc : 0<c) (hc1 : c≤1) (hcq : q=1-c^2) (hq : 0<q)
    (hX : 0<X) (hQ : 0<Q) (ht : 0<t)
    (hpolar : ∀ s∈S, 0<s ∧ tangent c q X (s^2) Q (t*s)≤1) :
    t*volume.real S≤rho c Q^2 := by
  have hsub : S⊆Ioc (0:ℝ) (rho c Q^2/t) := by
    intro s hs
    obtain ⟨hs0,hp⟩ := hpolar s hs
    have hb := signed_tangent_roof_bound c q X (s^2) Q (t*s)
      hc hc1 hcq hq hX (sq_pos_of_pos hs0) hQ (mul_pos ht hs0) hp
    exact ⟨hs0,(le_div_iff₀ ht).mpr (by linarith only [hb])⟩
  have hrad : 0≤rho c Q^2/t := by positivity
  have hvol := measure_mono (μ:=volume) hsub
  rw [Real.volume_Ioc,sub_zero] at hvol
  have hbound : volume.real S≤rho c Q^2/t := by
    unfold Measure.real
    exact (ENNReal.toReal_mono (by simp) hvol).trans_eq (ENNReal.toReal_ofReal hrad)
  exact by linarith only [(le_div_iff₀ ht).mp hbound]

#print axioms gauge_squared
#print axioms gauge_quadratic
#print axioms lens_roof_bound
#print axioms comparison_equality_ray
#print axioms actual_signed_horizontal_fiber_bound
end CapillarySigned
