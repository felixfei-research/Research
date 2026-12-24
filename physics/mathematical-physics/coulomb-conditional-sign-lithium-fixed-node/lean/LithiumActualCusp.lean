import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

open Filter Set
open scoped Topology
noncomputable section
namespace LithiumCoulomb

/-- Eq. (2) on the actual spectator wall with x=y₀+tω. The term
r⋅∇ᵣF is −t(ω⋅∇ᵧF)/2, hence the linear cusp coefficient must vanish.
The smooth factors supplied by the local analytic decomposition are
represented by g and b. -/
theorem wall_cusp_forces_b_zero (g b : ℝ → ℝ) (w : ℝ) (hw : w ≠ 0)
    (hg : ContinuousAt g 0) (hb : ContinuousAt b 0)
    (heq : ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0),
      -t^2*g t+2*t*w*b t=0) : b 0=0 := by
  have hen : ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), -t*g t+2*w*b t=0 := by
    filter_upwards [heq,eventually_mem_nhdsWithin] with t he ht
    have ht0 : 0<t := ht
    have h : t*(-t*g t+2*w*b t)=0 := by nlinarith only [he]
    exact (mul_eq_zero.mp h).resolve_left ht0.ne'
  have hh : ContinuousAt (fun t : ℝ => -t*g t+2*w*b t) 0 :=
    (continuousAt_id.neg.mul hg).add (continuousAt_const.mul hb)
  have hl : Tendsto (fun t : ℝ => -t*g t+2*w*b t)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (-0*g 0+2*w*b 0)) :=
    hh.continuousWithinAt
  have hz : Tendsto (fun t : ℝ => -t*g t+2*w*b t) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    tendsto_const_nhds.congr' (hen.mono (fun _ ht => ht.symm))
  haveI : (nhdsWithin (0:ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have h := tendsto_nhds_unique hl hz
  have hu : 2*w*b 0=0 := by simpa using h
  exact (mul_eq_zero.mp hu).resolve_left (mul_ne_zero (by norm_num) hw)

/-- The actual pair-coincidence identity A=4B₁, after division by nonzero F,
extends along the pair-coincidence manifold to its wall point. -/
theorem wall_cusp_forces_a_zero (a b : ℝ → ℝ) (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (hb0 : b 0=0)
    (h : ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), a t=4*b t) : a 0=0 := by
  have ha' : Tendsto a (nhdsWithin (0:ℝ) (Ioi 0)) (𝓝 (a 0)) := ha.continuousWithinAt
  have hb' : Tendsto (fun t => 4*b t) (nhdsWithin (0:ℝ) (Ioi 0)) (𝓝 (4*b 0)) :=
    (continuousAt_const.mul hb).continuousWithinAt
  have hb'' : Tendsto a (nhdsWithin (0:ℝ) (Ioi 0)) (𝓝 (4*b 0)) :=
    hb'.congr' (h.mono (fun _ ht => ht.symm))
  haveI : (nhdsWithin (0:ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  simpa [hb0] using tendsto_nhds_unique ha' hb''

/-- Exact product estimate after u=F(a+|r|b), with wall and analytic
coefficients all zero at the selected isolated pair coalescence. -/
theorem wall_actual_quadratic (F a b r t CF CA CB CR : ℝ)
    (ht : 0≤t) (ht1 : t≤1) (hCF : 0≤CF) (hCA : 0≤CA) (hCB : 0≤CB) (hCR : 0≤CR)
    (hF : |F|≤CF*t) (ha : |a|≤CA*t) (hb : |b|≤CB*t) (hr : |r|≤CR*t) :
    |F * (a + |r| * b)|≤CF*(CA+CR*CB)*t^2 := by
  have hterm : |r| * |b|≤CR*CB*t^2 := by
    calc
      _ ≤ (CR*t)*(CB*t) := mul_le_mul hr hb (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hst : CR*CB*t^2≤CR*CB*t := by
    have ht2 : t^2≤t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
    exact mul_le_mul_of_nonneg_left ht2 (by positivity)
  have hs : |a + |r| * b|≤(CA+CR*CB)*t := by
    calc
      _ ≤ |a| + abs (|r| * b) := abs_add_le ..
      _ = |a| + |r| * |b| := by rw [abs_mul,abs_abs]
      _ ≤ _ := by linarith
  rw [abs_mul]
  calc
    _ ≤ (CF*t)*((CA+CR*CB)*t) := mul_le_mul hF hs (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The actual Hopf comparison function along X₀+t n. -/
def hopfWall (a lam t : ℝ) : ℝ := Real.exp (-lam*(a-t)^2)-Real.exp (-lam*a^2)

theorem hopf_wall_derivative (a lam : ℝ) :
    HasDerivAt (hopfWall a lam) (2*lam*a*Real.exp (-lam*a^2)) 0 := by
  unfold hopfWall
  have h := (((hasDerivAt_const (0:ℝ) a).sub (hasDerivAt_id (0:ℝ))).pow 2).const_mul (-lam)
  convert h.exp.sub_const (Real.exp (-lam*a^2)) using 1
  simp
  <;> ring

/-- The exact linear Hopf barrier contradicts the quadratic cusp order,
for any positive comparison constant and ball radius. -/
theorem actual_hopf_cusp_contradiction (v : ℝ → ℝ) (a lam ε C : ℝ)
    (ha : 0<a) (hlam : 0<lam) (hε : 0<ε) (hC : 0≤C)
    (hv0 : v 0=0)
    (h : ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), ε*hopfWall a lam t≤v t ∧ |v t|≤C*t^2) :
    False := by
  let W := hopfWall a lam
  have hW0 : W 0=0 := by simp [W,hopfWall]
  have hd := hopf_wall_derivative a lam
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp hd.hasDerivWithinAt
  have hq : Tendsto (fun t : ℝ => W t/t) (nhdsWithin 0 (Ioi 0))
      (𝓝 (2*lam*a*Real.exp (-lam*a^2))) := by
    change Tendsto (slope W 0) (nhdsWithin 0 (Ioi 0)) _ at hs
    have heq : slope W 0 = fun t => W t/t := by
      ext t
      rw [slope_def_field,hW0,sub_zero,sub_zero]
    rw [heq] at hs
    exact hs
  have hq2 := hq.const_mul ε
  have ht : Tendsto (fun t : ℝ => C*t) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have htemp : Tendsto (fun t : ℝ => C*t) (nhdsWithin 0 (Ioi 0)) (𝓝 (C*0)) :=
      (continuousAt_const.mul continuousAt_id : ContinuousAt (fun t : ℝ => C*t) 0).continuousWithinAt
    simpa using htemp
  have hle : ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), ε*(W t/t)≤C*t := by
    filter_upwards [h,eventually_mem_nhdsWithin] with t hh hti
    have htp : 0<t := hti
    have h' := le_trans hh.1 (le_trans (le_abs_self _) hh.2)
    have h'' : (ε*W t)/t≤C*t := (div_le_iff₀ htp).mpr (by simpa [W,pow_two,mul_assoc] using h')
    simpa [mul_div_assoc] using h''
  haveI : (nhdsWithin (0:ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hlim := le_of_tendsto_of_tendsto hq2 ht hle
  have hpos : 0<ε*(2*lam*a*Real.exp (-lam*a^2)) := by positivity
  linarith

#print axioms LithiumCoulomb.wall_cusp_forces_b_zero
#print axioms LithiumCoulomb.wall_cusp_forces_a_zero
#print axioms LithiumCoulomb.wall_actual_quadratic
#print axioms LithiumCoulomb.hopf_wall_derivative
#print axioms LithiumCoulomb.actual_hopf_cusp_contradiction
end LithiumCoulomb
