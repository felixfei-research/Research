import MZResidueSemigroup
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set Filter MeasureTheory
open scoped Topology
namespace MZResidue
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def InGeneratorGraph (U : ℝ → H →L[ℂ] H) (x y : H) : Prop :=
  HasDerivWithinAt (fun t => U t x) y (Ici 0) 0

theorem actual_laplace_generator_pair (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (z : ℂ) (hz : 0<z.re) (v : H) :
    InGeneratorGraph U (semigroupLaplace U z v) (z • semigroupLaplace U z v-v) := by
  let u := semigroupLaplace U z v
  let F := fun t : ℝ => Complex.exp (-z*(t:ℂ)) • U t v
  let W := fun t => u-∫ s in (0:ℝ)..t,F s
  have hFc : ContinuousOn F (Ici 0) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.smul (hU v)
  have hF0 : F 0=v := by simp [F,h0]
  have hW0 : W 0=u := by simp [W]
  have h := intervalIntegral.integral_hasDerivWithinAt_right
    (a := (0:ℝ)) (b := 0) (s := Ici (0:ℝ)) (t := Ioi 0)
    (by simp)
    (⟨Ioi 0,self_mem_nhdsWithin,(hFc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩)
    ((hFc 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self)
  have hW : HasDerivWithinAt W (-v) (Ici 0) 0 := by
    have hd := h.const_sub u
    simpa only [W,hF0] using hd
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (z*(t:ℂ))) z 0 := by
    simpa using (((hasDerivAt_id (0:ℂ)).const_mul z).comp_ofReal).cexp
  have H := hd.hasDerivWithinAt.smul hW
  simp only [hW0,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_smul] at H
  change HasDerivWithinAt (fun t => U t u) (z • u-v) (Ici 0) 0
  rw [sub_eq_add_neg,add_comm]
  refine H.congr (fun t ht => ?_) ?_
  · have he : W t = Complex.exp (-z*(t:ℂ)) • U t u :=
      (semigroupLaplace_tail U hU hc hu z hz v t ht).symm
    change U t u = Complex.exp (z*(t:ℂ)) • W t
    rw [he,smul_smul,← Complex.exp_add, show z*(t:ℂ)+ -z*(t:ℂ)=0 by ring,Complex.exp_zero,one_smul]
  · simp [h0,hW0]

omit [CompleteSpace H] in
theorem generatorGraph_dissipative (U : ℝ → H →L[ℂ] H)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (h0 : ∀ v,U 0 v=v) {x y : H}
    (hy : InGeneratorGraph U x y) : (inner ℂ x y).re≤0 := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  have h := HasDerivWithinAt.norm_sq hy
  simp only [h0,real_inner_eq_re_inner ℂ] at h
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_diff_left] at h
  have hn : 2*(inner ℂ x y).re≤0 := by
    apply le_of_tendsto_of_tendsto h tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0<t := ht
    have hp := pow_le_pow_left₀ (norm_nonneg _) (hc t ht'.le x) 2
    simpa only [slope,vsub_eq_sub,smul_eq_mul,sub_zero,h0] using
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht'.le) (sub_nonpos.mpr hp)
  linarith

theorem actual_laplace_recovers_generator_pair (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (z : ℂ) (hz : 0<z.re) {x y : H}
    (hxy : InGeneratorGraph U x y) :
    semigroupLaplace U z (z • x-y) = x := by
  let u := semigroupLaplace U z (z • x-y)
  have hy := actual_laplace_generator_pair U hU hc hu h0 z hz (z • x-y)
  have hd : InGeneratorGraph U (u-x) (z • (u-x)) := by
    unfold InGeneratorGraph at *
    convert hy.sub hxy using 1
    · ext t; exact map_sub (U t) u x
    · change z • (u-x)= (z • u-(z • x-y))-y
      rw [smul_sub]
      abel
  have h := generatorGraph_dissipative U hc h0 hd
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K] at h
  have he : (z * (‖u-x‖:ℂ)^2).re=z.re*‖u-x‖^2 := by simp [pow_two,Complex.mul_re]
  change (z * (‖u-x‖:ℂ)^2).re ≤ 0 at h
  rw [he] at h
  have ho : ‖u-x‖=0 := by
    by_contra hn
    exact (not_lt_of_ge h) (mul_pos hz (sq_pos_of_ne_zero hn))
  exact sub_eq_zero.mp (norm_eq_zero.mp ho)

#print axioms actual_laplace_generator_pair
#print axioms actual_laplace_recovers_generator_pair
end MZResidue
