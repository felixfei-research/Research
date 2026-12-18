import CircleClosed

open Real Set Function MeasureTheory
open scoped ContDiff
noncomputable section
namespace VirasoroCircleLift

def extSpeed (U V : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  U p * spacePartial V p - V p * spacePartial U p

def extAngle (U V : ℝ × ℝ → ℝ) (a : ℝ) (p : ℝ × ℝ) :=
  liftedAngle (fun t => U (t,0)) (fun t => V (t,0)) a p.1 +
    ∫ x in (0:ℝ)..p.2, extSpeed U V (p.1,x)

theorem extAngle_smooth {U V : ℝ × ℝ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hV : ContDiff ℝ ∞ V) (a : ℝ) : ContDiff ℝ ∞ (extAngle U V a) := by
  have hx : ContDiff ℝ ∞ (fun t => U (t,0)) :=
    hU.comp (contDiff_id.prodMk contDiff_const)
  have hy : ContDiff ℝ ∞ (fun t => V (t,0)) :=
    hV.comp (contDiff_id.prodMk contDiff_const)
  have hd : ContDiff ℝ ∞ (angularSpeed (fun t => U (t,0)) (fun t => V (t,0))) :=
    (hx.mul (contDiff_infty_iff_deriv.mp hy).2).sub
      (hy.mul (contDiff_infty_iff_deriv.mp hx).2)
  have HH := (variableIntegral_smooth (hd.comp contDiff_snd)).comp
    (contDiff_const.prodMk (contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ)) : ContDiff ℝ ∞ (fun t : ℝ => ((0:ℝ),t)))
  have hS : ContDiff ℝ ∞ (extSpeed U V) :=
    (hU.mul (spacePartial_smooth hV)).sub (hV.mul (spacePartial_smooth hU))
  exact ((contDiff_const.add HH).comp contDiff_fst).add (variableIntegral_smooth hS)

theorem extAngle_section {U V : ℝ × ℝ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hV : ContDiff ℝ ∞ V) (a t x : ℝ) :
    extAngle U V a (t,x) = liftedAngle (fun y => U (t,y)) (fun y => V (t,y))
      (liftedAngle (fun t => U (t,0)) (fun t => V (t,0)) a t) x := by
  unfold extAngle liftedAngle
  simp only [extSpeed, angularSpeed,(spacePartial_hasDerivAt hU t _).deriv,
    (spacePartial_hasDerivAt hV t _).deriv]

/-- Globally smooth real and imaginary extensions of a genuine closed leg
suffice: no circle-valued or diffeomorphic extension beyond the leg is used. -/
theorem actual_circle_closed_leg_angle_extension
    {f : ℝ → Circle → Circle} {U V : ℝ × ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (hUF : ∀ t ∈ Icc 0 T, ∀ x, U (t,x) = sphereRe f (t,x))
    (hVF : ∀ t ∈ Icc 0 T, ∀ x, V (t,x) = sphereIm f (t,x)) :
    ∃ a : ℝ × ℝ → ℝ, ContDiff ℝ ∞ a ∧
      (∀ t ∈ Icc 0 T, ∀ x, Circle.exp (a (t,x)) = f t (Circle.exp x)) ∧
      ∀ t x, HasDerivAt (fun y => a (t,y)) (extSpeed U V (t,x)) x := by
  let α := Complex.arg (f 0 (Circle.exp 0) : ℂ)
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hn (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : U (t,x)^2 + V (t,x)^2 = 1 := by
    rw [hUF t ht, hVF t ht]
    exact sphere_half_norm _ _
  have hc : cos α = U (0,0) := by
    rw [hUF 0 h0,← cos_circle_exp,Circle.exp_arg]; rfl
  have hs : sin α = V (0,0) := by
    rw [hVF 0 h0,← sin_circle_exp,Circle.exp_arg]; rfl
  refine ⟨extAngle U V α,extAngle_smooth hU hV α,?_,?_⟩
  · intro t ht x
    have hbase := angle_lifts_unit_closed_leg
      (hU.comp (contDiff_id.prodMk contDiff_const)) (hV.comp (contDiff_id.prodMk contDiff_const))
      hT (fun t ht => hn t ht 0) α hc hs ht
    have hh := angle_lifts_unit_curve
      (hU.comp (contDiff_const.prodMk contDiff_id)) (hV.comp (contDiff_const.prodMk contDiff_id))
      (hn t ht) _ hbase.1 hbase.2 x
    simp only [Function.comp_def,id_eq] at hh
    rw [extAngle_section hU hV]
    apply Subtype.ext
    exact Complex.ext (by rw [cos_circle_exp]; exact hh.1.trans (hUF t ht x))
      (by rw [sin_circle_exp]; exact hh.2.trans (hVF t ht x))
  · intro t x
    have hD := liftedAngle_deriv (u := fun y => U (t,y)) (v := fun y => V (t,y)) (hU.comp (contDiff_const.prodMk contDiff_id))
      (hV.comp (contDiff_const.prodMk contDiff_id))
      (liftedAngle (fun t => U (t,0)) (fun t => V (t,0)) α t) x
    simp_rw [extAngle_section hU hV]
    simpa only [angularSpeed,extSpeed,(spacePartial_hasDerivAt hU t x).deriv,
      (spacePartial_hasDerivAt hV t x).deriv] using hD

#print axioms actual_circle_closed_leg_angle_extension
end VirasoroCircleLift
