import ChasmanRadialScalarTestAlgebra

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1000000

def plateActualGroundMode (d:ℕ)(z:ℝ):ℝ→ℝ:=actualBesselMode ((d:ℝ)/2) z 1
def plateGroundWeight (d:ℕ)(z r:ℝ):ℝ:=plateSLWeight d r*(plateActualGroundMode d z r)^2

lemma plate_ground_weight_smooth (d:ℕ)(z:ℝ):
    ContDiffOn ℝ plateSmoothOrder (plateGroundWeight d z) (Ioi 0):=by
  unfold plateGroundWeight plateSLWeight plateActualGroundMode
  exact (contDiff_id.pow _).contDiffOn.mul
    ((plate_actual_bessel_mode_smooth_on_positive (by positivity:0≤(d:ℝ)/2) z 1).1.pow 2)

lemma plate_ground_weight_measurable (d:ℕ)(z:ℝ):Measurable (plateGroundWeight d z):=by
  have hG:Continuous (plateActualGroundMode d z):=by
    apply Differentiable.continuous (𝕜:=ℝ)
    intro r
    exact (actual_mode_derivatives (by positivity:0≤(d:ℝ)/2) z 1 r).1.differentiableAt
  unfold plateGroundWeight plateSLWeight
  exact (continuous_id.pow _).measurable.mul (hG.measurable.pow_const _)

lemma plate_ground_weight_pos {d:ℕ}{z r:ℝ}(hr:0<r)(hG:0<plateActualGroundMode d z r):
    0<plateGroundWeight d z r:=mul_pos (plate_radial_weight_positive hr) (sq_pos_of_pos hG)

lemma plate_sl_weight_deriv {d:ℕ}(hd:2≤d){r:ℝ}(hr:0<r):
    deriv (plateSLWeight d) r=((d:ℝ)-1)*plateSLWeight d r/r:=by
  unfold plateSLWeight
  have E:=((hasDerivAt_id r).pow (d-1)).deriv
  change deriv (fun x:ℝ=>x^(d-1)) r=_
  change deriv (fun x:ℝ=>x^(d-1)) r= ((d-1:ℕ):ℝ)*r^(d-1-1)*1 at E
  rw [E]
  have Hd:1≤d:=by omega
  have Hn:(d-1-1)+1=d-1:=by omega
  have Hcast:((d-1:ℕ):ℝ)=(d:ℝ)-1:=by rw [Nat.cast_sub Hd];norm_num
  rw [Hcast]
  have T:r^(d-1)=r^(d-1-1)*r:=by nth_rw 1 [←Hn];rw [pow_succ]
  rw [T]
  field_simp [hr.ne']
  <;> ring

lemma plate_ground_mode_hasDeriv {d:ℕ}(z r:ℝ):
    HasDerivAt (plateActualGroundMode d z) (actualBesselModeD ((d:ℝ)/2) z 1 r) r:=
  (actual_mode_derivatives (by positivity:0≤(d:ℝ)/2) z 1 r).1

lemma plate_ground_weight_deriv {d:ℕ}(hd:2≤d){z r:ℝ}(hr:0<r):
    deriv (plateGroundWeight d z) r=
      (((d:ℝ)-1)*plateSLWeight d r/r)*(plateActualGroundMode d z r)^2+
      2*plateSLWeight d r*plateActualGroundMode d z r*deriv (plateActualGroundMode d z) r:=by
  have hP:HasDerivAt (plateSLWeight d) (((d:ℝ)-1)*plateSLWeight d r/r) r:=by
    rw [←plate_sl_weight_deriv hd hr]
    exact (differentiableAt_id.pow _).hasDerivAt
  have hG:=plate_ground_mode_hasDeriv (d:=d) z r
  have E:deriv (plateActualGroundMode d z) r=actualBesselModeD ((d:ℝ)/2) z 1 r:=hG.deriv
  unfold plateGroundWeight
  have E':deriv (fun r=>plateSLWeight d r*(plateActualGroundMode d z r)^2) r=
    (((d:ℝ)-1)*plateSLWeight d r/r)*(plateActualGroundMode d z r)^2+
      plateSLWeight d r*(2*(plateActualGroundMode d z r)^(2-1)*
        actualBesselModeD ((d:ℝ)/2) z 1 r):=(hP.mul (hG.pow 2)).deriv
  rw [E',E]
  ring

/-- Pointwise exact ground-solution transform of the full radial
Helmholtz operator for the literal normalized regular Bessel solution.
No weak solution is differentiated. -/
theorem plate_actual_ground_transform_pointwise {d:ℕ}(hd:2≤d){z r:ℝ}(hr:0<r)
    (hg0:plateActualGroundMode d z r≠0)(T:PlateScalarTest)(ρ:ℝ→ℝ):
    plateSLWeight d r*(ρ r*plateAnnularOperator d (fun x=>plateActualGroundMode d z x*T.f x) r)-
      z*(plateSLWeight d r*(ρ r*(plateActualGroundMode d z r*T.f r)))=
      (ρ r/plateActualGroundMode d z r)*deriv (fun x=>plateGroundWeight d z x*deriv T.f x) r:=by
  let g:=plateActualGroundMode d z
  let q:=actualBesselModeD ((d:ℝ)/2) z 1
  have hG:∀x,HasDerivAt g (q x) x:=fun x=>plate_ground_mode_hasDeriv z x
  have hQ:HasDerivAt q (actualBesselModeDD ((d:ℝ)/2) z 1 r) r:=
    (actual_mode_derivatives (by positivity:0≤(d:ℝ)/2) z 1 r).2
  have hT:∀x,HasDerivAt T.f (deriv T.f x) x:=fun x=>((T.smooth.differentiable plate_smooth_order_one) x).hasDerivAt
  have hT':HasDerivAt (deriv T.f) (deriv (deriv T.f) r) r:=
    (((plate_smooth_deriv T.smooth).differentiable plate_smooth_order_one) r).hasDerivAt
  have E1:deriv (fun x=>g x*T.f x)=(fun x=>q x*T.f x+g x*deriv T.f x):=
    funext (fun x=>((hG x).mul (hT x)).deriv)
  have E2:deriv (deriv (fun x=>g x*T.f x)) r=
    actualBesselModeDD ((d:ℝ)/2) z 1 r*T.f r+q r*deriv T.f r+
      (q r*deriv T.f r+g r*deriv (deriv T.f) r):=by
    rw [E1]
    exact ((hQ.mul (hT r)).add ((hG r).mul hT')).deriv
  have hA:HasDerivAt (plateGroundWeight d z) (deriv (plateGroundWeight d z) r) r:=
    (((plate_ground_weight_smooth d z).contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt plate_smooth_order_one).hasDerivAt
  have E3:deriv (fun x=>plateGroundWeight d z x*deriv T.f x) r=
    deriv (plateGroundWeight d z) r*deriv T.f r+plateGroundWeight d z r*deriv (deriv T.f) r:=
    (hA.mul hT').deriv
  have hO:=plate_actual_bessel_mode_sl_equation (d:=d) (z:=z) hr
  unfold plateAnnularOperator at hO ⊢
  change deriv (deriv g) r+((d:ℝ)-1)*(deriv g r/r-g r/r^2)=z*g r at hO
  have EQ:deriv g=q:=funext (fun x=>(hG x).deriv)
  rw [EQ,hQ.deriv] at hO
  change plateSLWeight d r*(ρ r*(deriv (deriv (fun x=>g x*T.f x)) r+
    ((d:ℝ)-1)*(deriv (fun x=>g x*T.f x) r/r-(g r*T.f r)/r^2)))-
    z*(plateSLWeight d r*(ρ r*(g r*T.f r)))=(ρ r/g r)*_
  rw [E1] at *
  -- E2 was established before expanding E1; rewrite its left side consistently.
  rw [E2] <;> try rfl
  rw [E3,plate_ground_weight_deriv hd hr]
  change _=(ρ r/g r)*(((((d:ℝ)-1)*plateSLWeight d r/r)*(g r)^2+
      2*plateSLWeight d r*g r*deriv g r)*deriv T.f r+
      plateSLWeight d r*(g r)^2*deriv (deriv T.f) r)
  rw [EQ]
  have H:actualBesselModeDD ((d:ℝ)/2) z 1 r=z*g r-((d:ℝ)-1)*(q r/r-g r/r^2):=by linarith only [hO]
  rw [H]
  field_simp [hr.ne',show g r≠0 from hg0]
  <;> ring

/-- For a measurable radial factor of the true weak ball eigenfunction,
the ground-solution quotient annihilates the divergence of every
compact test flux. This is the actual weak reduction of order. -/
theorem plate_actual_ground_transform_weak {d:ℕ}(hd:2≤d){z:ℝ}{ρ:ℝ→ℝ}
    (hPos:∀r:ℝ,0 < r → r ≤ 1 → 0 < plateActualGroundMode d z r)
    (hEq:∀h:ℝ→ℝ,ContDiff ℝ plateSmoothOrder h→tsupport h⊆Ioo (0:ℝ) 1→
      IntegrableOn (fun r=>plateSLWeight d r*(ρ r*h r)) (Ioc (0:ℝ) 1) volume ∧
      IntegrableOn (fun r=>plateSLWeight d r*(ρ r*plateAnnularOperator d h r)) (Ioc (0:ℝ) 1) volume ∧
      (∫r in Ioc (0:ℝ) 1,plateSLWeight d r*(ρ r*plateAnnularOperator d h r))=
        z*(∫r in Ioc (0:ℝ) 1,plateSLWeight d r*(ρ r*h r)))
    (T:PlateScalarTest):
    (∫r in Ioc (0:ℝ) 1,(ρ r/plateActualGroundMode d z r)*deriv (fun x=>plateGroundWeight d z x*deriv T.f x) r)=0:=by
  let g:=plateActualGroundMode d z
  have hG:ContDiffOn ℝ plateSmoothOrder g (Ioo 0 1):=
    (plate_actual_bessel_mode_smooth_on_positive (by positivity:0≤(d:ℝ)/2) z 1).1.mono (fun _ hx=>hx.1)
  let H:=T.mulLocal g hG
  obtain ⟨I,J,E⟩:=hEq H.f H.smooth H.inside
  have EQ:(fun r=>(ρ r/g r)*deriv (fun x=>plateGroundWeight d z x*deriv T.f x) r)=ᵐ[
      volume.restrict (Ioc (0:ℝ) 1)]
      (fun r=>plateSLWeight d r*(ρ r*plateAnnularOperator d H.f r)-
        z*(plateSLWeight d r*(ρ r*H.f r))) :=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (plate_actual_ground_transform_pointwise hd hr.1 ((hPos r hr.1 hr.2).ne') T ρ).symm
  rw [integral_congr_ae EQ,integral_sub J (I.const_mul z),integral_const_mul,E];ring

#print axioms plate_ground_weight_deriv
#print axioms plate_actual_ground_transform_pointwise
#print axioms plate_actual_ground_transform_weak
end
end ChasmanFreePlate
