import ChasmanActualSquaredRadialTest
import ChasmanActualBallPermutation

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 700000

lemma plate_ball_perm_preserving {d:ℕ}(e:Equiv.Perm (Fin d)):
    MeasurePreserving (actualCoordinatePerm e) (volume.restrict (actualOriginBall d)) (volume.restrict (actualOriginBall d)):=by
  have hp:=volume_measurePreserving_piCongrLeft (fun _ : Fin d=>ℝ) e
  have E:(actualCoordinatePerm e) ⁻¹' actualOriginBall d=actualOriginBall d:=by
    ext x
    simp [actualOriginBall,actualCenteredUnitBall,actual_radius_perm]
  have H:=hp.restrict_preimage (actual_originBall_measurable d)
  change MeasurePreserving (actualCoordinatePerm e) (volume.restrict ((actualCoordinatePerm e) ⁻¹' actualOriginBall d)) _ at H
  rwa [E] at H

def plateRadialPairWeight {d:ℕ}(q:ℝ→ℝ)(j:Fin d)(x:Fin d→ℝ):ℝ:=
    q (actualRadius x)*(actualUnit x j)^2

lemma plate_radial_pair_weight_perm {d:ℕ}(q:ℝ→ℝ)(i j:Fin d)(x:Fin d→ℝ):
    plateRadialPairWeight q j (actualCoordinatePerm (Equiv.swap i j) x)=
      plateRadialPairWeight q i x:=by
  let e:=Equiv.swap i j
  have E:plateRadialPairWeight q (e i) (actualCoordinatePerm e x)=plateRadialPairWeight q i x:=by
    unfold plateRadialPairWeight
    rw [actual_radius_perm,actual_unit_perm]
  simpa [e] using E

lemma plate_radial_pair_weight_integral {d:ℕ}(hd:0<d){q:ℝ→ℝ}
    (hq:Measurable q)(i:Fin d)
    (hI:Integrable (plateRadialPairWeight q i) (volume.restrict (actualOriginBall d))):
    (d:ℝ)*(∫x in actualOriginBall d,plateRadialPairWeight q i x)=
      ∫r in Ioc (0:ℝ) 1,actualRadialDensity d r*q r:=by
  let μ:=volume.restrict (actualOriginBall d)
  have hAll(j:Fin d):Integrable (plateRadialPairWeight q j) μ:=by
    have hp:=plate_ball_perm_preserving (Equiv.swap i j)
    apply (hp.integrable_comp_emb (actualCoordinatePerm (Equiv.swap i j)).measurableEmbedding).mp
    have E:(plateRadialPairWeight q j) ∘ (actualCoordinatePerm (Equiv.swap i j))=plateRadialPairWeight q i:=
      funext (plate_radial_pair_weight_perm q i j)
    rw [E];exact hI
  have hEq(j:Fin d):(∫x,plateRadialPairWeight q j x ∂μ)=(∫x,plateRadialPairWeight q i x ∂μ):=by
    have E:=actual_ball_integral_perm (Equiv.swap i j) (plateRadialPairWeight q j)
    simp_rw [plate_radial_pair_weight_perm q i j] at E
    exact E.symm
  have hA:(fun x=>∑j,plateRadialPairWeight q j x)=ᵐ[μ] (fun x=>q (actualRadius x)):=by
    filter_upwards [plate_actual_radius_ae_positive hd] with x hx
    unfold plateRadialPairWeight
    rw [←Finset.mul_sum,actual_unit_radius_norm x hx,mul_one]
  calc
    _ = ∑j:Fin d,∫x,plateRadialPairWeight q j x ∂μ:=by
      simp_rw [hEq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] <;> rfl
    _ = (∫x,∑j,plateRadialPairWeight q j x ∂μ):=
      (integral_finset_sum Finset.univ (fun j _=>hAll j)).symm
    _ = ∫x,q (actualRadius x) ∂μ:=integral_congr_ae hA
    _ = _ :=actual_radial_ball_integral hd q hq

/-- A true single-angular-coordinate L² field paired with a squared-radius
probe has the actual one-dimensional radial measure, not a postulated
spherical density. -/
theorem plate_actual_radial_probe_pair {d:ℕ}(hd:0<d)
    {U:(Fin d→ℝ)→ℝ}{ρ h:ℝ→ℝ}(i:Fin d)
    (hU:MemLp U 2 (volume.restrict (actualOriginBall d)))(hρ:Measurable ρ)
    (hProfile:U=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>ρ (actualRadius x)*(x i/actualRadius x)))
    (hh:ContDiff ℝ plateSmoothOrder h):
    (d:ℝ)*plateBallPair U (plateSqRadialTest h i)=
    ∫r in Ioc (0:ℝ) 1,actualRadialDensity d r*(ρ r*r*h (r^2)):=by
  let q(r:ℝ):ℝ:=ρ r*r*h (r^2)
  have hq:Measurable q:=(hρ.mul measurable_id).mul (hh.continuous.measurable.comp (continuous_id.pow 2).measurable)
  have E:(fun x=>U x*plateSqRadialTest h i x)=ᵐ[volume.restrict (actualOriginBall d)]
    plateRadialPairWeight q i:=by
    filter_upwards [hProfile,plate_actual_radius_ae_positive hd] with x hx hr
    change U x*(x i*h (actualRadius x^2))=ρ (actualRadius x)*actualRadius x*h (actualRadius x^2)*(x i/actualRadius x)^2
    rw [show U x=ρ (actualRadius x)*(x i/actualRadius x) from hx]
    field_simp [hr.ne']
  have hT:MemLp (plateSqRadialTest h i) 2 (volume.restrict (actualOriginBall d)):=
    plate_test_function_memLp ((plate_sq_radial_test_smooth hh i).of_le plate_smooth_order_one)
  have hI:Integrable (plateRadialPairWeight q i) (volume.restrict (actualOriginBall d)):=
    (hU.integrable_mul hT).congr E
  unfold plateBallPair
  rw [integral_congr_ae E]
  exact plate_radial_pair_weight_integral hd hq i hI

lemma plate_squared_radial_operator_smooth {d:ℕ}{h:ℝ→ℝ}
    (hh:ContDiff ℝ plateSmoothOrder h):ContDiff ℝ plateSmoothOrder (plateSqRadialOperator d h):=by
  unfold plateSqRadialOperator
  exact (((contDiff_const:ContDiff ℝ plateSmoothOrder (fun _:ℝ=>(4:ℝ))).mul contDiff_id).mul
    (plate_smooth_deriv (plate_smooth_deriv hh))).add (contDiff_const.mul (plate_smooth_deriv hh))

/-- The genuine separated ball distribution equation now holds on the
radial interval for every smooth compactly supported squared-radius
probe. The exact physical weight is d V_d r^(d−1), and no differentiability
of the measurable profile is assumed. -/
theorem plate_actual_factor_radial_distribution {d:ℕ}(hd:0<d)
    {U:(Fin d→ℝ)→ℝ}{ρ:ℝ→ℝ}(i:Fin d)
    (hU:MemLp U 2 (volume.restrict (actualOriginBall d)))(hρ:Measurable ρ)
    (hProfile:U=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>ρ (actualRadius x)*(x i/actualRadius x)))
    {z:ℝ}(hPDE:∀T:PlateCompactTest d,plateBallPair U T.laplace.f=z*plateBallPair U T.f)
    {h:ℝ→ℝ}(hh:ContDiff ℝ plateSmoothOrder h)(hc:tsupport h⊆Ioo (0:ℝ) 1)(hS:HasCompactSupport h):
    (∫r in Ioc (0:ℝ) 1,actualRadialDensity d r*(ρ r*r*plateSqRadialOperator d h (r^2)))=
      z*(∫r in Ioc (0:ℝ) 1,actualRadialDensity d r*(ρ r*r*h (r^2))):=by
  let T:=plateMakeSquaredRadialTest hh hc hS i
  have E:=hPDE T
  change plateBallPair U (plateLaplace (plateSqRadialTest h i))=z*plateBallPair U (plateSqRadialTest h i) at E
  rw [plate_actual_squared_radial_laplace hh] at E
  rw [←plate_actual_radial_probe_pair hd i hU hρ hProfile (plate_squared_radial_operator_smooth (d:=d) hh),
      ←plate_actual_radial_probe_pair hd i hU hρ hProfile hh,E]
  ring

#print axioms plate_radial_pair_weight_integral
#print axioms plate_actual_radial_probe_pair
#print axioms plate_actual_factor_radial_distribution
end
end ChasmanFreePlate
