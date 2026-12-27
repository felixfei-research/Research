import ChasmanActualAnnularRadialTest

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 800000

lemma plate_radial_pair_weight_integrable {d:ℕ}(hd:0<d){q:ℝ→ℝ}
    (hq:Measurable q)(i:Fin d)
    (hI:Integrable (plateRadialPairWeight q i) (volume.restrict (actualOriginBall d))):
    Integrable q (actualRadialBallMeasure d):=by
  let μ:=volume.restrict (actualOriginBall d)
  have hAll(j:Fin d):Integrable (plateRadialPairWeight q j) μ:=by
    have hp:=plate_ball_perm_preserving (Equiv.swap i j)
    apply (hp.integrable_comp_emb (actualCoordinatePerm (Equiv.swap i j)).measurableEmbedding).mp
    have E:(plateRadialPairWeight q j) ∘ (actualCoordinatePerm (Equiv.swap i j))=plateRadialPairWeight q i:=
      funext (plate_radial_pair_weight_perm q i j)
    rw [E];exact hI
  have hA:(fun x=>∑j,plateRadialPairWeight q j x)=ᵐ[μ] (fun x=>q (actualRadius x)):=by
    filter_upwards [plate_actual_radius_ae_positive hd] with x hx
    unfold plateRadialPairWeight
    rw [←Finset.mul_sum,actual_unit_radius_norm x hx,mul_one]
  have I:Integrable (fun x=>q (actualRadius x)) μ:=
    (integrable_finset_sum Finset.univ (fun j _=>hAll j)).congr hA
  rw [←actual_radial_measure_pushforward hd]
  exact (integrable_map_measure hq.aestronglyMeasurable actual_radius_continuous.measurable.aemeasurable).mpr I

/-- True L² radial weight of each measurable degree-one factor. The
one-coordinate angular square integrates to exactly 1/d; not just an
upper bound on the profile away from the origin. -/
theorem plate_actual_single_coordinate_radial_mass {d:ℕ}(hd:0<d)
    {U:(Fin d→ℝ)→ℝ}{ρ:ℝ→ℝ}(i:Fin d)
    (hU:MemLp U 2 (volume.restrict (actualOriginBall d)))(hρ:Measurable ρ)
    (hProfile:U=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>ρ (actualRadius x)*(x i/actualRadius x))):
    Integrable (fun r=>(ρ r)^2) (actualRadialBallMeasure d) ∧
      (d:ℝ)*(∫x in actualOriginBall d,U x^2)=
        ∫r in Ioc (0:ℝ) 1,actualRadialDensity d r*(ρ r)^2:=by
  let q(r:ℝ):ℝ:=(ρ r)^2
  have hq:Measurable q:=hρ.pow_const _
  have E:(fun x=>U x^2)=ᵐ[volume.restrict (actualOriginBall d)] plateRadialPairWeight q i:=by
    filter_upwards [hProfile] with x hx
    change U x^2=(ρ (actualRadius x))^2*(x i/actualRadius x)^2
    rw [show U x=ρ (actualRadius x)*(x i/actualRadius x) from hx]
    ring
  have hI:Integrable (plateRadialPairWeight q i) (volume.restrict (actualOriginBall d)):=hU.integrable_sq.congr E
  refine ⟨plate_radial_pair_weight_integrable hd hq i hI,?_⟩
  rw [integral_congr_ae E]
  exact plate_radial_pair_weight_integral hd hq i hI

/-- Exact pairing of two true angular profiles, with all integrability
retained even when one field is only measurable. -/
theorem plate_actual_annular_pair {d:ℕ}(hd:0<d)
    {U V:(Fin d→ℝ)→ℝ}{ρ η:ℝ→ℝ}(i:Fin d)
    (hU:MemLp U 2 (volume.restrict (actualOriginBall d)))
    (hV:MemLp V 2 (volume.restrict (actualOriginBall d)))
    (hρ:Measurable ρ)(hη:Measurable η)
    (hP:U=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>ρ (actualRadius x)*(x i/actualRadius x)))
    (hQ:V=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>η (actualRadius x)*(x i/actualRadius x))):
    Integrable (fun r=>ρ r*η r) (actualRadialBallMeasure d) ∧
      (d:ℝ)*plateBallPair U V=∫r in Ioc (0:ℝ) 1,actualRadialDensity d r*(ρ r*η r):=by
  let q(r:ℝ):ℝ:=ρ r*η r
  have hq:Measurable q:=hρ.mul hη
  have E:(fun x=>U x*V x)=ᵐ[volume.restrict (actualOriginBall d)] plateRadialPairWeight q i:=by
    filter_upwards [hP,hQ] with x hx hy
    change U x*V x=ρ (actualRadius x)*η (actualRadius x)*(x i/actualRadius x)^2
    rw [show U x=ρ (actualRadius x)*(x i/actualRadius x) from hx,
      show V x=η (actualRadius x)*(x i/actualRadius x) from hy]
    ring
  have I:Integrable (plateRadialPairWeight q i) (volume.restrict (actualOriginBall d)):=
    (hU.integrable_mul hV).congr E
  refine ⟨plate_radial_pair_weight_integrable hd hq i I,?_⟩
  unfold plateBallPair
  rw [integral_congr_ae E]
  exact plate_radial_pair_weight_integral hd hq i I

lemma plate_annular_operator_measurable {d:ℕ}{h:ℝ→ℝ}(hh:ContDiff ℝ plateSmoothOrder h):
    Measurable (plateAnnularOperator d h):=by
  unfold plateAnnularOperator
  have hd':Measurable (deriv h):=(plate_smooth_deriv hh).continuous.measurable
  have hdd:Measurable (deriv (deriv h)):=(plate_smooth_deriv (plate_smooth_deriv hh)).continuous.measurable
  exact hdd.add (measurable_const.mul ((hd'.div measurable_id).sub
    (hh.continuous.measurable.div (continuous_id.pow 2).measurable)))

/-- The actual physical weak field satisfies the classical degree-one
radial Sturm–Liouville equation in the distributional sense against all
smooth compact tests on (0,1), with the literal annular differential
operator and exact radial measure. -/
theorem plate_actual_factor_annular_distribution {d:ℕ}(hd:0<d)
    {U:(Fin d→ℝ)→ℝ}{ρ:ℝ→ℝ}(i:Fin d)
    (hU:MemLp U 2 (volume.restrict (actualOriginBall d)))(hρ:Measurable ρ)
    (hP:U=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>ρ (actualRadius x)*(x i/actualRadius x)))
    {z:ℝ}(hPDE:∀T:PlateCompactTest d,plateBallPair U T.laplace.f=z*plateBallPair U T.f)
    {h:ℝ→ℝ}(hh:ContDiff ℝ plateSmoothOrder h)(hc:tsupport h⊆Ioo (0:ℝ) 1):
    Integrable (fun r=>ρ r*h r) (actualRadialBallMeasure d) ∧
    Integrable (fun r=>ρ r*plateAnnularOperator d h r) (actualRadialBallMeasure d) ∧
    (∫r in Ioc (0:ℝ) 1,actualRadialDensity d r*(ρ r*plateAnnularOperator d h r))=
      z*(∫r in Ioc (0:ℝ) 1,actualRadialDensity d r*(ρ r*h r)):=by
  let T:=plateMakeAnnularTest hh hc i
  have hT:T.f=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>h (actualRadius x)*(x i/actualRadius x)):=
    Eventually.of_forall (fun _=>rfl)
  have hTL:T.laplace.f=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>plateAnnularOperator d h (actualRadius x)*(x i/actualRadius x)):=by
    filter_upwards [plate_actual_radius_ae_positive hd] with x hx
    exact plate_actual_annular_laplace hh hc i x hx
  obtain ⟨hI,hE⟩:=plate_actual_annular_pair hd i hU T.memLp hρ hh.continuous.measurable hP hT
  obtain ⟨hIL,hEL⟩:=plate_actual_annular_pair hd i hU T.laplace.memLp hρ (plate_annular_operator_measurable hh) hP hTL
  refine ⟨hI,hIL,?_⟩
  rw [←hE,←hEL,hPDE T]
  ring

#print axioms plate_radial_pair_weight_integrable
#print axioms plate_actual_single_coordinate_radial_mass
#print axioms plate_actual_annular_pair
#print axioms plate_actual_factor_annular_distribution
end
end ChasmanFreePlate
