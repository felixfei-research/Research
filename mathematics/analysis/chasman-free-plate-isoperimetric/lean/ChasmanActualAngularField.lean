import ChasmanFirstLowAngularOrthogonal

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

def plateAngularField {d:ℕ}(G:Fin d→(Fin d→ℝ)→ℝ)(i j:Fin d)(x:Fin d→ℝ):ℝ:=
  x i*G j x-x j*G i x

def plateAngularPoint {d:ℕ}(G:Fin d→(Fin d→ℝ)→ℝ)(x:Fin d→ℝ):ℝ:=
  (1/2:ℝ)*(∑i,∑j,plateAngularField G i j x^2)

def plateAngularEnergy {d:ℕ}(G:Fin d→(Fin d→ℝ)→ℝ):ℝ:=
  ∫x in actualOriginBall d,plateAngularPoint G x

lemma plate_ball_coord_mul_memLp {d:ℕ}(i:Fin d){f:(Fin d→ℝ)→ℝ}
    (hf:MemLp f 2 (volume.restrict (actualOriginBall d))):
    MemLp (fun x=>x i*f x) 2 (volume.restrict (actualOriginBall d)):=by
  apply hf.norm.mono' ((continuous_apply i).measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (actual_originBall_measurable d)] with x hx
  have hr:actualRadius x<1:=by rwa [actual_originBall_eq_radiusBall] at hx
  have H:‖x i‖≤1:=(norm_le_pi_norm x i).trans ((actual_radius_dominates_norm x).trans hr.le)
  change ‖x i*f x‖≤‖f x‖
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right H (norm_nonneg (f x))

lemma plate_angular_field_memLp {d:ℕ}
    {G:Fin d→(Fin d→ℝ)→ℝ}(hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d)))(i j:Fin d):
    MemLp (plateAngularField G i j) 2 (volume.restrict (actualOriginBall d)):=
  (plate_ball_coord_mul_memLp i (hG j)).sub (plate_ball_coord_mul_memLp j (hG i))

/-- Literal Lagrange identity for the entire antisymmetric array of
weak angular derivatives (using half the ordered-pair sum). -/
theorem plate_angular_point_identity {d:ℕ}(G:Fin d→(Fin d→ℝ)→ℝ)(x:Fin d→ℝ):
    plateAngularPoint G x=(actualRadius x)^2*(∑j,(G j x)^2)-(∑j,x j*G j x)^2:=by
  unfold plateAngularPoint plateAngularField
  rw [actual_radius_sq]
  simp_rw [sub_sq,mul_pow,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have EA:(∑i,∑j,x i^2*G j x^2)=(∑i,x i^2)*(∑j,G j x^2):=by
    simp_rw [←Finset.mul_sum,←Finset.sum_mul]
  have EC:(∑i,∑j,x j^2*G i x^2)=(∑i,x i^2)*(∑j,G j x^2):=by
    rw [Finset.sum_comm];exact EA
  have EB:(∑i,∑j,2*(x i*G j x)*(x j*G i x))=2*(∑j,x j*G j x)^2:=by
    have E:(∑i,∑j,2*(x i*G j x)*(x j*G i x))=∑i,∑j,2*((x i*G i x)*(x j*G j x)):=by
      exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
    rw [E]
    simp_rw [←Finset.mul_sum]
    rw [←Finset.sum_mul]
    ring
  rw [EA,EB,EC];ring

lemma plate_angular_point_nonneg {d:ℕ}(G:Fin d→(Fin d→ℝ)→ℝ)(x:Fin d→ℝ):
    0≤plateAngularPoint G x:=by unfold plateAngularPoint;positivity

lemma plate_angular_point_integrable {d:ℕ}{G:Fin d→(Fin d→ℝ)→ℝ}
    (hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d))):
    Integrable (plateAngularPoint G) (volume.restrict (actualOriginBall d)):=by
  unfold plateAngularPoint
  exact (integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>(plate_angular_field_memLp hG i j).integrable_sq))).const_mul _

lemma plate_angular_energy_expand {d:ℕ}{G:Fin d→(Fin d→ℝ)→ℝ}
    (hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d))):
    plateAngularEnergy G=(1/2:ℝ)*(∑i,∑j,∫x in actualOriginBall d,plateAngularField G i j x^2):=by
  unfold plateAngularEnergy plateAngularPoint
  rw [integral_const_mul,integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>(plate_angular_field_memLp hG i j).integrable_sq))]
  congr 1
  exact Finset.sum_congr rfl (fun i _=>integral_finset_sum _ (fun j _=>(plate_angular_field_memLp hG i j).integrable_sq))

/-- On the true open unit ball, positive angular energy has strictly
smaller energy than the entire actual weak gradient. This strictness
also treats d=2, without assuming a radial/angular decomposition. -/
theorem plate_angular_energy_strict_lt_gradient {d:ℕ}{G:Fin d→(Fin d→ℝ)→ℝ}
    (hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d)))
    (hpos:0<plateAngularEnergy G):
    plateAngularEnergy G<∑j,∫x in actualOriginBall d,(G j x)^2:=by
  let μ:=volume.restrict (actualOriginBall d)
  let S(x:Fin d→ℝ):ℝ:=∑j,(G j x)^2
  let A:=plateAngularPoint G
  have hS:Integrable S μ:=integrable_finset_sum _ (fun j _=>(hG j).integrable_sq)
  have hA:Integrable A μ:=plate_angular_point_integrable hG
  have NN(x:Fin d→ℝ):0≤S x:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hBound:∀ᵐx ∂μ,A x≤S x:=by
    filter_upwards [ae_restrict_mem (actual_originBall_measurable d)] with x hx
    have hr:actualRadius x<1:=by rwa [actual_originBall_eq_radiusBall] at hx
    have E:=plate_angular_point_identity G x
    change A x=(actualRadius x)^2*S x-(∑j,x j*G j x)^2 at E
    have HH:(actualRadius x)^2≤1:=by nlinarith [actual_radius_nonneg x]
    linarith only [E,mul_le_mul_of_nonneg_right HH (NN x),sq_nonneg (∑j,x j*G j x)]
  have hle:=integral_mono_ae hA hS hBound
  have hIntS:(∫x,S x ∂μ)=∑j,∫x in actualOriginBall d,(G j x)^2:=
    integral_finset_sum _ (fun j _=>(hG j).integrable_sq)
  change (∫x,A x ∂μ)<_
  rw [←hIntS]
  apply lt_of_le_of_ne hle
  intro hEq
  have hZ:(∫x,S x-A x ∂μ)=0:=by rw [integral_sub hS hA];linarith only [hEq]
  have hAE:∀ᵐx ∂μ,S x-A x=0:=(integral_eq_zero_iff_of_nonneg_ae (hBound.mono (fun _ hx=>sub_nonneg.mpr hx)) (hS.sub hA)).1 hZ
  have hAS:∀ᵐx ∂μ,A x=0:=by
    filter_upwards [hAE,ae_restrict_mem (actual_originBall_measurable d)] with x hx hB
    have hr:actualRadius x<1:=by rwa [actual_originBall_eq_radiusBall] at hB
    have HE:=plate_angular_point_identity G x
    change A x=(actualRadius x)^2*S x-(∑j,x j*G j x)^2 at HE
    have hlt:0<1-(actualRadius x)^2:=by nlinarith [actual_radius_nonneg x]
    have HSN:S x=0:=by
      by_contra hne
      have hs:0<S x:=lt_of_le_of_ne (NN x) (Ne.symm hne)
      have hP:=mul_pos hlt hs
      nlinarith only [hP,HE,hx,sq_nonneg (∑j,x j*G j x)]
    linarith
  have HZ:(∫x,A x ∂μ)=0:= (integral_congr_ae hAS).trans (integral_zero _ _)
  exact hpos.ne' HZ

#print axioms plate_angular_field_memLp
#print axioms plate_angular_point_identity
#print axioms plate_angular_energy_strict_lt_gradient
end
end ChasmanFreePlate
