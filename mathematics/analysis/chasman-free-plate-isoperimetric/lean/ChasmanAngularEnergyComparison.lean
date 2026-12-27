import ChasmanAngularDegreeGroups

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure MvPolynomial
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

lemma plate_ball_pair_young {d:ℕ}{a b:(Fin d→ℝ)→ℝ}
    (ha:MemLp a 2 (volume.restrict (actualOriginBall d)))
    (hb:MemLp b 2 (volume.restrict (actualOriginBall d))):
    2*plateBallPair a b≤(∫x in actualOriginBall d,a x^2)+(∫x in actualOriginBall d,b x^2):=by
  have E:=plate_ball_mass_affine ha hb (-1)
  have H:0≤∫x in actualOriginBall d,(a x+(-1)*b x)^2:=integral_nonneg (fun _=>sq_nonneg _)
  linarith only [E,H]

/-- Nonnegative squared angular fields give the exact real weak angular
energy comparison with every smooth cutoff-polynomial probe. -/
theorem plate_angular_young_probe {d:ℕ}(n:ℕ)
    {G:Fin d→(Fin d→ℝ)→ℝ}(hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d)))
    (q:PlatePoly d):
    2*plateWeakAngularPair n G q≤plateAngularEnergy G+plateProbeAngularPair n q q:=by
  let H:=plateProbeGrad n q
  have hH:∀j,MemLp (H j) 2 (volume.restrict (actualOriginBall d)):=plate_probe_grad_memLp n q
  have E(i j:Fin d):
      2*plateBallPair (plateAngularField G i j) (plateAngularProbe n (platePolyRot q i j))≤
      (∫x in actualOriginBall d,plateAngularField G i j x^2)+
      (∫x in actualOriginBall d,plateAngularField H i j x^2):=by
    rw [←plate_probe_grad_angular]
    exact plate_ball_pair_young (plate_angular_field_memLp hG i j) (plate_angular_field_memLp hH i j)
  have S:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>Finset.sum_le_sum (s:=Finset.univ) (fun j _=>E i j))
  simp_rw [←Finset.mul_sum,Finset.sum_add_distrib] at S
  rw [plate_probe_angular_pair_self,plate_angular_energy_expand hG,plate_angular_energy_expand hH]
  unfold plateWeakAngularPair
  linarith only [S]

def plateHighScale (d l:ℕ):ℝ:=if 2≤l then 2*(d:ℝ)/plateAngularEigenvalue d l else 0
def plateHighIndicator (l:ℕ):ℝ:=if 2≤l then 1 else 0

lemma plate_high_scale_mul_eigen (d l:ℕ)(hd:2≤d):
    plateHighScale d l*(-2*plateAngularEigenvalue d l)= -4*(d:ℝ)*plateHighIndicator l:=by
  unfold plateHighScale plateHighIndicator
  by_cases h:2≤l
  · rw [if_pos h,if_pos h]
    have H:=plate_angular_high_eigenvalue hd h
    have hD:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
    have hp:0<plateAngularEigenvalue d l:=by linarith
    field_simp [hp.ne'] <;> norm_num
  · simp [h]

lemma plate_high_scale_product_le_one (d l:ℕ)(hd:2≤d):
    plateHighScale d l*plateHighIndicator l≤1:=by
  unfold plateHighScale plateHighIndicator
  by_cases h:2≤l
  · rw [if_pos h,if_pos h,mul_one]
    have H:=plate_angular_high_eigenvalue hd h
    have hD:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
    exact (div_le_one (show 0<plateAngularEigenvalue d l from by linarith)).mpr H
  · simp [h]

/-- Lower bound on the genuine angular energy of any first minimizer
whose P1 mass vanishes, tested against every ACTUAL smooth cutoff
polynomial. The proof uses exact finite degree decomposition and
nonnegative squared weak angular fields, not an assumed gap. -/
theorem plate_first_angular_gap_probe {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:PlateBallNormalizedTrial d)(hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ)
    (hF:Measurable T.F)(hG:∀j,Measurable (T.G j))(hH:∀j k,Measurable (T.H j k))
    (hP:(∫x in actualOriginBall d,(plateHaarAvgF (plateTraceWeight d) T.F x)^2)=0)
    (n:ℕ)(p:PlatePoly d):
    2*(d:ℝ)*(1-(∫x in actualOriginBall d,(T.F x-plateAngularProbe n p x)^2))≤plateAngularEnergy T.G:=by
  obtain ⟨L,hL⟩:=plate_poly_harmonic_decomposition (by omega:0<d) p
  obtain ⟨N,hN⟩:=plate_list_degree_bounded L
  let s:=Finset.range N
  let P:=plateDegreeGroup L
  let a:=plateHighScale d
  let b:=plateHighIndicator
  let high:PlatePoly d:=∑l∈s,C (b l)*P l
  let q:PlatePoly d:=∑l∈s,C (a l)*P l
  have hSum:(∑l∈s,P l)=p:=(plate_degree_groups_sum L N hN).trans hL
  have hOrth:∀i∈s,∀j∈s,i≠j→plateProbePolyPair n (P i) (P j)=0:=
    fun i _ j _=>plate_degree_group_orthogonal hd n L i j
  have hCq:platePolyCasimir q=C (-4*(d:ℝ))*high:=by
    unfold q high
    rw [plate_poly_casimir_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [plate_poly_casimir_scalar,plate_degree_group_eigen]
    have E:C (a l)*(-C (2*plateAngularEigenvalue d l)*P l)=
      C (a l*(-2*plateAngularEigenvalue d l))*P l:=by simp only [map_mul,map_neg];ring
    rw [E,plate_high_scale_mul_eigen d l hd]
    rw [map_mul];ring
  have hFhigh:plateProbePair n T.F high=plateProbePair n T.F p:=by
    unfold high
    rw [←hSum,plate_probe_pair_sum n T.weak.1,plate_probe_pair_sum n T.weak.1]
    apply Finset.sum_congr rfl
    intro l hl
    rw [plate_probe_pair_scalar]
    by_cases h:2≤l
    · simp [b,plateHighIndicator,h]
    · have E:=plate_first_degree_group_low_zero hd hτ hσ hσ' T hMin hF hG hH hP n L l (by omega)
      change plateProbePair n T.F (P l)=0 at E
      rw [E,mul_zero]
  have hQP:plateProbePolyPair n q high≤plateProbePolyPair n p p:=by
    have E₁:=plate_probe_poly_pair_weighted_sum n s P a b hOrth
    have E₂:=plate_probe_poly_pair_weighted_sum n s P (fun _=>1) (fun _=>1) hOrth
    simp only [map_one,one_mul] at E₂
    rw [hSum] at E₂
    change plateProbePolyPair n q high=∑l∈s,a l*b l*plateProbePolyPair n (P l) (P l) at E₁
    rw [E₁,E₂]
    exact Finset.sum_le_sum (fun l _=>by
      have E:=mul_le_mul_of_nonneg_right (plate_high_scale_product_le_one d l hd) (plate_probe_poly_pair_self_nonneg n (P l))
      simpa only [one_mul] using E)
  have hB:=plate_weak_angular_pair_casimir n T.weak.1 T.weak.2.1 T.weak.2.2.2.1 q
  rw [hCq,plate_probe_pair_scalar,hFhigh] at hB
  have hQ:=plate_weak_angular_pair_casimir n (plate_probe_ball_memLp n q)
    (plate_probe_grad_memLp n q) (plate_probe_grad_weak hd n q) q
  rw [hCq,plate_probe_pair_scalar] at hQ
  change plateProbeAngularPair n q q= -(1/2:ℝ)*(-4*(d:ℝ)*plateProbePolyPair n q high) at hQ
  have hY:=plate_angular_young_probe n T.weak.2.1 q
  rw [hB,hQ] at hY
  have hD:0≤2*(d:ℝ):=by positivity
  have hBound:=mul_le_mul_of_nonneg_left hQP hD
  have hM:=plate_ball_mass_affine T.weak.1 (plate_probe_ball_memLp n p) (-1)
  rw [T.mass] at hM
  change (∫x in actualOriginBall d,(T.F x+(-1)*plateAngularProbe n p x)^2)=
    1+2*(-1)*plateProbePair n T.F p+(-1)^2*(∫x in actualOriginBall d,(plateAngularProbe n p x)^2) at hM
  rw [←plate_probe_poly_pair_self] at hM
  have H: (∫x in actualOriginBall d,(T.F x+(-1)*plateAngularProbe n p x)^2)=
    ∫x in actualOriginBall d,(T.F x-plateAngularProbe n p x)^2:=by simp only [neg_mul,one_mul,sub_eq_add_neg]
  rw [H] at hM
  have hMd:=congrArg (fun x:ℝ=>2*(d:ℝ)*x) hM
  nlinarith only [hY,hBound,hMd]

#print axioms plate_angular_young_probe
#print axioms plate_first_angular_gap_probe
end
end ChasmanFreePlate
