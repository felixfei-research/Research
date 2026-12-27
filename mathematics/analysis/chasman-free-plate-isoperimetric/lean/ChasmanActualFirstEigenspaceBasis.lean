import ChasmanActualFirstEigenspaceComplete

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1200000

/-- Every diagonal Haar component extracts precisely 1/d of the
corresponding coordinate of any literal degree-one field. -/
theorem plate_haar_diagonal_degree_one {d:ℕ}(ρ:Fin d→ℝ→ℝ)(i:Fin d)(x:Fin d→ℝ):
    plateHaarAvgF (plateEntryWeight i i) (plateDegreeOneFunction ρ) x=
      (ρ i (actualRadius x)*(x i/actualRadius x))/(d:ℝ):=by
  let ν:=plateOGHaar d
  let c(j k:Fin d):ℝ:=ρ j (actualRadius x)*x k/actualRadius x
  unfold plateHaarAvgF plateProbabilityAverage plateHaarRotF
  have E:(fun R:PlateOG d=>plateEntryWeight i i R*plateRotFun R⁻¹ (plateDegreeOneFunction ρ) x)=
    (fun R=>∑j,∑k,c j k*(plateEntryWeight i i R*plateEntryWeight k j R)):=by
    funext R
    rw [plate_degree_one_rotated_formula,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [E]
  have hI(j k:Fin d):Integrable (fun R=>c j k*(plateEntryWeight i i R*plateEntryWeight k j R)) ν:=
    (plate_entry_product_integrable i i k j).const_mul _
  rw [integral_finset_sum _ (fun j _=>integrable_finset_sum _ (fun k _=>hI j k))]
  have HS(j:Fin d):(∫R,∑k,c j k*(plateEntryWeight i i R*plateEntryWeight k j R) ∂ν)=
    if i=j then c j i/(d:ℝ) else 0:=by
    rw [integral_finset_sum _ (fun k _=>hI j k)]
    have E(k:Fin d):(∫R,c j k*(plateEntryWeight i i R*plateEntryWeight k j R) ∂ν)=
      if i=k∧i=j then c j k/(d:ℝ) else 0:=by
      rw [integral_const_mul,plate_haar_entry_orthogonality,mul_ite,mul_zero,mul_one_div]
    simp_rw [E]
    by_cases h:i=j
    · simp [h,Finset.sum_ite_eq']
    · simp [h]
  simp_rw [HS]
  simp [Finset.sum_ite_eq',c]
  ring

/-- No two different vectors of coefficients represent the same
actual first-mode function. Together with the proved span equality
this gives exactly a d-dimensional first eigenspace in the weak
variational realization. -/
theorem plate_actual_common_profile_coefficients_unique {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)(a b:Fin d→ℝ)
    (hEq:(fun x=>∑i,a i*actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i)
      =ᵐ[volume.restrict (actualOriginBall d)]
      (fun x=>∑i,b i*actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i)):
    a=b:=by
  let s:=actualBallFrequency d σ τ
  let R:=explicitBallRho d s τ σ
  let ρ(i:Fin d)(r:ℝ):ℝ:=a i*R r
  let η(i:Fin d)(r:ℝ):ℝ:=b i*R r
  have hR:Measurable R:=by
    have hC(z:ℝ):Continuous (actualBesselMode ((d:ℝ)/2) z 1):=
      Differentiable.continuous (𝕜:=ℝ) (fun r=>(actual_mode_derivatives (by positivity:0≤(d:ℝ)/2) z 1 r).1.differentiableAt)
    unfold R explicitBallRho
    exact (hC (-s)).measurable.add (measurable_const.mul (hC (s+τ)).measurable)
  have hρ:∀i,Measurable (ρ i):=fun i=>measurable_const.mul hR
  have hη:∀i,Measurable (η i):=fun i=>measurable_const.mul hR
  have E:plateDegreeOneFunction ρ=ᵐ[volume.restrict (actualOriginBall d)] plateDegreeOneFunction η:=by
    filter_upwards [hEq] with x hx
    unfold plateDegreeOneFunction ρ η
    change (∑i,a i*(R (actualRadius x)*(x i/actualRadius x)))=
      ∑i,b i*(R (actualRadius x)*(x i/actualRadius x)) at hx
    simp_rw [mul_assoc]
    exact hx
  funext i
  have hP:=plate_haar_avg_ae_congr (plateEntryWeight i i) (plate_entry_meas i i)
    (plate_degree_one_function_meas ρ hρ) (plate_degree_one_function_meas η hη) E
  have hDiv:∀ᵐx∂volume.restrict (actualOriginBall d),
      (a i*actualRadialTrial R x i)/(d:ℝ)=(b i*actualRadialTrial R x i)/(d:ℝ):=by
    filter_upwards [hP] with x hx
    rw [plate_haar_diagonal_degree_one,plate_haar_diagonal_degree_one] at hx
    unfold ρ η at hx
    unfold actualRadialTrial actualUnit
    simpa only [mul_assoc] using hx
  by_contra h
  have hZ:(fun x=>actualRadialTrial R x i)=ᵐ[volume.restrict (actualOriginBall d)] (fun _=>0):=by
    filter_upwards [hDiv] with x hx
    have hd0:(d:ℝ)≠0:=by exact_mod_cast (show d≠0 by omega)
    have H:a i*actualRadialTrial R x i=b i*actualRadialTrial R x i:=by
      exact (div_left_inj' hd0).mp hx
    have E:(a i-b i)*actualRadialTrial R x i=0:=by linarith only [H,sub_mul (a i) (b i) (actualRadialTrial R x i)]
    exact (mul_eq_zero.mp E).resolve_left (sub_ne_zero.mpr h)
  obtain ⟨T,hT,hMass⟩:=plate_actual_each_common_coordinate_first hd hτ hσlo hσhi i
  have hZero:T.F=ᵐ[volume.restrict (actualOriginBall d)] (fun _=>0):=hT.trans hZ
  have H:(fun x=>T.F x^2)=ᵐ[volume.restrict (actualOriginBall d)] (fun _=>0):=
    hZero.mono (fun x hx=>by change T.F x^2=0;rw [show T.F x=0 from hx];norm_num)
  have E':plateBallMass T.F=0:=by unfold plateBallMass;rw [integral_congr_ae H,integral_zero]
  exact hMass.ne' E'

/-- Both parts of the original normalized Chasman theorem in the actual
weak-H² Rayleigh framework: same-volume comparison with rigidity and
the whole first eigenspace of the normalized ball as the unique
d-coordinate span of a common radial profile. -/
theorem actual_free_plate_isoperimetric_and_first_eigenspace
    (d:ℕ)(hd:2≤d){σ τ:ℝ}(hτ:0<τ)
    (hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)
    (Ω:Set (Fin d→ℝ))(hΩ:Ω=interior (closure Ω))
    (hbounded:Bornology.IsBounded Ω)(hnonempty:Ω.Nonempty):
    let a:=plateEqualVolumeRadius Ω
    (0<a ∧ volume (actualRadiusBall d a)=volume Ω ∧
    0<plateFirstRayleigh (actualRadiusBall d a) σ τ ∧
    plateFirstRayleigh Ω σ τ≤plateFirstRayleigh (actualRadiusBall d a) σ τ ∧
      (plateFirstRayleigh Ω σ τ=plateFirstRayleigh (actualRadiusBall d a) σ τ ↔
        ∃y,Ω=actualCenteredRadiusBall a y)) ∧
    (∀F:(Fin d→ℝ)→ℝ,
      (∃T:PlateActualFirstWeakMember d σ τ,F=ᵐ[volume.restrict (actualOriginBall d)] T.F) ↔
      (∃!c:Fin d→ℝ,F=ᵐ[volume.restrict (actualOriginBall d)]
        (fun x=>∑i,c i*actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i))):=by
  dsimp only
  refine ⟨actual_free_plate_equal_volume_unconditional d hd hτ hσlo hσhi Ω hΩ hbounded hnonempty,?_⟩
  intro F
  constructor
  · intro h
    obtain ⟨c,hc⟩:=(plate_actual_entire_first_eigenspace_iff hd hτ hσlo hσhi F).mp h
    refine ⟨c,hc,?_⟩
    intro b hb
    exact plate_actual_common_profile_coefficients_unique hd hτ hσlo hσhi b c (hb.symm.trans hc)
  · rintro ⟨c,hC,_⟩
    exact (plate_actual_entire_first_eigenspace_iff hd hτ hσlo hσhi F).mpr ⟨c,hC⟩

#print axioms plate_haar_diagonal_degree_one
#print axioms plate_actual_common_profile_coefficients_unique
#print axioms actual_free_plate_isoperimetric_and_first_eigenspace
end
end ChasmanFreePlate
