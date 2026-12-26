import NativeFockR109

/-! Stability bound for the actual physical ultraviolet-free finite
Fock Hamiltonian on the collision-free compact smooth core, under
the explicitly stated conditional spin-Lieb--Thirring premise.
No assumed Hamiltonian identity, local field bounds, integrability,
or state-measure/kinetic identification remains. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

theorem actual_physical_neutral_frohlich_core_stability_from_spinLT
    (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))
    (hfree:∀ X∈tsupport (jointFockMass K ψ),Function.Injective X)
    (hNorm:(∫ X,jointFockMass K ψ X ∂particleVolume ι)=1)
    (KL q c0 α C:ℝ)(hKL:0<KL)(hq:0<q)(hc0:0<c0)(hα:0<α)
    (hC1:16*shortHUnitTrace fixedRadialH≤C)(hC2:4*shortRUnitTrace fixedRadialD+correctedScalarConstant≤C)
    (hcap:C*c0≤1/4)
    (hLT:∀ n(hn:n≤K),sectorSpinLT (ψ n) (hs n hn) (hc n hn) KL q):
    (1/2:ℝ)*(∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι)-
      uniformStabilityConstant C c0 (hardyConstant (conditionalCapConstant KL 516*physicalCapConstant) q (1/64))*
        (α+α^2)*(Fintype.card ι:ℝ)≤
      ∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι := by
  let μ:=particleVolume ι
  let P:=jointFockMass K ψ
  let T:=∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂μ
  let Q:=fun X=>frameRadiusCost X c0 α*P X
  let J:=fun X=>nearestSquareSum X*P X
  let H:=∫ X,originalPhysicalForm K ψ X α ∂μ
  let N:ℝ:=Fintype.card ι
  let R:=globalRadius c0 α
  let k:=hardyConstant (conditionalCapConstant KL 516*physicalCapConstant) q (1/64)
  let A:=16*C^2/k
  let Z:=(C*α*R⁻¹+A*α^2)*N
  have hN:0≤N:=Nat.cast_nonneg _
  have hC:0≤C:=(mul_nonneg (by norm_num) (shortHUnitTrace_nonneg fixedRadialH)).trans hC1
  have hk:0<k:=hardyConstant_pos (actual_aggregate_spin_constant_nonneg KL hKL) hq.le (by norm_num)
  have hcap':C*α*R≤1/4:=by
    have H:globalRadius c0 α≤c0/α:=by unfold globalRadius;exact min_le_right _ _
    have H1:=mul_le_mul_of_nonneg_left H (mul_nonneg hC hα.le)
    unfold R
    have he:C*α*(c0/α)=C*c0:=by field_simp [hα.ne']
    exact H1.trans (he ▸ hcap)
  have hStart:=physical_core_form_integrated_coercivity K ψ hs hc hB hfree hNorm c0 α C hc0 hα hC1 hC2 hcap'
  change 3/4*T-C*α*(∫ X,Q X ∂μ)-C*α*R*N≤H at hStart
  have hHardy:=fock_nearest_hardy_from_sectorLT K ψ hs hc KL q hKL hq hLT
  change k*(∫ X,J X ∂μ)≤T at hHardy
  have hPdata:=actual_fock_mass_C1 K ψ hs hc
  have hPi:Integrable P μ:=core_mass_integrable K ψ hs hc
  have hQi:Integrable Q μ:=core_radius_cost_integrable P hPdata.1.continuous hPdata.2.1 hfree c0 α hc0 hα
  have hJi:Integrable J μ:=fock_nearest_square_integrable K ψ hs hc
  have hPt:∀ᵐ X∂μ,C*α*Q X≤Z*P X+(k/4)*J X:=by
    filter_upwards [particleVolume_collision_free (ι:=ι)] with X hx
    have hP0:0≤P X:=finiteFockEnergy_nonneg K _
    have hsum: C*α*frameRadiusCost X c0 α≤Z+(k/4)*nearestSquareSum X:=by
      have hi(i:ι): C*α*(localRadius c0 α (nearestSeparation X i))⁻¹≤
          (C*α*R⁻¹+A*α^2)+(k/4)*(nearestSeparation X i)⁻¹^2:=by
        calc
          _≤C*α*(R⁻¹+4*(nearestSeparation X i)⁻¹):=
            mul_le_mul_of_nonneg_left (localRadius_inv_le hc0 hα (nearestSeparation_pos X hx i)) (mul_nonneg hC hα.le)
          _=C*α*R⁻¹+4*C*α*(nearestSeparation X i)⁻¹:=by ring
          _≤C*α*R⁻¹+((k/4)*(nearestSeparation X i)⁻¹^2+A*α^2):=
            add_le_add_left (reciprocal_young_for_hardy C α ((nearestSeparation X i)⁻¹) hk) _
          _=_:=by ring
      unfold frameRadiusCost nearestSquareSum
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum (fun i _=>hi i)).trans_eq ?_
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      unfold Z N
      ring
    have hh:=mul_le_mul_of_nonneg_right hsum hP0
    unfold Q J
    nlinarith only [hh]
  have hCost:=integral_mono_ae (hQi.const_mul (C*α)) ((hPi.const_mul Z).add (hJi.const_mul (k/4))) hPt
  have hEq:(∫ X,Z*P X+(k/4)*J X ∂μ)=Z+(k/4)*(∫ X,J X ∂μ):=by
    rw [integral_add (hPi.const_mul Z) (hJi.const_mul (k/4)),integral_const_mul,integral_const_mul]
    rw [show (∫ X,P X ∂μ)=1 from hNorm,mul_one]
  simp only [Pi.add_apply] at hCost
  rw [integral_const_mul,hEq] at hCost
  have hAbs:(k/4)*(∫ X,J X ∂μ)≤T/4:=by linarith only [hHardy]
  have hAfter:1/2*T-(Z+C*α*R*N)≤H:=by linarith only [hStart,hCost,hAbs]
  have hR1:R≤1:=globalRadius_le_one c0 α
  have hR2:R⁻¹≤1+α/c0:=globalRadius_inv_le hc0 hα
  have hPoly:C*α*R⁻¹+A*α^2+C*α*R≤uniformStabilityConstant C c0 k*(α+α^2):=by
    have hCA1:=mul_le_mul_of_nonneg_left hR1 (mul_nonneg hC hα.le)
    have hCA2:=mul_le_mul_of_nonneg_left hR2 (mul_nonneg hC hα.le)
    have hZ:0≤C/c0+A:=add_nonneg (div_nonneg hC hc0.le)
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hk.le)
    calc
      _≤C*α*(1+α/c0)+A*α^2+C*α*1:=by linarith only [hCA1,hCA2]
      _=2*C*α+(C/c0+A)*α^2:=by ring
      _≤uniformStabilityConstant C c0 k*(α+α^2):=by
        unfold uniformStabilityConstant
        change _≤(2*C+C/c0+16*C^2/k)*_
        change 0≤C/c0+16*C^2/k at hZ
        unfold A
        nlinarith only [mul_nonneg hZ hα.le,mul_nonneg (mul_nonneg (by norm_num : 0≤(2:ℝ)) hC) (sq_nonneg α)]
  have hfinal:=mul_le_mul_of_nonneg_right hPoly hN
  change 1/2*T-uniformStabilityConstant C c0 k*(α+α^2)*N≤H
  unfold Z at hAfter
  nlinarith only [hAfter,hfinal]

end NeutralFrohlichFock
