import NativeFockR131

/-! Genuine fixed-radius field relative bound with adjustable Young
parameters, uniformly in the finite Fock cutoff K and for every
finite electron number (including one). All integrations use
actual masses and derivatives. -/
noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def integratedCoreMass (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E):ℝ:=∫ X,jointFockMass K ψ X ∂particleVolume ι
def integratedCoreKinetic (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E):ℝ:=∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι
def integratedCoreNumber (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E):ℝ:=∫ X,unshiftedNumberActual K (fun n z=>ψ n (X,z)) ∂particleVolume ι

theorem any_core_mass_integrable (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    Integrable (jointFockMass K ψ) (particleVolume ι) := by
  have H:=actual_fock_mass_C1 K ψ hs hc
  exact H.1.continuous.integrable_of_hasCompactSupport H.2.1

theorem any_core_number_integrable (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    Integrable (fun X=>unshiftedNumberActual K (fun n z=>ψ n (X,z))) (particleVolume ι) := by
  unfold unshiftedNumberActual
  rw [particleVolume_eq_volume]
  exact integrable_finset_sum _ (fun n hn=>(compact_joint_energy_integrable (ψ (n+1))
    (hs _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn))).continuous (hc _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))).const_mul _)

theorem any_core_coordinate_kinetic_integrable (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(i:ι)(l:Fin 3):
    Integrable (fun X=>finiteFockEnergy K (coreElectronicPartial ψ X i l)) (particleVolume ι) := by
  unfold finiteFockEnergy coreElectronicPartial
  rw [particleVolume_eq_volume]
  exact integrable_finset_sum _ (fun n hn=>compact_joint_partial_energy_integrable (ψ n)
    (hs _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) (hc _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) _)

theorem any_core_kinetic_integrable (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    Integrable (fun X=>physicalLocalKinetic K (coreElectronicPartial ψ X)) (particleVolume ι) := by
  unfold physicalLocalKinetic
  exact integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun l _=>any_core_coordinate_kinetic_integrable K ψ hs hc i l))

theorem fixed_short_integrated_young (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))(r:ℝ)(hr:0<r)(i:ι)(l:Fin 3)
    (α ε:ℝ)(hα:0≤α)(hε:0<ε):
    √α*|∫ X,fixedFockShortPair K ψ r i l X ∂particleVolume ι|≤
      ε*(∫ X,finiteFockEnergy K (coreElectronicPartial ψ X i l) ∂particleVolume ι)+
      (α/ε)*(4*r*smearEnergy (fixedRadialH l)*integratedCoreNumber K ψ+
      2*r*smearEnergy (fixedRadialH l)*integratedCoreMass K ψ) := by
  let f:=fixedFockShortPair K ψ r i l
  let P:=jointFockMass K ψ
  let G:=fun X=>unshiftedNumberActual K (fun n z=>ψ n (X,z))
  let T:=fun X=>finiteFockEnergy K (coreElectronicPartial ψ X i l)
  let L:=smearEnergy (fixedRadialH l)
  have hF:=((fixed_fock_short_pair_integrable K ψ hs hc hB r hr i).2.1 l)
  have hPt(X:ι→PhysSpace):√α*|f X|≤ε*T X+(α/ε)*(4*r*L*G X+2*r*L*P X):=by
    have hu(n:ℕ)(hn:n≤K):MemLp (fun z=>ψ n (X,z)) 2 (ν n):=
      joint_slice_memLp (μ:=ν n) (ψ n) (hs n hn).continuous (hc n hn) X
    have hp(n:ℕ)(hn:n≤K):MemLp (jointPartial (ψ n) X (electronicDirection i (physBasis l))) 2 (ν n):=
      joint_partial_memLp (μ:=ν n) (ψ n) (hs n hn) (hc n hn) X _
    have he:=ordinary_field_pairing_young K (fixedRadiusH r i l X) _ _ (fixed_radius_H_memLp r hr i X l) hp hu
      (fun n hn=>hB n hn X) α ε hα hε
    rw [fixed_radius_H_trace r hr i X l] at he
    unfold f fixedFockShortPair
    rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    unfold P G T L
    change _≤ε*finiteFockEnergy K _+(α/ε)*(4*r*smearEnergy (fixedRadialH l)*_+2*r*smearEnergy (fixedRadialH l)*_)
    convert he using 1 <;> (try unfold coreElectronicPartial) <;> (try unfold jointFockMass) <;> ring
  have hM:=any_core_mass_integrable K ψ hs hc
  have hG:=any_core_number_integrable K ψ hs hc
  have hT:=any_core_coordinate_kinetic_integrable K ψ hs hc i l
  have hBound:=integral_mono ((hF.abs).const_mul (√α))
    ((hT.const_mul ε).add (((hG.const_mul (4*r*L)).add (hM.const_mul (2*r*L))).const_mul (α/ε))) hPt
  have h1:=integral_add (hT.const_mul ε) (((hG.const_mul (4*r*L)).add (hM.const_mul (2*r*L))).const_mul (α/ε))
  have h2:=integral_add (hG.const_mul (4*r*L)) (hM.const_mul (2*r*L))
  simp only [Pi.add_apply] at hBound h1 h2
  rw [h1,integral_const_mul,integral_const_mul,integral_const_mul,h2,integral_const_mul,integral_const_mul] at hBound
  exact (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs (f:=f) (μ:=particleVolume ι)) (Real.sqrt_nonneg α)).trans hBound

theorem fixed_long_integrated_young (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))(r:ℝ)(hr:0<r)(i:ι)
    (α η:ℝ)(hα:0≤α)(hη:0<η):
    √α*|∫ X,fixedFockLongExpectation K ψ r i X ∂particleVolume ι|≤
      η*integratedCoreNumber K ψ+(α/η)*r⁻¹*smearEnergy fixedRadialLong*integratedCoreMass K ψ := by
  let f:=fixedFockLongExpectation K ψ r i
  let P:=jointFockMass K ψ
  let G:=fun X=>unshiftedNumberActual K (fun n z=>ψ n (X,z))
  have hF:=fixed_fock_long_expectation_integrable K ψ hs hc hB r hr i
  have hPt(X:ι→PhysSpace):√α*|f X|≤η*G X+((α/η)*r⁻¹*smearEnergy fixedRadialLong)*P X:=by
    have hu(n:ℕ)(hn:n≤K):MemLp (fun z=>ψ n (X,z)) 2 (ν n):=
      joint_slice_memLp (μ:=ν n) (ψ n) (hs n hn).continuous (hc n hn) X
    have he:=ordinary_field_expectation_young K (fixedRadiusL r i X) _ (fixed_radius_L_memLp r hr i X) hu (fun n hn=>hB n hn X) α η hα hη
    rw [fixed_radius_L_trace r hr i X] at he
    unfold f P G fixedFockLongExpectation jointFockMass
    linarith only [he]
  have hM:=any_core_mass_integrable K ψ hs hc
  have hG:=any_core_number_integrable K ψ hs hc
  have hBound:=integral_mono ((hF.abs).const_mul (√α))
    ((hG.const_mul η).add (hM.const_mul ((α/η)*r⁻¹*smearEnergy fixedRadialLong))) hPt
  have h1:=integral_add (hG.const_mul η) (hM.const_mul ((α/η)*r⁻¹*smearEnergy fixedRadialLong))
  simp only [Pi.add_apply] at hBound
  rw [h1,integral_const_mul,integral_const_mul,integral_const_mul] at hBound
  exact (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs (f:=f) (μ:=particleVolume ι)) (Real.sqrt_nonneg α)).trans hBound

end NeutralFrohlichFock
