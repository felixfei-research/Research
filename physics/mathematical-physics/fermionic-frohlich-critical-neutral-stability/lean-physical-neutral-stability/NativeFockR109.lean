import NativeFockR108

/-! Sum the actual conditional-spin Hardy bounds over finite phonon
sectors. This uses the literal Fock mass and electronic kinetic
quantity occurring in the original Hamiltonian. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def nearestSquareSum (X:ι→PhysSpace):ℝ:=∑ i,(nearestSeparation X i)⁻¹^2

theorem sector_nearest_square_integrable {n:ℕ}(F:(ι→PhysSpace)×Sector n→E)
    (hF:ContDiff ℝ 1 F)(hc:HasCompactSupport F):
    Integrable (fun X=>nearestSquareSum X*sectorEnergy (fun z=>F (X,z))) (particleVolume ι) := by
  let ψ:=sectorElectronicSlice F hF hc
  have hs:=sector_electronic_slice_C1 F hF hc
  have hcs:=sector_electronic_slice_compact F hF hc
  have hI:=actual_full_weight_integrable ψ hs hcs
  have he:(fun X=>totalPenalty (reciprocalSquareWeights X)*‖ψ X‖^2)=ᵐ[particleVolume ι]
      fun X=>nearestSquareSum X*sectorEnergy (fun z=>F (X,z)):=by
    filter_upwards [particleVolume_collision_free (ι:=ι)] with X hx
    unfold ψ
    rw [sector_electronic_slice_norm]
    congr 1
    unfold totalPenalty nearestSquareSum
    exact Finset.sum_congr rfl (fun i _=>real_fullPenalty_eq_actual_nearest X hx i)
  exact hI.congr he

theorem fock_nearest_square_integrable (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    Integrable (fun X=>nearestSquareSum X*jointFockMass K ψ X) (particleVolume ι) := by
  unfold jointFockMass finiteFockEnergy
  simp_rw [Finset.mul_sum]
  exact integrable_finset_sum _ (fun n hn=>sector_nearest_square_integrable (ψ n)
    (hs _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) (hc _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn))))

theorem fock_nearest_hardy_from_sectorLT (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (KL q:ℝ)(hKL:0<KL)(hq:0<q)
    (hLT:∀ n(hn:n≤K),sectorSpinLT (ψ n) (hs n hn) (hc n hn) KL q):
    hardyConstant (conditionalCapConstant KL 516*physicalCapConstant) q (1/64)*
      (∫ X,nearestSquareSum X*jointFockMass K ψ X ∂particleVolume ι)≤
      ∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι := by
  let μ:=particleVolume ι
  let k:=hardyConstant (conditionalCapConstant KL 516*physicalCapConstant) q (1/64)
  have hI(n:ℕ)(hn:n∈Finset.range (K+1)):=sector_nearest_square_integrable (ψ n)
    (hs _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) (hc _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
  have hT(i:ι)(l:Fin 3)(n:ℕ)(hn:n∈Finset.range (K+1)):
    Integrable (fun X=>sectorEnergy (jointPartial (ψ n) X (electronicDirection i (physBasis l)))) μ:=by
    rw [show μ=volume from particleVolume_eq_volume ι]
    exact compact_joint_partial_energy_integrable (ψ n)
      (hs _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) (hc _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) _
  have H(n:ℕ)(hn:n∈Finset.range (K+1)):=sector_physical_nearest_hardy_from_spinLT (ψ n)
    (hs _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) (hc _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
    KL q hKL hq (hLT n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
  unfold jointFockMass physicalLocalKinetic coreElectronicPartial finiteFockEnergy
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ (fun n hn=>hI n hn),Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun l _=>integrable_finset_sum _ (fun n hn=>hT i l n hn)))]
  have he(i:ι):(∫ X,∑ l:Fin 3,∑ n∈Finset.range (K+1),sectorEnergy (jointPartial (ψ n) X (electronicDirection i (physBasis l))) ∂μ)=
      ∑ l:Fin 3,∑ n∈Finset.range (K+1),∫ X,sectorEnergy (jointPartial (ψ n) X (electronicDirection i (physBasis l))) ∂μ:=by
    rw [integral_finset_sum _ (fun l _=>integrable_finset_sum _ (fun n hn=>hT i l n hn))]
    apply Finset.sum_congr rfl;intro l _
    rw [integral_finset_sum _ (fun n hn=>hT i l n hn)]
  simp_rw [he]
  -- Direct finite regrouping of the already separated terms.
  have hr2:(∑ i:ι,∑ l:Fin 3,∑ n∈Finset.range (K+1),∫ X,sectorEnergy (jointPartial (ψ n) X (electronicDirection i (physBasis l))) ∂μ)=
      ∑ n∈Finset.range (K+1),∑ i:ι,∑ l:Fin 3,∫ X,sectorEnergy (jointPartial (ψ n) X (electronicDirection i (physBasis l))) ∂μ:=by
    calc
      _=∑ i:ι,∑ n∈Finset.range (K+1),∑ l:Fin 3,∫ X,sectorEnergy (jointPartial (ψ n) X (electronicDirection i (physBasis l))) ∂μ:=by
        apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_comm]
      _=_:=Finset.sum_comm
  rw [hr2]
  exact Finset.sum_le_sum (fun n hn=>H n hn)

end NeutralFrohlichFock
