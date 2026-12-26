import NativeFockR118

/-! Convergence of the full unshifted physical UV-free finite-sector
Hamiltonian under collision removal, including arbitrary finite spin
tensor. Scalar and electronic kinetic contributions are both genuine
quadratic forms of the same wavefunction. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

theorem physical_kinetic_integral_sum (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    (∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι)=
      ∑ i:ι,∑ l:Fin 3,∑ n∈Finset.range (K+1),
        ∫ X,sectorEnergy (jointPartial (ψ n) X (electronicDirection i (physBasis l))) ∂particleVolume ι := by
  have hT(i:ι)(l:Fin 3)(n:ℕ)(hn:n∈Finset.range (K+1)):
      Integrable (fun X=>sectorEnergy (jointPartial (ψ n) X (electronicDirection i (physBasis l)))) (particleVolume ι):=by
    rw [particleVolume_eq_volume]
    exact compact_joint_partial_energy_integrable (ψ n) (hs n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
      (hc n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) _
  unfold physicalLocalKinetic finiteFockEnergy coreElectronicPartial
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun l _=>integrable_finset_sum _ (fun n hn=>hT i l n hn)))]
  apply Finset.sum_congr rfl;intro i _
  rw [integral_finset_sum _ (fun l _=>integrable_finset_sum _ (fun n hn=>hT i l n hn))]
  apply Finset.sum_congr rfl;intro l _
  rw [integral_finset_sum _ (fun n hn=>hT i l n hn)]

theorem collision_cut_fock_kinetic_limit (δ:ℕ→ℝ)(hδ:∀ j,0<δ j)(hlim:Tendsto δ atTop (𝓝 0))
    (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    Tendsto (fun j=>∫ X,physicalLocalKinetic K (coreElectronicPartial (fun n=>collisionCutSector (δ j) (ψ n)) X) ∂particleVolume ι)
      atTop (𝓝 (∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι)) := by
  have he(j:ℕ): (∫ X,physicalLocalKinetic K (coreElectronicPartial (fun n=>collisionCutSector (δ j) (ψ n)) X) ∂particleVolume ι)=
      ∑ i:ι,∑ l:Fin 3,∑ n∈Finset.range (K+1),
       ∫ X,sectorEnergy (jointPartial (collisionCutSector (δ j) (ψ n)) X (electronicDirection i (physBasis l))) ∂particleVolume ι:=
    physical_kinetic_integral_sum K _ (fun n hn=>collision_cut_sector_C1 _ _ (hs n hn)) (fun n hn=>collision_cut_sector_compact _ _ (hc n hn))
  simp_rw [he,physical_kinetic_integral_sum K ψ hs hc]
  apply tendsto_finset_sum
  intro i _
  apply tendsto_finset_sum
  intro l _
  apply tendsto_finset_sum
  intro n hn
  exact collision_cut_sector_kinetic_limit δ hδ hlim (ψ n) (hs n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
    (hc n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) (electronicDirection i (physBasis l))

theorem original_physical_integral_eq_kinetic_add (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(α:ℝ):
    (∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι)=
      (∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι)+
      (∫ X,originalNonkineticForm K ψ X α ∂particleVolume ι) := by
  have h:=integral_add (core_kinetic_integrable K ψ hs hc) (original_nonkinetic_integrable K ψ hs hc α)
  rw [←h]
  congr 1
  funext X
  unfold originalPhysicalForm originalNonkineticForm
  ring

theorem collision_cut_fock_physical_form_limit (δ:ℕ→ℝ)(hδ:∀ j,0<δ j)(hlim:Tendsto δ atTop (𝓝 0))
    (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(α:ℝ):
    Tendsto (fun j=>∫ X,originalPhysicalForm K (fun n=>collisionCutSector (δ j) (ψ n)) X α ∂particleVolume ι)
      atTop (𝓝 (∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι)) := by
  have he(j:ℕ):(∫ X,originalPhysicalForm K (fun n=>collisionCutSector (δ j) (ψ n)) X α ∂particleVolume ι)=
      (∫ X,physicalLocalKinetic K (coreElectronicPartial (fun n=>collisionCutSector (δ j) (ψ n)) X) ∂particleVolume ι)+
      (∫ X,originalNonkineticForm K (fun n=>collisionCutSector (δ j) (ψ n)) X α ∂particleVolume ι):=
    original_physical_integral_eq_kinetic_add K _ (fun n hn=>collision_cut_sector_C1 _ _ (hs n hn))
      (fun n hn=>collision_cut_sector_compact _ _ (hc n hn)) α
  simp_rw [he,original_physical_integral_eq_kinetic_add K ψ hs hc α]
  exact (collision_cut_fock_kinetic_limit δ hδ hlim K ψ hs hc).add
    (collision_cut_fock_nonkinetic_limit δ hδ hlim K ψ hs hc α)

theorem constant_scaled_joint_partial (c:ℝ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)(n:ℕ)
    (X w:ι→PhysSpace)(z:Sector n):
    jointPartial (electronicallyScaled (fun _=>c) ψ n) X w z=c•jointPartial (ψ n) X w z := by
  unfold jointPartial electronicallyScaled
  change fderiv ℝ (c•ψ n) (X,z) (w,0)=_
  rw [fderiv_const_smul_of_field]
  rfl

theorem constant_scaled_kinetic (c:ℝ)(K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)(X:ι→PhysSpace):
    physicalLocalKinetic K (coreElectronicPartial (electronicallyScaled (fun _=>c) ψ) X)=
      c^2*physicalLocalKinetic K (coreElectronicPartial ψ X) := by
  unfold physicalLocalKinetic coreElectronicPartial finiteFockEnergy
  have he(n:ℕ)(w:ι→PhysSpace):jointPartial (electronicallyScaled (fun _=>c) ψ n) X w=(fun z=>c•jointPartial (ψ n) X w z):=
    funext (constant_scaled_joint_partial c ψ n X w)
  simp_rw [he,energy_smul,Finset.mul_sum]

theorem constant_scaled_original_form (c:ℝ)(K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)(X:ι→PhysSpace)(α:ℝ):
    originalPhysicalForm K (electronicallyScaled (fun _=>c) ψ) X α=c^2*originalPhysicalForm K ψ X α := by
  have he(u:∀ n,(ι→PhysSpace)×Sector n→E):
      originalPhysicalForm K u X α=physicalLocalKinetic K (coreElectronicPartial u X)+originalNonkineticForm K u X α:=by
    unfold originalPhysicalForm originalNonkineticForm
    ring
  rw [he,constant_scaled_kinetic,original_nonkinetic_scale,he]
  ring

end NeutralFrohlichFock
