import NativeFockR122

/-! Exact real-imaginary decomposition of all finite-Fock mass,
electronic kinetic, phonon number and actual position-space field
density of arbitrary complex finite-spin smooth compact states. -/
noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {S:Type*}[Fintype S]
local instance : InnerProductSpace ℝ (EuclideanSpace ℂ S) := InnerProductSpace.rclikeToReal ℂ _
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]

theorem complex_sector_energy_split {n:ℕ}(u:Sector n→EuclideanSpace ℂ S)(h:MemLp u 2 (ν n)):
    sectorEnergy u=sectorEnergy (spinReCLM∘u)+sectorEnergy (spinImCLM∘u) := by
  have hR:MemLp (spinReCLM∘u) 2 (ν n):=h.continuousLinearMap_comp (spinReCLM (S:=S))
  have hI:MemLp (spinImCLM∘u) 2 (ν n):=h.continuousLinearMap_comp (spinImCLM (S:=S))
  unfold sectorEnergy
  rw [←integral_add (hR.integrable_norm_pow (by norm_num)) (hI.integrable_norm_pow (by norm_num))]
  congr 1
  funext z
  exact complex_spin_norm_split (u z)

def realFockPart (ψ:∀ n,(ι→PhysSpace)×Sector n→EuclideanSpace ℂ S)
    (n:ℕ): (ι→PhysSpace)×Sector n→EuclideanSpace ℝ S:=spinReCLM∘ψ n

def imaginaryFockPart (ψ:∀ n,(ι→PhysSpace)×Sector n→EuclideanSpace ℂ S)
    (n:ℕ): (ι→PhysSpace)×Sector n→EuclideanSpace ℝ S:=spinImCLM∘ψ n

theorem real_fock_part_C1 (ψ:∀ n,(ι→PhysSpace)×Sector n→EuclideanSpace ℂ S)(n:ℕ)
    (h:ContDiff ℝ 1 (ψ n)):ContDiff ℝ 1 (realFockPart ψ n):=by
  unfold realFockPart
  exact (spinReCLM (S:=S)).contDiff.comp h

theorem imaginary_fock_part_C1 (ψ:∀ n,(ι→PhysSpace)×Sector n→EuclideanSpace ℂ S)(n:ℕ)
    (h:ContDiff ℝ 1 (ψ n)):ContDiff ℝ 1 (imaginaryFockPart ψ n):=by
  unfold imaginaryFockPart
  exact (spinImCLM (S:=S)).contDiff.comp h

theorem complex_fock_mass_split (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→EuclideanSpace ℂ S)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(X:ι→PhysSpace):
    jointFockMass K ψ X=jointFockMass K (realFockPart ψ) X+jointFockMass K (imaginaryFockPart ψ) X := by
  unfold jointFockMass finiteFockEnergy
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn':=Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  exact complex_sector_energy_split _ (joint_slice_memLp (μ:=ν n) (ψ n) (hs n hn').continuous (hc n hn') X)

theorem complex_fock_number_split (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→EuclideanSpace ℂ S)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(X:ι→PhysSpace):
    unshiftedNumberActual K (fun n z=>ψ n (X,z))=
      unshiftedNumberActual K (fun n z=>realFockPart ψ n (X,z))+
      unshiftedNumberActual K (fun n z=>imaginaryFockPart ψ n (X,z)) := by
  unfold unshiftedNumberActual
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn':=Nat.succ_le_of_lt (Finset.mem_range.mp hn)
  have he:=complex_sector_energy_split _ (joint_slice_memLp (μ:=ν (n+1)) (ψ (n+1)) (hs _ hn').continuous (hc _ hn') X)
  change (n+1:ℝ)*sectorEnergy (fun z=>ψ (n+1) (X,z))=_
  rw [he,mul_add]
  rfl

theorem complex_fock_kinetic_split (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→EuclideanSpace ℂ S)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(X:ι→PhysSpace):
    physicalLocalKinetic K (coreElectronicPartial ψ X)=
      physicalLocalKinetic K (coreElectronicPartial (realFockPart ψ) X)+
      physicalLocalKinetic K (coreElectronicPartial (imaginaryFockPart ψ) X) := by
  unfold physicalLocalKinetic
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  unfold finiteFockEnergy
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn':=Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  let w:=electronicDirection i (physBasis l)
  have he:=complex_sector_energy_split _ (joint_partial_memLp (μ:=ν n) (ψ n) (hs n hn') (hc n hn') X w)
  change sectorEnergy (jointPartial (ψ n) X w)=_+_
  rw [he]
  unfold coreElectronicPartial
  dsimp only
  change sectorEnergy (spinReCLM∘jointPartial (ψ n) X w)+sectorEnergy (spinImCLM∘jointPartial (ψ n) X w)=
    sectorEnergy (jointPartial (spinReCLM∘ψ n) X w)+sectorEnergy (jointPartial (spinImCLM∘ψ n) X w)
  congr 1 <;> congr 1 <;> funext z
  · exact (spin_projection_partial spinReCLM (ψ n) (hs n hn') X w z).symm
  · exact (spin_projection_partial spinImCLM (ψ n) (hs n hn') X w z).symm

theorem spin_projected_pair_integrable {n:ℕ}
    (L:EuclideanSpace ℂ S→L[ℝ]EuclideanSpace ℝ S)
    (u:(ι→PhysSpace)×Sector n→EuclideanSpace ℂ S)
    (v:(ι→PhysSpace)×Sector (n+1)→EuclideanSpace ℂ S)
    (hu:Continuous u)(hv:Continuous v)(hc:HasCompactSupport u)(X:ι→PhysSpace)(y:PhysSpace):
    Integrable (fun z=>inner ℝ (L (u (X,z))) (L (v (X,Fin.cons y z)))) (ν n) := by
  have hcont1:Continuous (fun z:Sector n=>L (u (X,z))):=L.continuous.comp (hu.comp (continuous_const.prodMk continuous_id))
  have hcont2:Continuous (fun z:Sector n=>L (v (X,Fin.cons y z))):=L.continuous.comp (hv.comp (continuous_const.prodMk (by
      apply continuous_pi
      intro j;refine Fin.cases ?_ (fun i=>?_) j
      · simpa using continuous_const (y:=y)
      · simpa using continuous_apply i)))
  apply (hcont1.inner (𝕜:=ℝ) hcont2).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (joint_slice_compact u hc X)
  intro z hz
  by_contra HH
  have h0:u (X,z)=0:=by by_contra h;exact HH (subset_tsupport _ h)
  exact hz (by simp [h0])

theorem complex_fock_field_density_split (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→EuclideanSpace ℂ S)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))(X:ι→PhysSpace)(y:PhysSpace):
    finiteDensityJoint K ψ (X,y)=
      finiteDensityJoint K (realFockPart ψ) (X,y)+finiteDensityJoint K (imaginaryFockPart ψ) (X,y) := by
  unfold finiteDensityJoint finiteFieldDensity
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0:=Nat.le_of_lt (Finset.mem_range.mp hn)
  have hn1:=Nat.succ_le_of_lt (Finset.mem_range.mp hn)
  have h1:=spin_projected_pair_integrable spinReCLM (ψ n) (ψ (n+1)) (hs _ hn0).continuous (hs _ hn1).continuous (hc _ hn0) X y
  have h2:=spin_projected_pair_integrable spinImCLM (ψ n) (ψ (n+1)) (hs _ hn0).continuous (hs _ hn1).continuous (hc _ hn0) X y
  have hE:sectorFieldDensity (fun z=>ψ n (X,z)) (fun z=>ψ (n+1) (X,z)) y=
      sectorFieldDensity (fun z=>realFockPart ψ n (X,z)) (fun z=>realFockPart ψ (n+1) (X,z)) y+
      sectorFieldDensity (fun z=>imaginaryFockPart ψ n (X,z)) (fun z=>imaginaryFockPart ψ (n+1) (X,z)) y:=by
    unfold sectorFieldDensity realFockPart imaginaryFockPart
    simp_rw [Function.comp_apply,complex_spin_inner_split]
    rw [integral_add h1 h2]
  change 2*(Real.sqrt (n+1)*sectorFieldDensity (fun z=>ψ n (X,z)) (fun z=>ψ (n+1) (X,z)) y)=_
  rw [hE]
  ring

end NeutralFrohlichFock
