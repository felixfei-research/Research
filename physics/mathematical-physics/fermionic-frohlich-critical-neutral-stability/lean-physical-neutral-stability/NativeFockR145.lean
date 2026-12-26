import NativeFockR144
noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

theorem finiteFockEnergy_cutoff {K L:ℕ}(hKL:K≤L)(u:∀ n,Sector n→E)(hz:∀ n>K,u n=0):
    finiteFockEnergy L u=finiteFockEnergy K u := by
  unfold finiteFockEnergy
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro n hn hnot
  have h:n>K:=by simp only [Finset.mem_range] at hnot;omega
  rw [hz n h]
  unfold sectorEnergy
  simp

theorem jointFockMass_cutoff {K L:ℕ}(hKL:K≤L)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)(hz:∀ n>K,ψ n=0)(X:ι→PhysSpace):
    jointFockMass L ψ X=jointFockMass K ψ X := by
  unfold jointFockMass
  apply finiteFockEnergy_cutoff hKL
  intro n hn
  simp [hz n hn] <;> rfl

theorem coreKinetic_cutoff {K L:ℕ}(hKL:K≤L)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)(hz:∀ n>K,ψ n=0)(X:ι→PhysSpace):
    physicalLocalKinetic L (coreElectronicPartial ψ X)=physicalLocalKinetic K (coreElectronicPartial ψ X) := by
  unfold physicalLocalKinetic
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  apply finiteFockEnergy_cutoff hKL
  intro n hn
  unfold coreElectronicPartial jointPartial
  simp [hz n hn] <;> rfl

theorem coreNumber_cutoff {K L:ℕ}(hKL:K≤L)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)(hz:∀ n>K,ψ n=0)(X:ι→PhysSpace):
    unshiftedNumberActual L (fun n z=>ψ n (X,z))=unshiftedNumberActual K (fun n z=>ψ n (X,z)) := by
  unfold unshiftedNumberActual
  symm
  apply Finset.sum_subset (Finset.range_mono hKL)
  intro n hn hnot
  have h:n+1>K:=by simp only [Finset.mem_range] at hnot;omega
  simp [hz _ h,sectorEnergy]

theorem finiteDensity_cutoff {K L:ℕ}(hKL:K≤L)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)(hz:∀ n>K,ψ n=0)(X:ι→PhysSpace)(y:PhysSpace):
    finiteDensityJoint L ψ (X,y)=finiteDensityJoint K ψ (X,y) := by
  unfold finiteDensityJoint finiteFieldDensity
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono hKL)
  intro n hn hnot
  have h:n+1>K:=by simp only [Finset.mem_range] at hnot;omega
  simp [hz _ h,sectorFieldDensity]

theorem originalPhysical_cutoff {K L:ℕ}(hKL:K≤L)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)(hz:∀ n>K,ψ n=0)(X:ι→PhysSpace)(α:ℝ):
    originalPhysicalForm L ψ X α=originalPhysicalForm K ψ X α := by
  unfold originalPhysicalForm
  simp_rw [coreKinetic_cutoff hKL ψ hz,coreNumber_cutoff hKL ψ hz,finiteDensity_cutoff hKL ψ hz,jointFockMass_cutoff hKL ψ hz]

theorem shiftedCore_cutoff {K L:ℕ}(hKL:K≤L)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)(hz:∀ n>K,ψ n=0)(α:ℝ):
    shiftedCorePhysicalForm L ψ α=shiftedCorePhysicalForm K ψ α := by
  unfold shiftedCorePhysicalForm integratedOriginalForm integratedCoreMass
  simp_rw [originalPhysical_cutoff hKL ψ hz,jointFockMass_cutoff hKL ψ hz]

end NeutralFrohlichFock
