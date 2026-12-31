import GarriguePhysicalGridError
import GarrigueColumnProbabilityCovariance

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 2048
noncomputable section
open scoped ENNReal
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ} {ι:Type*} [Countable ι]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "Y" => PhysicalConfig d N
local notation "P" => PhysicalPoint d
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "V" => complexFermionGraph

instance (Ω:Set X) : InnerProductSpace ℂ (V Ω) := by
  letI : InnerProductSpace ℂ (complexH1HilbertSubspace Ω) := (complexH1HilbertSubspace Ω).innerProductSpace
  exact Submodule.innerProductSpace (𝕜:=ℂ) (V Ω)

theorem euclidean_value_perm (σ:Equiv.Perm (Fin (N+1))) (y:Y) :
    physicalEuclideanCLE.symm (y ∘ σ)=actualPhysicalPermute σ (physicalEuclideanCLE.symm y) := by
  funext i j
  rw [physicalEuclideanCLE_symm_apply,actual_physical_permute_apply,physicalEuclideanCLE_symm_apply]
  rfl

theorem euclidean_value_perm_preserving (σ:Equiv.Perm (Fin (N+1))) :
    MeasurePreserving (fun y:Y=>y ∘ σ) volume volume := by
  let T:=physicalEuclideanCLE (N:=N) (d:=d)
  have h := physicalEuclideanCLE_preserving.comp ((actual_physical_permute_measure (d:=d) σ).comp physicalEuclideanCLE_symm_preserving)
  have he : (fun y:Y=>y ∘ σ)=T ∘ actualPhysicalPermute σ ∘ T.symm := by
    funext y
    change y ∘ σ=T (actualPhysicalPermute σ (T.symm y))
    rw [←euclidean_value_perm,ContinuousLinearEquiv.apply_symm_apply]
  rwa [he]

theorem euclideanFermionValue_probability_symmetric {Ω:Set X} (z:V Ω)
    (σ:Equiv.Perm (Fin (N+1))) :
    (fun y:Y=>‖(euclideanFermionValueCLM Ω z) (y ∘ σ)‖^2)=ᵐ[volume]
      (fun y=>‖(euclideanFermionValueCLM Ω z) y‖^2) := by
  let u := complexFermionValueMap Ω z
  have h : ∀ᵐ x:X ∂volume,u (actualPhysicalPermute σ x)=actualRealPermutationSign σ • u x :=
    (complexFermionValueMap_alternating (N:=N) (d:=d) z) σ
  have hT : ∀ᵐ y:Y ∂volume,u (actualPhysicalPermute σ (physicalEuclideanCLE.symm y))=
      actualRealPermutationSign σ • u (physicalEuclideanCLE.symm y) :=
    (physicalEuclideanCLE_symm_preserving (N:=N) (d:=d)).quasiMeasurePreserving.ae h
  have he : (euclideanFermionValueCLM Ω z:Y→ℂ)=ᵐ[volume] euclideanFermionValue z := by
    rw [euclideanFermionValueCLM_eq]
    exact (euclideanFermionValue_memLp z).coeFn_toLp
  filter_upwards [hT,he,(euclidean_value_perm_preserving (d:=d) σ).quasiMeasurePreserving.ae he] with y hY hy hσ
  change ‖(euclideanFermionValueCLM Ω z) (y ∘ σ)‖^2=‖(euclideanFermionValueCLM Ω z) y‖^2
  rw [hσ,hy]
  change ‖u (physicalEuclideanCLE.symm (y ∘ σ))‖^2=‖u (physicalEuclideanCLE.symm y)‖^2
  rw [euclidean_value_perm]
  rw [hY]
  rcases actual_real_permutation_sign_cases σ with h|h <;> simp [h]

def physicalGraphColumns {Ω:Set X} (p:lp (fun _:ι=>V Ω) 2) : lp (fun _:ι=>L) 2 :=
  hilbertColumnMap («V»:=V Ω) (H:=L) (euclideanFermionValueCLM Ω) p

def physicalColumnDensity {Ω:Set X} (p:lp (fun _:ι=>V Ω) 2) : P→ℝ :=
  physicalOneBodyIntensity volume (columnProbability (physicalGraphColumns p))

theorem physicalColumnProbability_symmetric {Ω:Set X} (p:lp (fun _:ι=>V Ω) 2)
    (σ:Equiv.Perm (Fin (N+1))) :
    (fun y:Y=>columnProbability (physicalGraphColumns p) (y ∘ σ))=ᵐ[volume]
      columnProbability (physicalGraphColumns p) := by
  let a:=physicalGraphColumns p
  have h : ∀ᵐ y:Y ∂volume,∀ i:ι,‖a i (y ∘ σ)‖^2=‖a i y‖^2 :=
    ae_all_iff.mpr fun i=>by
      change ∀ᵐ y:Y ∂volume,‖(euclideanFermionValueCLM Ω (p i)) (y ∘ σ)‖^2=‖(euclideanFermionValueCLM Ω (p i)) y‖^2
      exact euclideanFermionValue_probability_symmetric (p i) σ
  have he:=columnProbability_ae_tsum a
  filter_upwards [h,he,(euclidean_value_perm_preserving (d:=d) σ).quasiMeasurePreserving.ae he] with y hy h1 h2
  change columnProbability a (y ∘ σ)=columnProbability a y
  rw [h2,h1]
  exact tsum_congr hy

theorem physicalColumn_cubeTail {Ω:Set X} (p:lp (fun _:ι=>V Ω) 2)
    (a:P→ℝ) (hρ:physicalColumnDensity p=ᵐ[volume] fun x=>a x^2) (R:ℝ) :
    (∫ y in (configurationCube d N (-R) R)ᶜ,columnProbability (physicalGraphColumns p) y)≤
      ∫ x in (oneBodyCube d (-R) R)ᶜ,a x^2 :=
  configuration_cube_tail_from_own_one_body_density _ (columnProbability_integrable _)
    (fun _=>ENNReal.toReal_nonneg) (physicalColumnProbability_symmetric p) a hρ R

#print axioms euclidean_value_perm_preserving
#print axioms euclideanFermionValue_probability_symmetric
#print axioms physicalColumnProbability_symmetric
#print axioms physicalColumn_cubeTail
end GarrigueFull
