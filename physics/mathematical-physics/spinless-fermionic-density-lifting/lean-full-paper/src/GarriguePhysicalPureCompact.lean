import GarriguePhysicalColumnGrid
import GarrigueColumnDensityLimit
import GarrigueClosedGraphEnergyLimit

set_option maxHeartbeats 4000000
noncomputable section
open scoped ENNReal BigOperators Topology
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ}
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "Y" => PhysicalConfig d N
local notation "P" => PhysicalPoint d
local notation "I" => PhysicalAxis d N
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "V" => complexFermionGraph

def pureGraphDensity {Ω:Set X} (z:V Ω) : P→ℝ :=
  actualComplexPhysicalDensity (euclideanFermionValue z)

theorem euclideanFermion_antisymmetric {Ω:Set X} (z:V Ω) :
    complexSpinlessAntisymmetric (euclideanFermionValue z) := by
  intro σ
  let u := complexFermionValueMap Ω z
  have h:∀ᵐ x:X ∂volume,u (actualPhysicalPermute σ x)=actualRealPermutationSign σ • u x :=
    complexFermionValueMap_alternating z σ
  have he:∀ᵐ y:Y ∂volume,u (actualPhysicalPermute σ (physicalEuclideanCLE.symm y))=
      actualRealPermutationSign σ • u (physicalEuclideanCLE.symm y) :=
    (physicalEuclideanCLE_symm_preserving (N:=N) (d:=d)).quasiMeasurePreserving.ae h
  filter_upwards [he] with y hy
  change u (physicalEuclideanCLE.symm (y∘σ))=((Equiv.Perm.sign σ:ℤ):ℂ)*u (physicalEuclideanCLE.symm y)
  rw [euclidean_value_perm,hy]
  -- permutation sign definition
  rfl

theorem physicalPure_strong {Ω:Set X} (p:ℕ→V Ω)
    (a:ℕ→P→ℝ) (a₀:P→ℝ) (hMeas:∀ n,Measurable (a n)) (hMeas₀:Measurable a₀)
    (hI:∀ n,Integrable (fun x=>a n x^2) volume) (hI₀:Integrable (fun x=>a₀ x^2) volume)
    (hρ:∀ n,pureGraphDensity (p n)=ᵐ[volume] fun x=>a n x^2)
    (hConv:Tendsto (fun n=>∫ x,(a n x-a₀ x)^2) atTop (𝓝 0))
    (B:ℝ) (hB0:0≤B) (hB:∀ n,physicalKinetic (p n)≤B)
    (hm:∀ n,‖euclideanFermionValueCLM Ω (p n)‖^2=1) :
    ∃ v:L,∃ φ:ℕ→ℕ,StrictMono φ ∧ Tendsto (fun n=>euclideanFermionValueCLM Ω (p (φ n))) atTop (𝓝 v) := by
  let u n:=euclideanFermionValue (p n)
  have hU n:Measurable (u n) := (Lp.stronglyMeasurable (complexFermionValueMap Ω (p n))).measurable.comp physicalEuclideanCLE.symm.continuous.measurable
  have hUL n:=euclideanFermionValue_memLp (p n)
  have hUI n:Integrable (complexConfigurationProbability (u n)) volume := by
    change Integrable (fun y=>Complex.normSq (u n y)) volume
    simp_rw [Complex.normSq_eq_norm_sq]
    exact (memLp_two_iff_integrable_sq_norm (hUL n).aestronglyMeasurable).mp (hUL n)
  let g k i:=euclideanFermionJet (p k) i
  have hg k i:Measurable (g k i) ∧ Integrable (complexConfigurationProbability (g k i)) volume ∧
      complexPhysicalWeakDerivative i (u k) (g k i) := by
    refine ⟨(Lp.stronglyMeasurable (complexFermionJetMap Ω i (p k))).measurable.comp physicalEuclideanCLE.symm.continuous.measurable,?_,physical_fermion_complex_weak (p k) i⟩
    have hL:=euclideanFermionJet_memLp (p k) i
    change Integrable (fun y=>Complex.normSq (g k i y)) volume
    simp_rw [Complex.normSq_eq_norm_sq]
    exact (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
  have hm' k:(∫ y,complexConfigurationProbability (u k) y)≤1 := by
    have hE:(euclideanFermionValueCLM Ω (p k):Y→ℂ)=ᵐ[volume] u k := by
      rw [euclideanFermionValueCLM_eq]
      exact (hUL k).coeFn_toLp
    rw [show (∫ y,complexConfigurationProbability (u k) y)=(∫ y,‖euclideanFermionValueCLM Ω (p k) y‖^2) from
      integral_congr_ae (hE.symm.mono fun x hx=>by simp [complexConfigurationProbability,Function.comp_apply,Complex.normSq_eq_norm_sq,hx]),
      Lp_square_integral_real,hm k]
  have hG k:(∑ i:I,∫ y,complexConfigurationProbability (g k i) y)≤B := by
    change (∑ i:I,∫ y,Complex.normSq (euclideanFermionJet (p k) i y))≤B
    simp_rw [Complex.normSq_eq_norm_sq]
    simp_rw [euclideanFermionJet_integral]
    exact hB k
  obtain ⟨ψ,hψ,hψI,φ,hφ,hT⟩:=complex_pure_strong_subsequence_from_density_roots_and_actual_kinetic
    u hU hUI (fun n=>euclideanFermion_antisymmetric (p n)) a a₀ hMeas hMeas₀ hI hI₀ hρ hConv g hg 1 B hB0 hm' hG
  have hψL:=actual_complex_power_memLp ψ hψ hψI
  refine ⟨hψL.toLp ψ,φ,hφ,?_⟩
  have hT':Tendsto (fun k=>∫ y,‖u (φ k) y-ψ y‖^2) atTop (𝓝 0) := by simpa only [Complex.normSq_eq_norm_sq] using hT
  have hS:=actual_square_norm_conv_to_strongLp (fun k=>u (φ k)) ψ (fun k=>hUL (φ k)) hψL hT'
  exact hS.congr fun n=>(euclideanFermionValueCLM_eq (p (φ n))).symm

#print axioms euclideanFermion_antisymmetric
#print axioms physicalPure_strong
end GarrigueFull
