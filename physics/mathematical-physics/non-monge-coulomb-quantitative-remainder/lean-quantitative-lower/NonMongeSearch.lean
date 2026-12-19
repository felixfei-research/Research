import NonMongeQuantitativeLower
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.Sign

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace NonMongeCoulomb

variable {S : Type*} [MeasurableSpace S]
variable {Spin : Type*} [Fintype Spin]

structure FixedMarginalWave {u f : X→ℝ} {dom : Config→Prop}
    (ρ : Measure X) (T : NormalTubeData u f dom) (Spin : Type*) [Fintype Spin] where
  ψ : Spin→Config→ℂ
  grad : Spin→Cartesian→Config→ℂ
  normalized : IsProbabilityMeasure (waveLaw ψ)
  feasibleWave : feasible ρ (waveLaw ψ)
  finiteCoulomb : cost (waveLaw ψ)≠⊤
  measurableDensity : Measurable (amplitudeDensity ψ)
  kineticFinite : Integrable (gradientDensity grad) volume
  mixedFinite : Integrable (fieldCross ψ grad T.field) volume
  fieldFinite : Integrable (fun q => fieldNormSq T.field q*amplitudeDensity ψ q) volume
  divFinite : Integrable T.divW (waveLaw ψ)
  weakFieldIBP : ∫ q, fieldCross ψ grad T.field q = -(∫ q, T.divW q ∂waveLaw ψ)/2

def weakBoson (ψ : Unit→Config→ℂ) : Prop :=
  (∀ᵐ q ∂volume, ψ () (swap₁₂ q)=ψ () q) ∧
  (∀ᵐ q ∂volume, ψ () (swap₂₃ q)=ψ () q)

abbrev SpinHalfTriple := Fin 3 → Fin 2

def weakSpinFermion (ψ : SpinHalfTriple→Config→ℂ) : Prop :=
  (∀ σ, ∀ᵐ q ∂volume, ψ (σ ∘ Equiv.swap (0:Fin 3) 1) (swap₁₂ q) = -ψ σ q) ∧
  (∀ σ, ∀ᵐ q ∂volume, ψ (σ ∘ Equiv.swap (1:Fin 3) 2) (swap₂₃ q) = -ψ σ q)

def physicalSearchValues {u f : X→ℝ} {dom : Config→Prop}
    (ρ : Measure X) (T : NormalTubeData u f dom)
    (stats : (Spin→Config→ℂ)→Prop) (ε : ℝ) : Set ℝ :=
  {y | ∃ w : FixedMarginalWave ρ T Spin, stats w.ψ ∧
      y=(cost (waveLaw w.ψ)).toReal + ε/2 * (∫ q, gradientDensity w.grad q)}

theorem actual_nonmonge_search_quantitative_lower
    (C : Charts S) (μ : Measure S) (D : ContactData C μ)
    (f : X→ℝ) (hm : Measurable f) (hi : Integrable f (target C μ))
    (g₁ g₂ : S→ℝ)
    (h0 : ∀ x, f (C.site 0 x)=0) (h1 : ∀ x, f (C.site 1 x)=g₁ x)
    (h2 : ∀ x, f (C.site 2 x)=0) (h3 : ∀ x, f (C.site 3 x)=g₂ x)
    (h4 : ∀ x, f (C.site 4 x)=0)
    (T : NormalTubeData D.u f (inside C))
    (stats : (Spin→Config→ℂ)→Prop)
    (ε : ℝ) (he : 0<ε) (he1 : ε≤1)
    (hne : (physicalSearchValues (target C μ) T stats ε).Nonempty) :
    (cost (optimalPlan C μ)).toReal + ε^(1/2:ℝ)*branchZ μ g₁ g₂ -
      (T.D+T.P*|branchZ μ g₁ g₂|)*ε^(3/4:ℝ) ≤
      sInf (physicalSearchValues (target C μ) T stats ε) := by
  apply le_csInf hne
  rintro y ⟨w,_hw,rfl⟩
  let h := ε^(1/4:ℝ)
  have hp : 0<h := Real.rpow_pos_of_pos he _
  have hs : h≤1 := Real.rpow_le_one he.le he1 (by norm_num)
  have hpow (n : ℕ) : h^n=ε^((1/4:ℝ)*n) := (Real.rpow_mul_natCast he.le _ _).symm
  have h₂ : h^2=ε^(1/2:ℝ) := by rw [hpow]; norm_num
  have h₃ : h^3=ε^(3/4:ℝ) := by rw [hpow]; norm_num
  have h₄ : h^4=ε := by rw [hpow]; norm_num
  letI : IsProbabilityMeasure (waveLaw w.ψ) := w.normalized
  have hc := actual_nonmonge_lower_for_wave C μ D f hm hi g₁ g₂ h0 h1 h2 h3 h4 T w.ψ w.grad
    w.feasibleWave w.finiteCoulomb w.measurableDensity w.kineticFinite w.mixedFinite
    w.fieldFinite w.divFinite w.weakFieldIBP h hp hs
  simpa only [physicalEnergy,h₂,h₃,h₄] using hc

end NonMongeCoulomb

namespace NonMongeCoulomb
open MeasureTheory Set Metric
open scoped ENNReal

def firstBranchTrace {c : X} {r : ℝ} (C : Charts (BaseBall c r))
    {u f : X→ℝ} (T : NormalTubeData u f (inside C)) (x : BaseBall c r) :=
  T.footTrace (pick 0 1 2 C x)/2

def secondBranchTrace {c : X} {r : ℝ} (C : Charts (BaseBall c r))
    {u f : X→ℝ} (T : NormalTubeData u f (inside C)) (x : BaseBall c r) :=
  T.footTrace (pick 0 3 4 C x)/2

theorem smooth_bump_nonmonge_boson_and_pure_spin_lower
    (c : X) (r : ℝ) (hr : 0<r)
    (C : Charts (BaseBall c r)) (D : ContactData C (central c r))
    (f : X→ℝ) (hm : Measurable f) (hi : Integrable f (target C (central c r)))
    (T : NormalTubeData D.u f (inside C))
    (h0 : ∀ x, f (C.site 0 x)=0) (h1 : ∀ x, f (C.site 1 x)=firstBranchTrace C T x)
    (h2 : ∀ x, f (C.site 2 x)=0) (h3 : ∀ x, f (C.site 3 x)=secondBranchTrace C T x)
    (h4 : ∀ x, f (C.site 4 x)=0)
    (ε : ℝ) (he : 0<ε) (he1 : ε≤1)
    (hb : (physicalSearchValues (target C (central c r)) T weakBoson ε).Nonempty)
    (hf : (physicalSearchValues (target C (central c r)) T weakSpinFermion ε).Nonempty) :
    let ν := central c r
    let Z := branchZ ν (firstBranchTrace C T) (secondBranchTrace C T)
    let L := (cost (optimalPlan C ν)).toReal + ε^(1/2:ℝ)*Z-(T.D+T.P*|Z|)*ε^(3/4:ℝ)
    L ≤ sInf (physicalSearchValues (target C ν) T weakBoson ε) ∧
      L ≤ sInf (physicalSearchValues (target C ν) T weakSpinFermion ε) := by
  letI := central_probability c hr
  constructor
  · exact actual_nonmonge_search_quantitative_lower C (central c r) D f hm hi _ _
      h0 h1 h2 h3 h4 T weakBoson ε he he1 hb
  · exact actual_nonmonge_search_quantitative_lower C (central c r) D f hm hi _ _
      h0 h1 h2 h3 h4 T weakSpinFermion ε he he1 hf

end NonMongeCoulomb
