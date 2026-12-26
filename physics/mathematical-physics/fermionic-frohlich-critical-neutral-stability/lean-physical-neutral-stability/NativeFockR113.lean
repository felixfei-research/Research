import NativeFockR112

/-! A finite-spin mixed-state fermionic condition, realized by the
actual sector L² wavefunction, survives freezing positions and
normalizing. The remaining ordinary spin-Lieb--Thirring statement
is stated distinctly as a universal analytic theorem, not an
unverified mask-by-mask condition. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ S:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ][Fintype S]

def spinComponentCLM {n:ℕ}(s:S):Lp (EuclideanSpace ℝ S) 2 (ν n)→L[ℝ]Lp ℝ 2 (ν n) :=
  ContinuousLinearMap.compLpL 2 (ν n) (EuclideanSpace.proj s)

def MixedSpeciesFermionic {n q:ℕ}(labels:S→κ→Fin q)(u:(κ→PhysSpace)→Lp (EuclideanSpace ℝ S) 2 (ν n)):Prop :=
  ∀ (s:S)(Y:κ→PhysSpace)(i j:κ),i≠j→labels s i=labels s j→
    spinComponentCLM s (u (Y∘Equiv.swap i j))= -spinComponentCLM s (u Y)

theorem frozen_spin_Lp_fermionic {n q:ℕ}(F:(ι→PhysSpace)×Sector n→FiniteSpinTensor ι q)
    (hF:ContDiff ℝ 1 F)(hc:HasCompactSupport F)(hPauli:SimultaneousFermionic F)
    (σ:Mask ι)(z:AnchorIndex σ→PhysSpace):
    MixedSpeciesFermionic (fun s:ι→Fin q=>fun i:ProbeIndex σ=>s i.1)
      (frozenFreeWave σ (sectorElectronicSlice F hF hc) z) := by
  intro s Y i j hij hsame
  let x:=joinMask σ (z,Y)
  let x':=joinMask σ (z,Y∘Equiv.swap i j)
  let U:=sectorElectronicSlice F hF hc
  change spinComponentCLM s (U x')= -spinComponentCLM s (U x)
  apply Lp.ext
  have h1: (spinComponentCLM s (U x') : Sector n→ℝ)=ᵐ[ν n] (fun t=>F (x',t) s):=by
    unfold spinComponentCLM
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (EuclideanSpace.proj s : FiniteSpinTensor ι q →L[ℝ] ℝ) (U x'),
      (joint_slice_memLp (μ:=ν n) F hF.continuous hc x').coeFn_toLp] with t h1 h2
    change (U x' : Sector n→FiniteSpinTensor ι q) t=F (x',t) at h2
    rw [h1,h2]
    rfl
  have h2: (spinComponentCLM s (U x) : Sector n→ℝ)=ᵐ[ν n] (fun t=>F (x,t) s):=by
    unfold spinComponentCLM
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (EuclideanSpace.proj s : FiniteSpinTensor ι q →L[ℝ] ℝ) (U x),
      (joint_slice_memLp (μ:=ν n) F hF.continuous hc x).coeFn_toLp] with t h1 h2
    change (U x : Sector n→FiniteSpinTensor ι q) t=F (x,t) at h2
    rw [h1,h2]
    rfl
  filter_upwards [h1,h2,Lp.coeFn_neg (spinComponentCLM s (U x))] with t ht1 ht2 ht3
  rw [ht1,ht3]
  change F (x',t) s= -(spinComponentCLM s (U x):Sector n→ℝ) t
  rw [ht2]
  exact frozen_species_fermionic F hPauli σ z s t Y i j hij hsame

theorem mixed_species_scaling {n q:ℕ}(labels:S→κ→Fin q)(u:(κ→PhysSpace)→Lp (EuclideanSpace ℝ S) 2 (ν n))
    (hu:MixedSpeciesFermionic labels u)(c:ℝ):
    MixedSpeciesFermionic labels (fun X=>c•u X) := by
  intro s Y i j hij hs
  simp only [map_smul]
  rw [hu s Y i j hij hs,smul_neg]

/-- Ordinary normalized mixed-state finite-spin kinetic
Lieb--Thirring inequality. It is an explicit external analytic
premise here; this file does not claim that it is in Lean's library.
The extra component labels specify spin assignments; their
ancillary multiplicity is not counted as additional physical spin. -/
def OrdinaryMixedStateSpinLT (κ S:Type*)[Fintype κ][DecidableEq κ][Fintype S]
    (n q:ℕ)(KL:ℝ):Prop :=
  ∀ (labels:S→κ→Fin q)(u:(κ→PhysSpace)→Lp (EuclideanSpace ℝ S) 2 (ν n)),
    ContDiff ℝ 1 u→HasCompactSupport u→MixedSpeciesFermionic labels u→
    (∫ X,‖u X‖^2 ∂particleVolume κ)=1→
    (KL/(q:ℝ)^(2/3:ℝ))*(∫ y,ordinaryParticleDensity u y^(5/3:ℝ))≤
      ∑ i:κ,actualParticleKinetic u i

end NeutralFrohlichFock
