import MZBernsteinFeedbackDraft
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions

open Set
open scoped BigOperators

namespace MZResidue.FiniteAuxiliary
set_option maxHeartbeats 1200000

variable {J V : Type*} [Fintype J]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]

/-- A rank-minimal equivalent coordinate choice for the pole term:
the input maps to the range by R; the readout includes that range. -/
abbrev PoleState (R : J → V →L[ℂ] V) := ∀ j,LinearMap.range (R j).toLinearMap

noncomputable def poleGenerator (R : J → V →L[ℂ] V) (ω : J→ℂ) :
    PoleState R →L[ℝ] PoleState R :=
  (ContinuousLinearMap.pi fun j => (ω j • ContinuousLinearMap.proj (R := ℂ)
      (φ := fun j => LinearMap.range (R j).toLinearMap) j)).restrictScalars ℝ

noncomputable def poleInput (R : J → V →L[ℂ] V) : V →L[ℝ] PoleState R :=
  (ContinuousLinearMap.pi fun j =>
    (R j).codRestrict (LinearMap.range (R j).toLinearMap) (fun v => ⟨v,rfl⟩)).restrictScalars ℝ

noncomputable def poleOutput (R : J → V →L[ℂ] V) : PoleState R →L[ℝ] V :=
  (∑ j : J,(LinearMap.range (R j).toLinearMap).subtypeL.comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun j => LinearMap.range (R j).toLinearMap) j)).restrictScalars ℝ

noncomputable def poleImpulse (R : J → V →L[ℂ] V) (ω : J→ℂ) (v : V) (t : ℝ) : PoleState R :=
  fun j => Complex.exp (ω j*(t:ℂ)) • poleInput R v j

theorem pole_impulse_derivative (R : J → V →L[ℂ] V) (ω : J→ℂ) (v : V) (t : ℝ) :
    HasDerivAt (poleImpulse R ω v) (poleGenerator R ω (poleImpulse R ω v t)) t := by
  rw [hasDerivAt_pi]
  intro j
  have hd : HasDerivAt (fun s : ℝ => (s:ℂ)) (1:ℂ) t := by
    simpa using Complex.ofRealCLM.hasDerivAt
  have hh := ((hd.const_mul (ω j)).cexp).smul_const (poleInput R v j)
  convert hh using 1
  simp [poleGenerator,poleImpulse,smul_smul,mul_comm]

theorem pole_impulse_zero (R : J → V →L[ℂ] V) (ω : J→ℂ) (v : V) :
    poleImpulse R ω v 0 = poleInput R v := by
  funext j
  simp [poleImpulse]

theorem exact_pole_kernel (R : J → V →L[ℂ] V) (ω : J→ℂ) (v : V) (t : ℝ) (ht : 0≤t) :
    memoryFeedbackKernel (poleGenerator R ω) (poleInput R) (poleOutput R) t v =
    ∑ j : J,Complex.exp (ω j*(t:ℂ)) • (R j v) := by
  have hz := duhamel (poleGenerator R ω) (poleImpulse R ω v) (fun _=>0) t ht
    (fun s _ => by simpa using pole_impulse_derivative R ω v s) continuousOn_const
  have he : flow (poleGenerator R ω) t (poleInput R v)=poleImpulse R ω v t := by
    simpa [pole_impulse_zero] using hz.symm
  dsimp only [memoryFeedbackKernel,ContinuousLinearMap.comp_apply]
  rw [he]
  simp [poleImpulse,poleInput,poleOutput,ContinuousLinearMap.sum_apply]

theorem pole_state_finrank (R : J → V →L[ℂ] V) :
    Module.finrank ℂ (PoleState R) =
      ∑ j : J,Module.finrank ℂ (LinearMap.range (R j).toLinearMap) := by
  exact Module.finrank_pi_fintype ℂ

#print axioms exact_pole_kernel
#print axioms pole_state_finrank

end MZResidue.FiniteAuxiliary
