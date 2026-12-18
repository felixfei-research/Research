import MZRealFixedFlowDraft

open Set
open scoped BigOperators ComplexConjugate
namespace MZResidue.FiniteAuxiliary

set_option maxHeartbeats 1100000

variable {J V : Type*} [Fintype J] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]

private noncomputable def poleCoord (R : J→V→L[ℂ] V) (j : J) :
    PoleState R →L[ℝ] LinearMap.range (R j).toLinearMap :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun j => LinearMap.range (R j).toLinearMap) j

private noncomputable def conjRange (R : J→V→L[ℂ] V) (S : V→L[ℝ] V) (σ : J≃J)
    (hR : ∀ j v,S (R (σ j) v)=R j (S v)) (j : J) :
    (LinearMap.range (R (σ j)).toLinearMap) →L[ℝ] (LinearMap.range (R j).toLinearMap) :=
  (S.comp (((LinearMap.range (R (σ j)).toLinearMap).subtypeL).restrictScalars ℝ)).codRestrict
    ((LinearMap.range (R j).toLinearMap).restrictScalars ℝ) (fun v => by
      obtain ⟨w,hw⟩ := v.property
      change ∃ u : V,R j u=S (v:V)
      exact ⟨S w,(hR j w).symm.trans (congrArg S hw)⟩)

noncomputable def poleConjugation (R : J→V→L[ℂ] V) (S : V→L[ℝ] V) (σ : J≃J)
    (hR : ∀ j v,S (R (σ j) v)=R j (S v)) : PoleState R →L[ℝ] PoleState R :=
  ContinuousLinearMap.pi fun j => (conjRange R S σ hR j).comp (poleCoord R (σ j))

theorem poleConjugation_apply (R : J→V→L[ℂ] V) (S : V→L[ℝ] V) (σ : J≃J) (hR)
    (p : PoleState R) (j : J) : (poleConjugation R S σ hR p j : V)=S (p (σ j)) := rfl

theorem pole_conjugate_involution (R : J→V→L[ℂ] V) (S : V→L[ℝ] V)
    (σ : J≃J) (hR) (hσ : Function.Involutive σ) (hS : Function.Involutive S) :
    Function.Involutive (poleConjugation R S σ hR) := by
  intro p
  funext j
  apply Subtype.ext
  rw [poleConjugation_apply,poleConjugation_apply,hS,hσ]

theorem pole_conjugate_smul (R : J→V→L[ℂ] V) (S : V→L[ℝ] V)
    (σ : J≃J) (hR) (hS : ∀ a : ℂ,∀ v,S (a • v)=star a • S v) (a : ℂ) (p : PoleState R) :
    poleConjugation R S σ hR (a • p)=star a • poleConjugation R S σ hR p := by
  funext j
  apply Subtype.ext
  rw [poleConjugation_apply]
  change S (a • (p (σ j):V))=star a • (poleConjugation R S σ hR p j : V)
  rw [hS,poleConjugation_apply]

theorem poles_generator_conjugates (R : J→V→L[ℂ] V) (ω : J→ℂ) (S : V→L[ℝ] V)
    (σ : J≃J) (hR) (hω : ∀ j,ω (σ j)=star (ω j))
    (hS : ∀ a : ℂ,∀ v,S (a • v)=star a • S v) (p : PoleState R) :
    poleConjugation R S σ hR (poleGenerator R ω p)=
      poleGenerator R ω (poleConjugation R S σ hR p) := by
  funext j
  apply Subtype.ext
  rw [poleConjugation_apply]
  change S (ω (σ j) • (p (σ j):V))=ω j • (poleConjugation R S σ hR p j : V)
  rw [hS,hω,star_star,poleConjugation_apply]

theorem poles_input_conjugates (R : J→V→L[ℂ] V) (S : V→L[ℝ] V)
    (σ : J≃J) (hR : ∀ j v,S (R (σ j) v)=R j (S v)) (v : V) :
    poleConjugation R S σ hR (poleInput R v)=poleInput R (S v) := by
  funext j
  apply Subtype.ext
  rw [poleConjugation_apply]
  exact hR j v

theorem poles_output_conjugates (R : J→V→L[ℂ] V) (S : V→L[ℝ] V)
    (σ : J≃J) (hR) (p : PoleState R) :
    S (poleOutput R p)=poleOutput R (poleConjugation R S σ hR p) := by
  simp only [poleOutput,ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,Submodule.subtypeL_apply,
    map_sum,poleConjugation_apply]
  exact (Equiv.sum_comp σ (fun j => S (p j : V))).symm

#print axioms poles_generator_conjugates
#print axioms poles_output_conjugates
end MZResidue.FiniteAuxiliary
