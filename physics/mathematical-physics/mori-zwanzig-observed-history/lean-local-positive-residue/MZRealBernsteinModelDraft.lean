import MZRealPairedPolesDraft

open Set
open scoped BigOperators ComplexConjugate
namespace MZResidue.FiniteAuxiliary

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000

variable {J V : Type*} [Fintype J] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]

noncomputable def chainConjugation (S : V→L[ℝ] V) (n : ℕ) :
    (Fin (n+1)→V) →L[ℝ] (Fin (n+1)→V) :=
  ContinuousLinearMap.pi fun j => S.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => V) j)

theorem chain_conj_apply (S : V→L[ℝ] V) (n : ℕ) (v : Fin (n+1)→V) (j : Fin (n+1)) :
    chainConjugation S n v j = S (v j) := rfl

theorem chain_generator_conjugates (S : V→L[ℝ] V) (β : ℝ) (n : ℕ) (v : Fin (n+1)→V) :
    chainConjugation S n (Bernstein.chainGenerator β n v)=
      Bernstein.chainGenerator β n (chainConjugation S n v) := by
  funext j
  by_cases hj : j.val<n <;> simp [chain_conj_apply,Bernstein.chainGenerator,
    Bernstein.coord_apply,hj,map_sub,map_smul]

theorem chain_input_conjugates (S : V→L[ℝ] V) (n : ℕ) (v : V) :
    chainConjugation S n (Bernstein.chainInput n v)=Bernstein.chainInput n (S v) := by
  funext j
  by_cases hj : j.val=n <;> simp [chain_conj_apply,Bernstein.chainInput,hj]

theorem chain_output_conjugates (S : V→L[ℝ] V) (n : ℕ) (T : ℝ→V→L[ℂ] V)
    (hT : ∀ (j : Fin (n+1)) v,S (T (bernstein.z j) v)=T (bernstein.z j) (S v)) (v : Fin (n+1)→V) :
    S (Bernstein.chainOutput n (fun s => (T s).restrictScalars ℝ) v)=
      Bernstein.chainOutput n (fun s => (T s).restrictScalars ℝ) (chainConjugation S n v) := by
  simp only [Bernstein.chainOutput,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
    Bernstein.coord_apply,ContinuousLinearMap.coe_restrictScalars',map_sum,hT,chain_conj_apply]

noncomputable def modelConjugation (R : J → V→L[ℂ] V) (S : V→L[ℝ] V) (σ : J≃J)
    (hR : ∀ j v,S (R (σ j) v)=R j (S v)) (n : ℕ) :
    BernsteinState R n →L[ℝ] BernsteinState R n :=
  let W := PoleState R × (Fin (n+1)→V)
  (S.comp (ContinuousLinearMap.fst ℝ V W)).prod
    (((poleConjugation R S σ hR).comp (ContinuousLinearMap.fst ℝ (PoleState R) (Fin (n+1)→V))).prod
      ((chainConjugation S n).comp (ContinuousLinearMap.snd ℝ (PoleState R) (Fin (n+1)→V))) |>.comp
      (ContinuousLinearMap.snd ℝ V W))

theorem model_conj_apply (R : J → V→L[ℂ] V) (S : V→L[ℝ] V) (σ : J≃J) (hR) (n : ℕ)
    (x : BernsteinState R n) :
    modelConjugation R S σ hR n x =
      (S x.1,poleConjugation R S σ hR x.2.1,chainConjugation S n x.2.2) := rfl

theorem model_conj_involution (R : J→V→L[ℂ] V) (S : V→L[ℝ] V) (σ : J≃J) (hR)
    (hσ : Function.Involutive σ) (hS : Function.Involutive S) (n : ℕ) :
    Function.Involutive (modelConjugation R S σ hR n) := by
  intro x
  rcases x with ⟨v,p,c⟩
  simp only [model_conj_apply]
  apply Prod.ext
  · exact hS v
  · apply Prod.ext
    · exact pole_conjugate_involution R S σ hR hσ hS p
    · funext j
      change chainConjugation S n (chainConjugation S n c) j=c j
      rw [chain_conj_apply,chain_conj_apply,hS]

theorem model_conj_smul (R : J→V→L[ℂ] V) (S : V→L[ℝ] V) (σ : J≃J) (hR)
    (hS : ∀ a : ℂ,∀ v,S (a • v)=star a • S v) (n : ℕ) (a : ℂ) (x : BernsteinState R n) :
    modelConjugation R S σ hR n (a • x)=star a • modelConjugation R S σ hR n x := by
  rcases x with ⟨v,p,c⟩
  simp only [Prod.smul_mk,model_conj_apply,Prod.fst,Prod.snd,hS,pole_conjugate_smul R S σ hR hS]
  congr 2
  funext j
  simp only [chain_conj_apply,Pi.smul_apply,hS]

theorem model_generator_preserves_conjugation (D : V→L[ℂ] V) (R : J→V→L[ℂ] V)
    (ω : J→ℂ) (S : V→L[ℝ] V) (σ : J≃J)
    (hR : ∀ j v,S (R (σ j) v)=R j (S v)) (hω : ∀ j,ω (σ j)=star (ω j))
    (hS : ∀ a : ℂ,∀ v,S (a • v)=star a • S v) (hD : ∀ v,S (D v)=D (S v))
    (β : ℝ) (n : ℕ) (T : ℝ → V→L[ℂ] V) (hT : ∀ (j : Fin (n+1)) v,S (T (bernstein.z j) v)=T (bernstein.z j) (S v)) (x : BernsteinState R n) :
    modelConjugation R S σ hR n (modelGenerator D R ω β n T x)=
      modelGenerator D R ω β n T (modelConjugation R S σ hR n x) := by
  rcases x with ⟨v,p,c⟩
  simp only [model_conj_apply,Prod.fst,Prod.snd,modelGenerator,feedbackGenerator,bernsteinInput,
    bernsteinOutput,bernsteinHidden,parallelGenerator,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars']
  apply Prod.ext
  · change S (D v-(poleOutput R p+Bernstein.chainOutput n
      (fun s => (T s).restrictScalars ℝ) c)) =
        D (S v)-(poleOutput R (poleConjugation R S σ hR p)+Bernstein.chainOutput n
          (fun s => (T s).restrictScalars ℝ) (chainConjugation S n c))
    rw [map_sub,map_add,hD,poles_output_conjugates,chain_output_conjugates S n T hT]
  · apply Prod.ext
    · change poleConjugation R S σ hR (poleInput R v+poleGenerator R ω p) =
        poleInput R (S v)+poleGenerator R ω (poleConjugation R S σ hR p)
      rw [map_add,poles_input_conjugates,poles_generator_conjugates R ω S σ hR hω hS]
    · change chainConjugation S n (Bernstein.chainInput n v+Bernstein.chainGenerator β n c) =
        Bernstein.chainInput n (S v)+Bernstein.chainGenerator β n (chainConjugation S n c)
      rw [map_add,chain_input_conjugates,chain_generator_conjugates]

/-- The actual real autonomous model from the paired residues and real
Bernstein samples has the same real state count and the identical
trajectory on all real resolved initial states. -/
theorem actual_real_bernstein_model (D : V→L[ℂ] V) (R : J→V→L[ℂ] V)
    (ω : J→ℂ) (S : V→L[ℝ] V) (σ : J≃J)
    (hR : ∀ j v,S (R (σ j) v)=R j (S v)) (hω : ∀ j,ω (σ j)=star (ω j))
    (hσ : Function.Involutive σ) (hSi : Function.Involutive S)
    (hS : ∀ a : ℂ,∀ v,S (a • v)=star a • S v) (hD : ∀ v,S (D v)=D (S v))
    (β : ℝ) (n : ℕ) (T : ℝ → V→L[ℂ] V) (hT : ∀ (j : Fin (n+1)) v,S (T (bernstein.z j) v)=T (bernstein.z j) (S v)) :
    let 𝕁 := modelConjugation R S σ hR n
    let A := modelGenerator D R ω β n T
    ∃ Ar : fixedReal 𝕁 →L[ℝ] fixedReal 𝕁,
      Module.finrank ℝ (fixedReal 𝕁)=Module.finrank ℂ V+
        (∑ j : J,Module.finrank ℂ (LinearMap.range (R j).toLinearMap))+(n+1)*Module.finrank ℂ V ∧
      ∃ input : fixedReal S → fixedReal 𝕁,∀ v : fixedReal S,∀ t≥0,
        (input v : BernsteinState R n) = ((v:V),0) ∧
        (flow Ar t (input v) : BernsteinState R n)=flow A t ((v:V),0) ∧
        S ((flow A t ((v:V),0)).1)=(flow A t ((v:V),0)).1 := by
  intro 𝕁 A
  have hAJ := model_generator_preserves_conjugation D R ω S σ hR hω hS hD β n T hT
  let Ar := restrictRealFlowGenerator 𝕁 A hAJ
  refine ⟨Ar,?_,?_⟩
  · rw [fixed_real_dimension 𝕁 (model_conj_smul R S σ hR hS n)
        (model_conj_involution R S σ hR hσ hSi n),bernstein_state_finrank]
  let input (v : fixedReal S) : fixedReal 𝕁 :=
    ⟨((v:V),0),by
      change modelConjugation R S σ hR n ((v:V),0)=((v:V),0)
      have hf : S (v:V)=v := v.property
      rw [model_conj_apply]
      change (S (v:V),poleConjugation R S σ hR 0,chainConjugation S n 0)=((v:V),0)
      simp [hf]⟩
  refine ⟨input,?_⟩
  intro v t ht
  have he : (flow Ar t (input v) : BernsteinState R n)=flow A t ((v:V),0) :=
    restricted_real_flow 𝕁 A hAJ (input v) t ht
  refine ⟨rfl,he,?_⟩
  have hf := (flow Ar t (input v)).property
  change 𝕁 (flow Ar t (input v) : BernsteinState R n)=(flow Ar t (input v) : BernsteinState R n) at hf
  rw [he] at hf
  exact congrArg Prod.fst hf

#print axioms actual_real_bernstein_model
end MZResidue.FiniteAuxiliary
