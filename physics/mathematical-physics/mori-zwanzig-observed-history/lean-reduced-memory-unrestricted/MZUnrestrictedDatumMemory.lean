import MZUnrestrictedDatumActual

open Set Filter MeasureTheory MZResidue
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def memoryResidual (R : Friction → V →L[ℂ] V) (a : Friction) : (V×V) →L[ℂ] V :=
  (R a).comp (((a.1:ℂ) • ContinuousLinearMap.fst ℂ V V) + ContinuousLinearMap.snd ℂ V V) -
    ContinuousLinearMap.fst ℂ V V

def memoryGraph (R : Friction → V →L[ℂ] V) (a : Friction) : Submodule ℂ (V×V) :=
  LinearMap.ker ((memoryResidual R a).toLinearMap)

theorem memoryGraph_mem {R : Friction → V →L[ℂ] V} {a : Friction} {x y : V} :
    (x,y)∈memoryGraph R a ↔ R a ((a.1:ℂ) • x+y)=x := sub_eq_zero

def ReadoutIdentity (R : Friction → V →L[ℂ] V) : Prop :=
  ∀ a b f,R a f-R b f=((b.1-a.1:ℝ):ℂ) • R a (R b f)

theorem memoryGraph_param {R : Friction → V →L[ℂ] V} (hR : ReadoutIdentity R)
    (a b : Friction) : memoryGraph R a=memoryGraph R b := by
  have step (a b : Friction) (x y : V) (h : R a ((a.1:ℂ) • x+y)=x) : R b ((b.1:ℂ) • x+y)=x := by
    let f := (a.1:ℂ) • x+y
    have hF : (b.1:ℂ) • x+y=f+((b.1-a.1:ℝ):ℂ) • x := by
      dsimp [f]
      push_cast
      rw [sub_smul]
      abel
    have he := hR b a f
    change R a f=x at h
    rw [h] at he
    rw [hF,map_add,map_smul]
    push_cast at he ⊢
    have hh : ((b.1:ℂ)-(a.1:ℂ)) • R b x = -(((a.1:ℂ)-(b.1:ℂ)) • R b x) := by
      rw [←neg_smul,neg_sub]
    rw [hh,←he]
    abel
  ext ⟨x,y⟩
  simp only [memoryGraph_mem]
  exact ⟨step a b x y,step b a x y⟩

def maxAccretiveGraph (G : Submodule ℂ (V×V)) : Prop :=
  (∀ p∈G,0≤(inner ℂ p.1 p.2).re) ∧
  ∀ G' : Submodule ℂ (V×V), G≤G' → (∀ p∈G',0≤(inner ℂ p.1 p.2).re) → G'=G

theorem actual_resolvents_closed_maximal_accretive_graph
    (R : Friction → V →L[ℂ] V) (hR : ReadoutIdentity R)
    (hN : ∀ a v,‖R a v‖≤a.1⁻¹*‖v‖)
    (hS : ∀ v, Tendsto (fun x : ℝ=>((datumFriction x).1:ℂ) • R (datumFriction x) v)
      atTop (𝓝 v)) :
    ∃ G : Submodule ℂ (V×V), IsClosed (G:Set (V×V)) ∧
      (∀ a x y,(x,y)∈G ↔ R a ((a.1:ℂ) • x+y)=x) ∧
      (∀ a,Function.Injective (R a)) ∧
      (∀ x y z,(x,y)∈G → (x,z)∈G → y=z) ∧
      Dense {x | ∃ y,(x,y)∈G} ∧ maxAccretiveGraph G := by
  let one : Friction := ⟨1,by norm_num⟩
  let G := memoryGraph R one
  have hm (a : Friction) (x y : V) : (x,y)∈G ↔ R a ((a.1:ℂ) • x+y)=x := by
    change (x,y)∈memoryGraph R one ↔ _
    rw [memoryGraph_param hR one a]
    exact memoryGraph_mem
  have hInj (a : Friction) : Function.Injective (R a) := by
    intro x y he
    have hz : R a (x-y)=0 := by simp [map_sub,he]
    have hzero (b : Friction) : R b (x-y)=0 := by
      simpa [hz] using hR b a (x-y)
    have hl := hS (x-y)
    simp only [hzero,smul_zero] at hl
    exact sub_eq_zero.mp (tendsto_nhds_unique hl tendsto_const_nhds)
  refine ⟨G,?_,hm,hInj,?_,?_,?_⟩
  · change IsClosed (((memoryResidual R one : (V×V) → V) ⁻¹' {0}))
    exact isClosed_singleton.preimage (memoryResidual R one).continuous
  · intro x y z hy hz
    exact add_left_cancel (hInj one (((hm _ _ _).mp hy).trans ((hm _ _ _).mp hz).symm))
  · intro x
    apply mem_closure_of_tendsto (hS x)
    exact Filter.Eventually.of_forall fun t => by
      let a := datumFriction t
      let v := (a.1:ℂ) • R a x
      refine ⟨(a.1:ℂ) • x-(a.1:ℂ) • v, ?_⟩
      apply (hm a _ _).mpr
      rw [show (a.1:ℂ) • v + ((a.1:ℂ) • x-(a.1:ℂ) • v)=(a.1:ℂ) • x by abel,map_smul]
  · have hAcc (p : V×V) (hp : p∈G) : 0≤(inner ℂ p.1 p.2).re := by
      rcases p with ⟨x,y⟩
      change 0≤(inner ℂ x y).re
      have hsq (ρ : ℝ) (hρ : 0<ρ) :
          0≤2*ρ*(inner ℂ x y).re+‖y‖^2 := by
        let a : Friction := ⟨ρ,hρ⟩
        have h := hN a ((ρ:ℂ) • x+y)
        rw [(hm a x y).mp hp] at h
        have hle : ρ*‖x‖≤‖(ρ:ℂ) • x+y‖ := by
          have hh := mul_le_mul_of_nonneg_left h hρ.le
          change ρ*‖x‖≤ρ*(ρ⁻¹*‖(ρ:ℂ) • x+y‖) at hh
          rwa [←mul_assoc,mul_inv_cancel₀ hρ.ne',one_mul] at hh
        have h := pow_le_pow_left₀ (mul_nonneg hρ.le (norm_nonneg x)) hle 2
        rw [norm_add_sq (𝕜:=ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs,abs_of_pos hρ,
          inner_smul_left,Complex.conj_ofReal] at h
        change _ ≤ (ρ*‖x‖)^2 + 2*((ρ:ℂ)*inner ℂ x y).re+‖y‖^2 at h
        rw [Complex.re_ofReal_mul] at h
        nlinarith
      by_contra! hneg
      let ρ := (‖y‖^2+1)/(-2*(inner ℂ x y).re)
      have hp : 0<ρ := div_pos (by positivity) (by linarith)
      have he : 2*ρ*(inner ℂ x y).re=-(‖y‖^2+1) := by
        dsimp [ρ]
        field_simp
        <;> ring_nf
        <;> simp [mul_inv_cancel₀ hneg.ne]
      linarith [hsq ρ hp]
    refine ⟨hAcc,?_⟩
    intro G' hin hG'
    apply le_antisymm _ hin
    rintro ⟨x,y⟩ hxy
    let v := R one (x+y)
    have hv : (v,x+y-v)∈G := by
      apply (hm one _ _).mpr
      change R one ((1:ℂ) • v+(x+y-v))=v
      rw [one_smul,show v+(x+y-v)=x+y by abel]
    have hz := hG' _ (G'.sub_mem hxy (hin hv))
    change 0≤(inner ℂ (x-v) (y-(x+y-v))).re at hz
    rw [show y-(x+y-v)=-(x-v) by abel,inner_neg_right,Complex.neg_re,neg_nonneg] at hz
    have he : x=v := sub_eq_zero.mp ((re_inner_self_nonpos (𝕜:=ℂ)).mp hz)
    have hy : x+y-v=y := by rw [←he]; abel
    rwa [hy,←he] at hv

#print axioms actual_resolvents_closed_maximal_accretive_graph

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The actual reduced memory/drift of §4.3 is a closed single-valued dense maximal
accretive graph on finite-time Bochner histories. No instantaneous operator on E. -/
theorem actual_reduced_memory_maximal_accretive
    (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
    (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ z,‖U t z‖≤‖z‖) (T : ℝ) (hT : 0<T) :
    let W := HorizonL2 (Kᗮ : Type _) T
    ∃ A : ClosedFeedbackFamily U (J K) T (0:H),
    ∃ G : Submodule ℂ (W×W), IsClosed (G:Set (W×W)) ∧
      (∀ a x y,(x,y)∈G ↔ A.R a ((a.1:ℂ) • x+y)=x) ∧
      (∀ a,Function.Injective (A.R a)) ∧
      (∀ x y z,(x,y)∈G → (x,z)∈G → y=z) ∧
      Dense {x | ∃ y,(x,y)∈G} ∧ maxAccretiveGraph G := by
  have hLd := actual_feedback_dissipative L U hgen hU hc
  obtain ⟨A⟩ := closedFeedbackFamily_nonempty K L U hgen hU hc T (0:K)
  have Az : ClosedFeedbackFamily U (J K) T (0:H) := by simpa only [Submodule.coe_zero] using A
  refine ⟨Az,?_⟩
  apply actual_resolvents_closed_maximal_accretive_graph Az.R
  · exact closedFeedbackFamily.resolvent_identity hT hgen hLd Az
  · exact Az.boundR
  · intro v
    exact closedFeedbackFamily.tendsto_scaled_resolvent hT L hLd hU.1 hc hU.2.2 hU.2.1
      Az v datumFriction_tendsto

#print axioms actual_reduced_memory_maximal_accretive
end MZFeedbackUnrestricted
