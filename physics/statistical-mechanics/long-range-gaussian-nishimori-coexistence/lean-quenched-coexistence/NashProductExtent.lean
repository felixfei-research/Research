import NashConditionalLimit
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Data.Finset.Preimage
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence

private def sumCoord (I J : Type*) : I ⊕ J → Type := fun x=>Sum.elim (fun _=>ℝ) (fun _=>Bool) x
private instance (I J : Type*) (x : I ⊕ J) : MeasurableSpace (sumCoord I J x) := by
  cases x
  · exact inferInstanceAs (MeasurableSpace ℝ)
  · exact inferInstanceAs (MeasurableSpace Bool)

def restrictProduct {I J : Type*} (U : Finset I) (V : Finset J)
    (x : (I→ℝ)×(J→Bool)) : (U→ℝ)×(V→Bool) := (U.restrict x.1,V.restrict x.2)

lemma restrictProduct_measurable {I J : Type*} (U : Finset I) (V : Finset J) :
    Measurable (restrictProduct U V) :=
  (measurable_pi_lambda _ (fun _=>(measurable_pi_apply _).comp measurable_fst)).prodMk
    (measurable_pi_lambda _ (fun _=>(measurable_pi_apply _).comp measurable_snd))

lemma finite_restrict_product_unique {I J : Type*} (μ ν : Measure ((I→ℝ)×(J→Bool)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : ∀ (U : Finset I) (V : Finset J),μ.map (restrictProduct U V)=ν.map (restrictProduct U V)) :
    μ=ν := by
  let e : (∀ p : I⊕J,sumCoord I J p) ≃ᵐ ((I→ℝ)×(J→Bool)) :=
    MeasurableEquiv.sumPiEquivProdPi (sumCoord I J)
  let μ' := μ.map e.symm
  let ν' := ν.map e.symm
  let m (K : Finset (I⊕J)) := μ'.map K.restrict
  haveI (K : Finset (I⊕J)) : IsFiniteMeasure (m K) := inferInstance
  have mp : IsProjectiveLimit μ' m := fun _=>rfl
  have np : IsProjectiveLimit ν' m := by
    intro K
    let U := K.preimage (Sum.inl : I→I⊕J) Sum.inl_injective.injOn
    let V := K.preimage (Sum.inr : J→I⊕J) Sum.inr_injective.injOn
    let u (x : I) (h : Sum.inl x∈K) : U := ⟨x,Finset.mem_preimage.mpr h⟩
    let v (y : J) (h : Sum.inr y∈K) : V := ⟨y,Finset.mem_preimage.mpr h⟩
    let F (x : (U→ℝ)×(V→Bool)) (p : K) : sumCoord I J p.val := by
      rcases p with ⟨p,h⟩
      cases p with
      | inl i => exact x.1 (u i h)
      | inr j => exact x.2 (v j h)
    have hF : Measurable F := by
      apply measurable_pi_lambda
      intro p
      obtain ⟨p,h⟩ := p
      cases p
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact (measurable_pi_apply _).comp measurable_snd
    have JF : K.restrict ∘ e.symm = F ∘ restrictProduct U V := by
      funext x p
      obtain ⟨p,h⟩ := p
      cases p <;> rfl
    have mk : Measurable (K.restrict : (∀ p : I⊕J, sumCoord I J p)→_) :=
      measurable_pi_lambda _ fun _=>measurable_pi_apply _
    change (ν.map e.symm).map K.restrict=(μ.map e.symm).map K.restrict
    rw [Measure.map_map mk e.symm.measurable, Measure.map_map mk e.symm.measurable, JF,
      ← Measure.map_map hF (restrictProduct_measurable U V),
      ← Measure.map_map hF (restrictProduct_measurable U V), H U V]
  exact e.symm.map_measurableEquiv_injective (mp.unique np)

end NishimoriCoexistence
