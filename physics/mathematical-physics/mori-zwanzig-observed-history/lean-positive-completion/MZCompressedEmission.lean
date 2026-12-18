import MZEmissionLag

open scoped BigOperators
open MZCompletion
namespace MZSample

noncomputable def equalWeight (B : ℕ) : Fin B → ℝ := fun _ => 1/(B:ℝ)

theorem compressed_corrected_lag {B n d : ℕ} (hB : 0<B) (π : Labels d → ℝ)
    (hπ : ∑ a,π a=1) (hπ0 : ∀ a,0≤π a) (samples : Fin B → Word n d) :
    ∃ (W : Type) (inst : Fintype W) (src : W → Fin B) (p : W → ℝ),
      letI : Fintype W := inst
      let Q := fun w => corrected π samples (src w)
      let q := softWordLaw p Q
      let q₀ := softWordLaw (equalWeight B) (corrected π samples)
      (Fintype.card W ≤ 1+(n+1)*d+n*d^2) ∧
      (∀ w,0<p w) ∧ (∑ w,p w=1) ∧
      (∀ w i a,0≤Q w i a) ∧ (∀ w i,∑ a,Q w i a=1) ∧
      (∀ i a,massAt id q i a=π a) ∧
      ∀ f g, Centered π f → Centered π g →
        ∀ k, finiteInputLag q π f g k = finiteInputLag q₀ π f g k := by
  classical
  let Q₀ := corrected π samples
  let q₀ := softWordLaw (equalWeight B) Q₀
  obtain ⟨W,inst,src,p,hW,hp,hs,hm⟩ := compressed_samples hB π Q₀
  letI : Fintype W := inst
  let Q := fun w => Q₀ (src w)
  let q := softWordLaw p Q
  have rows₀ : ∀ w i, ∑ a, Q₀ w i a=1 := corrected_row hB π hπ samples
  have rows : ∀ w i, ∑ a, Q w i a=1 := fun w i => rows₀ (src w) i
  have hmass₀ := softWordLaw_appExact hB π hπ hπ0 samples
  change (∑ w,equalWeight B w=1) ∧ (∀ i a,massAt id q₀ i a=π a) at hmass₀
  have hfeat : target q π = target q₀ π := by
    exact (softWordLaw_features p Q π rows).trans (hm.trans
      (softWordLaw_features (equalWeight B) Q₀ π rows₀).symm)
  have hmatch : (∑ w,q w • feature π (id w)) = target q₀ π := hfeat
  refine ⟨W,inst,src,p,hW,hp,hs,fun w => ?_,rows,?_,?_⟩
  · exact corrected_nonnegative hB π hπ0 samples (src w)
  · exact original_marginals id q q₀ π (softWordLaw_total p Q rows hs)
      (softWordLaw_total (equalWeight B) Q₀ rows₀ hmass₀.1) hmass₀.2 hmatch
  · intro f g hf hg k
    unfold finiteInputLag
    split
    · rfl
    split
    · rw [within_preserved id q q₀ π f g hπ hf hg hmatch]
    · rfl

end MZSample
