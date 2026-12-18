import FA1FRingTensorEnergy
open scoped BigOperators
noncomputable section
namespace FA1FLine
attribute [local instance] Classical.propDecidable

private lemma ring_mean_transport (q : ℝ) (l : ℤ) (r k : ℕ)
    (f : CyclicLayout (4*(ringQuarter r k:ℤ)) l→ℝ) :
    finMean (conditionedBernWeight q (allBlocksNonempty (equalRingBlock l r : Fin k→_))) f =
      finMean (flatProductWeight q) (f ∘ (ringBlockArrayEquiv l r k).symm) := by
  unfold finMean
  rw [←((ringBlockArrayEquiv l r k).symm).sum_comp]
  simp only [actual_ring_conditioned_is_block_product,Equiv.apply_symm_apply,
    Function.comp_apply,flatProductWeight]

private lemma ring_var_transport (q : ℝ) (l : ℤ) (r k : ℕ)
    (f : CyclicLayout (4*(ringQuarter r k:ℤ)) l→ℝ) :
    finVar (conditionedBernWeight q (allBlocksNonempty (equalRingBlock l r : Fin k→_))) f =
      finVar (flatProductWeight q) (f ∘ (ringBlockArrayEquiv l r k).symm) := by
  unfold finVar
  rw [ring_mean_transport,ring_mean_transport]
  rfl

private lemma ring_entropy_transport (q : ℝ) (l : ℤ) (r k : ℕ)
    (f : CyclicLayout (4*(ringQuarter r k:ℤ)) l→ℝ) :
    finEntropy (conditionedBernWeight q (allBlocksNonempty (equalRingBlock l r : Fin k→_)))
        (fun x=>(f x)^2) =
      finEntropy (flatProductWeight q) (fun x=>(f ((ringBlockArrayEquiv l r k).symm x))^2) := by
  unfold finEntropy
  simp only [ring_mean_transport]
  rfl

private theorem actual_ring_transferred_functional_inequalities {q : ℝ} (hq : 0<q) (hQ : q<1)
    (compare : NamedFiniteEntropyVariance) (tensor : NamedFiniteTensorization)
    {γ : ℝ} (hγ : 0<γ)
    (gap : ∀ (w : ℕ), 1<w → ∀ f : (Fin w→Bool)→ℝ,
      γ*finVar (flatWeight q w) f≤gatedDirichlet q flatNonempty flatEnabled f)
    (l : ℤ) (r k : ℕ) (hm : 0<4*(ringQuarter r k:ℤ)) :
    let S := allBlocksNonempty (equalRingBlock l r : Fin k→_)
    let α := (4+2*((blockWidth r:ℝ)*(-Real.log (min q (1-q)))))/γ
    (∀ f,γ*finVar (conditionedBernWeight q S) f≤gatedDirichlet q S (ringEnabled hm) f) ∧
    (∀ f,finEntropy (conditionedBernWeight q S) (fun x=>(f x)^2)≤
      α*gatedDirichlet q S (ringEnabled hm) f) := by
  dsimp only
  let π := flatWeight q (blockWidth r)
  let S := allBlocksNonempty (equalRingBlock l r : Fin k→_)
  let α := (4+2*((blockWidth r:ℝ)*(-Real.log (min q (1-q)))))/γ
  have ha : 0<α := div_pos (by
    have h : 0≤-Real.log (min q (1-q)) := neg_nonneg.mpr
      (Real.log_nonpos (lt_min hq (by linarith)).le ((min_le_left _ _).trans hQ.le))
    positivity) hγ
  have hw : 1<blockWidth r := by unfold blockWidth; omega
  have H0 : ∃ z : Fin (blockWidth r)→Bool,flatNonempty z :=
    ⟨fun _=>true,⟨⟨0,by omega⟩,rfl⟩⟩
  have hπ : ∑ z,π z=1 := conditionedBernWeight_normalized hq hQ flatNonempty H0
  constructor <;> intro f
  · rw [ring_var_transport]
    let F := f ∘ (ringBlockArrayEquiv l r k).symm
    have E := (tensor (Fin (blockWidth r)→Bool) k π
      (conditioned_nonnegative hq.le hQ.le flatNonempty) hπ F).1
    apply (mul_le_mul_of_nonneg_left E hγ.le).trans
    refine (show γ * (∑ z,flatProductWeight q z*∑ b,finVar π (fun w=>F (Function.update z b w))) ≤
      ∑ z,flatProductWeight q z*∑ b,gatedDirichlet q flatNonempty flatEnabled
        (fun w=>F (Function.update z b w)) from ?_).trans ?_
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z _
      rw [mul_left_comm γ,Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg
        (fun b _=>conditioned_nonnegative hq.le hQ.le flatNonempty (z b)))
      exact Finset.sum_le_sum (fun b _=>gap _ hw _)
    · rw [actual_flat_product_is_section_energy q r k hq hQ F]
      exact actual_ring_restricted_form_dominates_flat_product hq.le hQ.le l r k hm f
  · rw [ring_entropy_transport]
    let F := f ∘ (ringBlockArrayEquiv l r k).symm
    have E := (tensor (Fin (blockWidth r)→Bool) k π
      (conditioned_nonnegative hq.le hQ.le flatNonempty) hπ F).2
    refine E.trans ?_
    refine (show (∑ z, flatProductWeight q z*∑ b,
      finEntropy π (fun w=>(F (Function.update z b w))^2)) ≤
          α*(∑ z,flatProductWeight q z*∑ b,gatedDirichlet q flatNonempty flatEnabled
            (fun w=>F (Function.update z b w))) from ?_).trans ?_
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z _
      rw [mul_left_comm α,Finset.mul_sum (s:=Finset.univ) (f:=fun b=>gatedDirichlet q flatNonempty flatEnabled
        (fun w=>F (Function.update z b w)))]
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg
        (fun b _=>conditioned_nonnegative hq.le hQ.le flatNonempty (z b)))
      exact Finset.sum_le_sum (fun b _=>block_uniform_entropy_from_min_and_gap hq hQ compare hγ gap hw _)
    · rw [actual_flat_product_is_section_energy q r k hq hQ F]
      exact mul_le_mul_of_nonneg_left
        (actual_ring_restricted_form_dominates_flat_product hq.le hQ.le l r k hm f) ha.le

def ringMassLog (q : ℝ) (m l : ℤ) : ℝ := (Fintype.card (cyclicSites m l):ℝ)*(-Real.log (min q (1-q)))

set_option maxHeartbeats 4000000 in
/-- Actual clipped cyclic heat-bath chain, all signed bounded tests.
Only the general named spectral/entropy facts are external inputs. -/
theorem actual_ring_clipped_exponential_mixing_profile {q : ℝ} (hq : 0<q) (hQ : q<1)
    (bg : NamedFlatBlockGap q) (compare : NamedFiniteEntropyVariance) (tensor : NamedFiniteTensorization)
    (spectralGross : NamedFiniteSpectralGross) :
    ∃ γ : ℝ, 0<γ ∧ ∀ (l : ℤ) (r k : ℕ) (hm : 1<4*(ringQuarter r k:ℤ))
      (δ : ℝ), 0≤δ → ∀ (x : CyclicLayout (4*(ringQuarter r k:ℤ)) l)
      (f : FiniteObs (CyclicLayout (4*(ringQuarter r k:ℤ)) l)),
        let hpos : 0<4*(ringQuarter r k:ℤ) := by omega
        let S := allBlocksNonempty (equalRingBlock l r : Fin k→_)
        let α := (4+2*((blockWidth r:ℝ)*(-Real.log (min q (1-q)))))/γ
        let U := fun i b=>clipUpdate S (cyclicFiniteRefresh hpos i b)
        S x →
        |proposalP q δ U f x-finMean (conditionedBernWeight q S) f| ≤
          2*‖f‖*Real.exp (-γ*δ/2+ringMassLog q (4*(ringQuarter r k:ℤ)) l*Real.exp (-2*δ/α)) := by
  obtain ⟨γ,hγ,gap⟩ := bg
  refine ⟨γ,hγ,?_⟩
  intro l r k hm δ hδ x f
  dsimp only
  intro hx
  let m : ℤ := 4*(ringQuarter r k:ℤ)
  have hpos : 0<m := by dsimp [m]; omega
  let S := allBlocksNonempty (equalRingBlock l r : Fin k→_)
  let U := fun i b=>clipUpdate S (cyclicFiniteRefresh hpos i b)
  let α := (4+2*((blockWidth r:ℝ)*(-Real.log (min q (1-q)))))/γ
  let h := ringMassLog q m l
  let π := conditionedBernWeight q S
  have Hh : 0≤-Real.log (min q (1-q)) := neg_nonneg.mpr
    (Real.log_nonpos (lt_min hq (by linarith)).le ((min_le_left _ _).trans hQ.le))
  have ha : 0<α := div_pos (by positivity) hγ
  have hh : 0≤h := by dsimp [h,ringMassLog]; positivity
  letI : Nonempty (cyclicSites m l) := ⟨⟨l,mem_cyclicSites.mpr ⟨le_rfl,by omega⟩⟩⟩
  have HU (z : CyclicLayout m l) (i : (cyclicSites m l : Type)) (b : Bool) (H : S z) : S (U i b z) := by
    unfold U clipUpdate
    split
    · rename_i T; exact T.2
    · exact H
  have HF := actual_ring_transferred_functional_inequalities hq hQ compare tensor hγ gap l r k hpos
  obtain ⟨decay,gross⟩ := spectralGross (cyclicSites m l : Type) q hq hQ S (ringEnabled hpos) U ⟨x,hx⟩
    HU (actual_ring_restricted_detailed_balance hm q S) (fun f z=>by
      rw [proposal_generator_literal]
      exact actual_restricted_ring_generator_literal hpos q S f z)
    γ α hγ ha HF.1 HF.2
  let p := 1+Real.exp (4*(δ/2)/α)
  have hp : 0<p := by dsimp [p]; positivity
  have hδ2 : 0≤δ/2 := by positivity
  have mass : Real.exp (-h)≤π x := by
    have Z := conditioned_min_mass hq hQ S x hx
    simpa [h,ringMassLog,π] using Z
  have W := gross_signed_pointwise_split (V:=↥(cyclicSites m l)) (X:=CyclicLayout m l) q U
    (s:=δ/2) (t:=δ/2) (h:=h) (p:=p) (gamma:=γ) hδ2 hδ2 hp π
    (conditioned_nonnegative (V:=↥(cyclicSites m l)) hq.le hQ.le S)
    (conditionedBernWeight_normalized hq hQ S ⟨x,hx⟩) x mass
    (decay (δ/2) hδ2) (gross (δ/2) hδ2) f
  rw [show δ/2+δ/2=δ by ring] at W
  have D : h/p≤h*Real.exp (-2*δ/α) := by
    have E : Real.exp (2*δ/α)≤p := by dsimp [p]; rw [show 4*(δ/2)/α=2*δ/α by ring]; linarith
    rw [show -2*δ/α=-(2*δ/α) by ring,Real.exp_neg]
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) E) hh
  refine W.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  change -γ*(δ/2)+h/p ≤ -γ*δ/2+h*Real.exp (-2*δ/α)
  linarith only [D]

#print axioms actual_ring_clipped_exponential_mixing_profile
end FA1FLine
