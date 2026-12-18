import CircleIFT

open Real Set Function
open scoped ContDiff Manifold
noncomputable section
namespace VirasoroCircleLift

theorem smooth_parameter_inverse_extension
    {S : Set ℝ} (hS : IsClosed S) (hnS : S.Nonempty) {A B : P → ℝ}
    (hA : ContDiff ℝ ∞ A)
    (hL : ∀ t ∈ S, LeftInverse (fun x => B (t,x)) (fun x => A (t,x)))
    (hR : ∀ t ∈ S, RightInverse (fun x => B (t,x)) (fun x => A (t,x)))
    (hD : ∀ t ∈ S, ∀ x, spacePartial A (t,x) ≠ 0) :
    ∃ H : P → ℝ, ContDiff ℝ ∞ H ∧ ∀ t ∈ S, ∀ x, H (t,x) = B (t,x) := by
  let Q : Set P := S ×ˢ (univ : Set ℝ)
  have hQ : IsClosed Q := hS.prod isClosed_univ
  obtain ⟨t,ht⟩ := hnS
  letI : Nonempty Q := ⟨⟨(t,0),⟨ht,mem_univ _⟩⟩⟩
  have loc (v : Q) : ∃ U : Set P, IsOpen U ∧ (v:P) ∈ U ∧
      ∃ H : P → ℝ, ContDiffOn ℝ ∞ H U ∧ ∀ q ∈ U ∩ Q, H q = B q := by
    let z : P := ((v:P).1,B v)
    have heq : triangular A z = (v:P) := Prod.ext rfl (hR _ v.property.1 _)
    obtain ⟨U,hU,hv,D,hD',hF⟩ :=
      local_triangular_inverse hA z (hD _ v.property.1 _)
    refine ⟨U,hU,heq ▸ hv,fun y => (D y).2,contDiff_snd.comp_contDiffOn hD',?_⟩
    intro q hq
    have H := hF q hq.1
    have H1 := congrArg Prod.fst H
    change (D q).1 = q.1 at H1
    have H2 : A (q.1,(D q).2) = q.2 := by
      have H2' := congrArg Prod.snd H
      change A (D q) = q.2 at H2'
      rw [← H2', ← H1]
    have K := hL q.1 hq.2.1 (D q).2
    change B (q.1,A (q.1,(D q).2)) = (D q).2 at K
    rw [H2] at K
    exact K.symm
  choose U hU hmem H hH hEq using loc
  have hcover : Q ⊆ ⋃ i : Q, U i := fun q hq => mem_iUnion_of_mem ⟨q,hq⟩ (hmem ⟨q,hq⟩)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ,P)) hQ U hU hcover
  refine ⟨fun q => ∑ᶠ i, ρ i q • H i q, ?_,?_⟩
  · rw [← contMDiff_iff_contDiff]
    exact hρ.contMDiff_finsum_smul hU (fun i => contMDiffOn_iff_contDiffOn.mpr (hH i))
  · intro t ht x
    let q : P := (t,x)
    have hq : q ∈ Q := ⟨ht,mem_univ _⟩
    have hE : (fun i => ρ i q • H i q) = fun i => ρ i q * B q := by
      funext i
      by_cases h : ρ i q = 0
      · simp [h]
      · have hqU := hρ i (subset_tsupport _ h)
        rw [hEq i q ⟨hqU,hq⟩,smul_eq_mul]
    change (∑ᶠ i, ρ i q • H i q) = B q
    rw [hE,← finsum_mul,ρ.sum_eq_one hq,one_mul]

#print axioms smooth_parameter_inverse_extension
end VirasoroCircleLift
