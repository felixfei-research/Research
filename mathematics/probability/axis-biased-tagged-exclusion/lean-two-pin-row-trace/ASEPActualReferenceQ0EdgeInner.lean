import ASEPActualReferenceQ0Operator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualReferenceEdgeInner (n:ℕ) (f g:FiberPairLp) (a:ActualReferenceIndex n):ℂ:=
    star (f a.val.1)*(g a.val.1-g (swapSet a.val.2.1 a.val.2.2 a.val.1))

theorem actualReferenceEdgeInnerAbsSummable (n:ℕ) (f g:FiberPairLp):
    Summable fun a=>‖actualReferenceEdgeInner n f g a‖:=by
  have hf:Summable fun B:Finset Site=>‖f B‖^2:=by simpa using (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hg:Summable fun B:Finset Site=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hfM:homogeneousSqMass n f≠⊤:=by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hf]
    unfold homogeneousSqMass;apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  have hgM:homogeneousSqMass n g≠⊤:=by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hg]
    unfold homogeneousSqMass;apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  have hE:complexExchangeEnergy n g≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hgM) (actualReferenceEnergy_le_mass n g)
  have hterm:∀a:ActualReferenceIndex n,ENNReal.ofReal (‖actualReferenceEdgeInner n f g a‖)≤
    ENNReal.ofReal (‖f a.val.1‖^2)+ENNReal.ofReal (‖g a.val.1-g (swapSet a.val.2.1 a.val.2.2 a.val.1)‖^2):=by
    intro a
    rw [actualReferenceEdgeInner,norm_mul,norm_star,←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖f a.val.1‖-‖g a.val.1-g (swapSet a.val.2.1 a.val.2.2 a.val.1)‖)])
  have hfin:(∑'a:ActualReferenceIndex n,ENNReal.ofReal (‖actualReferenceEdgeInner n f g a‖))≠⊤:=by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hterm)
    rw [ENNReal.tsum_add,←actualReferenceIndexEnergy]
    exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hfM) (actualReferenceIndexMass n f),hE⟩
  let q:ActualReferenceIndex n→NNReal:=fun a=>‖actualReferenceEdgeInner n f g a‖₊
  have hq:Summable q:=ENNReal.tsum_coe_ne_top_iff_summable.mp (by simp_rw [ENNReal.coe_nnreal_eq];exact hfin)
  exact NNReal.summable_coe.mpr hq

theorem actualReferenceQ0Inner_eq_edge (n:ℕ) (f g:FiberPairLp):
    inner ℂ f (actualReferenceQ0Vec n g)=∑'a:ActualReferenceIndex n,actualReferenceEdgeInner n f g a:=by
  classical
  let S:Set (Finset Site×(Site×Site)):={a|a.1.card=n∧a.2∈actualReferenceActiveEdges a.1}
  let F:Finset Site×(Site×Site)→ℂ:=fun a=>star (f a.1)*(g a.1-g (swapSet a.2.1 a.2.2 a.1))
  have hs:Summable fun a:ActualReferenceIndex n=>F a.val:=Summable.of_norm (actualReferenceEdgeInnerAbsSummable n f g)
  have hsum:Summable (S.indicator F):=summable_subtype_iff_indicator.mp hs
  have hsub:(∑'a:ActualReferenceIndex n,actualReferenceEdgeInner n f g a)=∑'a:Finset Site×(Site×Site),S.indicator F a:=by
    have hsupport:Function.support (S.indicator F)⊆S:=by
      intro a ha;by_contra hn;exact ha (Set.indicator_of_notMem hn _)
    rw [←tsum_subtype_eq_of_support_subset hsupport]
    apply tsum_congr;intro a
    rw [Set.indicator_of_mem (show a.val∈S from a.property)]
    rfl
  rw [hsub,hsum.tsum_prod,lp.inner_eq_tsum]
  apply tsum_congr;intro B
  rw [RCLike.inner_apply,actualReferenceQ0Vec_val]
  by_cases hB:B.card=n
  · rw [actualReferenceQ0,if_pos hB,mul_comm,Finset.mul_sum]
    rw [tsum_eq_sum (s:=actualReferenceActiveEdges B)]
    · apply Finset.sum_congr rfl;intro e he
      rw [Set.indicator_of_mem (show (B,e)∈S from ⟨hB,he⟩)]
      rfl
    · intro e he
      exact Set.indicator_of_notMem (fun h=>he h.2) _
  · rw [actualReferenceQ0,if_neg hB,zero_mul]
    simp [S,hB,Set.indicator_apply]

#print axioms actualReferenceQ0Inner_eq_edge
end
end ASEPTwoPin
