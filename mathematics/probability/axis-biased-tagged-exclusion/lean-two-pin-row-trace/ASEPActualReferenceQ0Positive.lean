import ASEPActualReferenceQ0SymmetricForm
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualReferenceQ0Inner_energy (n:ℕ) (f:FiberPairLp):
    2*(inner ℂ f (actualReferenceQ0Vec n f)).re=(complexExchangeEnergy n f).toReal:=by
  have h:=congrArg Complex.re (actualReferenceQ0Inner_symmetrized n f f)
  have hs:=actualReferenceEdgeGradientInnerSummable n f f
  have he:(∑'a:ActualReferenceIndex n,star (actualReferenceEdgeGradient n f a)*actualReferenceEdgeGradient n f a).re=
    ∑'a:ActualReferenceIndex n,‖actualReferenceEdgeGradient n f a‖^2:=by
    change Complex.reCLM (∑'a:ActualReferenceIndex n,star (actualReferenceEdgeGradient n f a)*actualReferenceEdgeGradient n f a)=_
    rw [Complex.reCLM.map_tsum hs]
    apply tsum_congr;intro a
    change (star (actualReferenceEdgeGradient n f a)*actualReferenceEdgeGradient n f a).re=_
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [Complex.mul_re,Complex.star_def]
  rw [he] at h
  have hreal:Summable fun a:ActualReferenceIndex n=>‖actualReferenceEdgeGradient n f a‖^2:=by
    apply (summable_congr (f:=fun a=>Complex.reCLM (star (actualReferenceEdgeGradient n f a)*actualReferenceEdgeGradient n f a)) ?_).mp
      (Complex.reCLM.summable hs)
    intro a
    change (star (actualReferenceEdgeGradient n f a)*actualReferenceEdgeGradient n f a).re=_
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [Complex.mul_re,Complex.star_def]
  have hE:(complexExchangeEnergy n f).toReal=∑'a:ActualReferenceIndex n,‖actualReferenceEdgeGradient n f a‖^2:=by
    rw [actualReferenceIndexEnergy]
    change (∑'a:ActualReferenceIndex n,ENNReal.ofReal (‖actualReferenceEdgeGradient n f a‖^2)).toReal=_
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hreal,ENNReal.toReal_ofReal (tsum_nonneg (fun _=>sq_nonneg _))]
  rw [hE]
  simpa [Complex.mul_re] using h

theorem actualReferenceQ0Inner_nonneg (n:ℕ) (f:FiberPairLp):0≤(inner ℂ f (actualReferenceQ0Vec n f)).re:=by
  have h:=actualReferenceQ0Inner_energy n f
  linarith [ENNReal.toReal_nonneg (a:=complexExchangeEnergy n f)]

#print axioms actualReferenceQ0Inner_energy
#print axioms actualReferenceQ0Inner_nonneg
end
end ASEPTwoPin
