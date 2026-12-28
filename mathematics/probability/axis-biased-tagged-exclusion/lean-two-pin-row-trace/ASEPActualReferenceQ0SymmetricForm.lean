import ASEPActualReferenceQ0EdgeInner
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualReferenceEdgeGradient (n:ℕ) (f:FiberPairLp) (a:ActualReferenceIndex n):ℂ:=
  f a.val.1-f (swapSet a.val.2.1 a.val.2.2 a.val.1)

theorem actualReferenceEdgeSymmetrization (n:ℕ) (f g:FiberPairLp) (a:ActualReferenceIndex n):
    actualReferenceEdgeInner n f g a+actualReferenceEdgeInner n f g (actualReferenceSwapEquiv n a)=
      star (actualReferenceEdgeGradient n f a)*actualReferenceEdgeGradient n g a:=by
  unfold actualReferenceEdgeInner actualReferenceEdgeGradient
  change star (f a.val.1)*(g a.val.1-g (swapSet a.val.2.1 a.val.2.2 a.val.1))+
    star (f (swapSet a.val.2.1 a.val.2.2 a.val.1))*(g (swapSet a.val.2.1 a.val.2.2 a.val.1)-
      g (swapSet a.val.2.1 a.val.2.2 (swapSet a.val.2.1 a.val.2.2 a.val.1)))=_
  rw [swapSet_inv,star_sub]
  ring

theorem actualReferenceEdgeGradientInnerSummable (n:ℕ) (f g:FiberPairLp):
    Summable fun a:ActualReferenceIndex n=>star (actualReferenceEdgeGradient n f a)*actualReferenceEdgeGradient n g a:=by
  have h:=Summable.of_norm (actualReferenceEdgeInnerAbsSummable n f g)
  simp_rw [←actualReferenceEdgeSymmetrization]
  exact h.add ((actualReferenceSwapEquiv n).summable_iff.mpr h)

theorem actualReferenceQ0Inner_symmetrized (n:ℕ) (f g:FiberPairLp):
    2*inner ℂ f (actualReferenceQ0Vec n g)=
      ∑' a:ActualReferenceIndex n,star (actualReferenceEdgeGradient n f a)*actualReferenceEdgeGradient n g a:=by
  have h:=Summable.of_norm (actualReferenceEdgeInnerAbsSummable n f g)
  simp_rw [←actualReferenceEdgeSymmetrization]
  have hs:Summable (fun a=>actualReferenceEdgeInner n f g ((actualReferenceSwapEquiv n) a)):=(actualReferenceSwapEquiv n).summable_iff.mpr h
  rw [h.tsum_add hs,(actualReferenceSwapEquiv n).tsum_eq (actualReferenceEdgeInner n f g),actualReferenceQ0Inner_eq_edge]
  ring

theorem actualReferenceQ0Inner_selfadjoint (n:ℕ) (f g:FiberPairLp):
    inner ℂ f (actualReferenceQ0Vec n g)=star (inner ℂ g (actualReferenceQ0Vec n f)):=by
  have h1:=actualReferenceQ0Inner_symmetrized n f g
  have h2:=congrArg star (actualReferenceQ0Inner_symmetrized n g f)
  have he:star (∑' a:ActualReferenceIndex n,star (actualReferenceEdgeGradient n g a)*actualReferenceEdgeGradient n f a)=
      ∑' a:ActualReferenceIndex n,star (actualReferenceEdgeGradient n f a)*actualReferenceEdgeGradient n g a:=by
    change Complex.conjCLE (∑' a:ActualReferenceIndex n,star (actualReferenceEdgeGradient n g a)*actualReferenceEdgeGradient n f a)=_
    rw [Complex.conjCLE.map_tsum]
    apply tsum_congr;intro a
    simp [mul_comm]
  rw [star_mul,star_ofNat,he,←h1] at h2
  linear_combination -h2/2

#print axioms actualReferenceQ0Inner_selfadjoint
#print axioms actualReferenceQ0Inner_symmetrized
end
end ASEPTwoPin
