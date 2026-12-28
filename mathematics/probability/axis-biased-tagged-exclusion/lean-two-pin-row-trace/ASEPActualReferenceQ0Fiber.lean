import ASEPActualReferenceQ0Translation
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferenceQ0Line (n:ℕ) (hn:0<n) (B:Finset Site) (hc:B.card=n)
    (f:Finset Site→ℂ) (hf:Summable fun X=>‖f X‖^2):
    jointLineSeq n hn B hc (actualReferenceQ0 n f) (actualReferenceQ0_l2 n f hf)=
      ∑e∈actualReferenceActiveEdges B,jointMarkedGradientSeq n hn B hc e.1 e.2 f hf:=by
  apply Subtype.ext
  funext p
  rw [lp.coeFn_sum,Finset.sum_apply]
  change jointLineSeq n hn B hc (actualReferenceQ0 n f) (actualReferenceQ0_l2 n f hf) p=
    ∑e∈actualReferenceActiveEdges B,jointMarkedGradientSeq n hn B hc e.1 e.2 f hf p
  rw [jointLineSeq_val,actualReferenceQ0_translation]
  unfold actualReferenceQ0
  rw [if_pos hc]
  apply Finset.sum_congr rfl;intro e he
  rw [jointMarkedGradient_val,←jointShiftCloud_swap]

theorem actualReferenceFiniteLpSumAE {ι:Type} (S:Finset ι) (u:ι→TorusL2):
    (fun z:UnitTorus2=>(∑i∈S,u i) z)=ᵐ[volume] (fun z=>∑i∈S,u i z):=by
  classical
  induction S using Finset.induction_on with
  | empty=>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 volume
  | @insert i S hi ih=>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (u i) (∑j∈S,u j),ih] with z h1 h2
    rw [h1,Pi.add_apply,h2]

theorem actualReferenceQ0_fiber (n:ℕ) (hn:0<n) (B:Finset Site) (hc:B.card=n)
    (f:Finset Site→ℂ) (hf:Summable fun X=>‖f X‖^2):
    (fun z:UnitTorus2=>actualReferenceFiberOfSpectrum n hn (actualReferenceQ0 n f) (actualReferenceQ0_l2 n f hf) z B)=ᵐ[volume]
      (fun z=>actualReferenceQ0 n (actualReferenceFiberOfSpectrum n hn f hf z) B):=by
  let u:=fun e:Site×Site=>jointMarkedGradientSeq n hn B hc e.1 e.2 f hf
  have hline:=actualReferenceSpectrum_line n hn (actualReferenceQ0 n f) (actualReferenceQ0_l2 n f hf) B hc
  rw [actualReferenceQ0Line] at hline
  change (fun z:UnitTorus2=>mFourierBasis.repr.symm (∑e∈actualReferenceActiveEdges B,u e) z)=ᵐ[volume] _ at hline
  rw [map_sum] at hline
  have hsum:=actualReferenceFiniteLpSumAE (actualReferenceActiveEdges B) (fun e=>jointMomentumSpectrum (u e))
  have hmarked:∀ᵐ z:UnitTorus2 ∂volume,∀e:Site×Site,
      jointMomentumSpectrum (u e) z=actualReferenceFiberOfSpectrum n hn f hf z B-
        actualReferenceFiberOfSpectrum n hn f hf z (swapSet e.1 e.2 B):=
    ae_all_iff.mpr (fun e=>actualReferenceSpectrum_marked n hn f hf B hc e.1 e.2)
  filter_upwards [hline,hsum,hmarked] with z hz hsz hm
  change (∑e∈actualReferenceActiveEdges B,jointMomentumSpectrum (u e)) z=
    actualReferenceFiberOfSpectrum n hn (actualReferenceQ0 n f) (actualReferenceQ0_l2 n f hf) z B at hz
  rw [←hz,hsz,actualReferenceQ0,if_pos hc]
  exact Finset.sum_congr rfl (fun e he=>hm e)

#print axioms actualReferenceQ0_fiber
end
end ASEPTwoPin
