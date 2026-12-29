import ASEPActualPalmDirectedPreservingKernel
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDirectedPreserveWeightShift (v:Site) (p:Fin 2→ℤ) (B:Finset Site) (e:Site×Site):
    actualDirectedPreserveWeight v (jointShiftCloud p B) (actualReferenceEdgeShiftEquiv p e)=
      actualDirectedPreserveWeight v B e:=by
  have hm:jointShiftSite p e.1∈jointShiftCloud p B↔e.1∈B:=by
    rw [jointShiftCloud_mem]
    constructor
    · rintro ⟨y,hy,he⟩;exact (jointShiftSite_inj p he) ▸ hy
    · intro h;exact ⟨_,h,rfl⟩
  have h1:jointShiftSite p e.2=jointShiftSite p e.1+v↔e.2=e.1+v:=by
    have h:jointShiftSite p (e.1+v)=jointShiftSite p e.1+v:=by
      rcases e with ⟨⟨x,y⟩,z⟩;rcases v with ⟨a,b⟩;simp [jointShiftSite,horizontalShiftSite,verticalShiftSite,Prod.ext_iff];constructor <;> omega
    rw [←h]
    exact (jointShiftSite_inj p).eq_iff
  have h2:jointShiftSite p e.2=jointShiftSite p e.1-v↔e.2=e.1-v:=by
    have h:jointShiftSite p (e.1-v)=jointShiftSite p e.1-v:=by
      rcases e with ⟨⟨x,y⟩,z⟩;rcases v with ⟨a,b⟩;simp [jointShiftSite,horizontalShiftSite,verticalShiftSite,Prod.ext_iff];constructor <;> omega
    rw [←h]
    exact (jointShiftSite_inj p).eq_iff
  unfold actualDirectedPreserveWeight
  change (if jointShiftSite p e.1∈jointShiftCloud p B then (if jointShiftSite p e.2=jointShiftSite p e.1+v then 1 else if jointShiftSite p e.2=jointShiftSite p e.1-v then -1 else 0) else 0)=_
  simp only [hm,h1,h2]

theorem actualDirectedPreserveKernelTranslation (v:Site) (n:ℕ) (p:Fin 2→ℤ) (f:Finset Site→ℂ) (B:Finset Site):
    actualDirectedPreserveKernel v n f (jointShiftCloud p B)=actualDirectedPreserveKernel v n (fun A=>f (jointShiftCloud p A)) B:=by
  unfold actualDirectedPreserveKernel
  rw [jointShiftCloud_card]
  split_ifs
  · rw [←actualReferenceActiveEdges_shift p B,Finset.sum_map]
    apply Finset.sum_congr rfl;intro e he
    change actualDirectedPreserveWeight v (jointShiftCloud p B) (actualReferenceEdgeShiftEquiv p e)*_=_ 
    rw [actualDirectedPreserveWeightShift]
    change _* (f (swapSet (jointShiftSite p e.1) (jointShiftSite p e.2) (jointShiftCloud p B))-f (jointShiftCloud p B))=_
    rw [←jointShiftCloud_swap]
  · rfl

theorem actualDirectedPreserveKernelLine (v:Site) (n:ℕ) (hn:0<n) (B:Finset Site) (hc:B.card=n)
    (f:Finset Site→ℂ) (hf:Summable fun X=>‖f X‖^2):
    jointLineSeq n hn B hc (actualDirectedPreserveKernel v n f) (actualDirectedPreserveKernelL2 v n f hf)=
      ∑e∈actualReferenceActiveEdges B,(-actualDirectedPreserveWeight v B e) • jointMarkedGradientSeq n hn B hc e.1 e.2 f hf:=by
  apply Subtype.ext;funext p
  rw [lp.coeFn_sum,Finset.sum_apply]
  change jointLineSeq n hn B hc (actualDirectedPreserveKernel v n f) (actualDirectedPreserveKernelL2 v n f hf) p=_
  rw [jointLineSeq_val,actualDirectedPreserveKernelTranslation]
  unfold actualDirectedPreserveKernel
  rw [if_pos hc]
  apply Finset.sum_congr rfl;intro e he
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,jointMarkedGradient_val,←jointShiftCloud_swap]
  ring

theorem actualDirectedPreserveKernelFiber (v:Site) (n:ℕ) (hn:0<n) (B:Finset Site) (hc:B.card=n)
    (f:Finset Site→ℂ) (hf:Summable fun X=>‖f X‖^2):
    (fun z:UnitTorus2=>actualReferenceFiberOfSpectrum n hn (actualDirectedPreserveKernel v n f) (actualDirectedPreserveKernelL2 v n f hf) z B)=ᵐ[volume]
      (fun z=>actualDirectedPreserveKernel v n (actualReferenceFiberOfSpectrum n hn f hf z) B):=by
  let u:=fun e:Site×Site=>jointMarkedGradientSeq n hn B hc e.1 e.2 f hf
  let w:=fun e:Site×Site=> -actualDirectedPreserveWeight v B e
  have hline:=actualReferenceSpectrum_line n hn (actualDirectedPreserveKernel v n f) (actualDirectedPreserveKernelL2 v n f hf) B hc
  rw [actualDirectedPreserveKernelLine] at hline
  change (fun z:UnitTorus2=>mFourierBasis.repr.symm (∑e∈actualReferenceActiveEdges B,w e • u e) z)=ᵐ[volume] _ at hline
  rw [map_sum] at hline
  have he:(∑e∈actualReferenceActiveEdges B,mFourierBasis.repr.symm (w e • u e))=
      ∑e∈actualReferenceActiveEdges B,w e • jointMomentumSpectrum (u e):=by
    apply Finset.sum_congr rfl;intro e he;exact map_smul _ _ _
  rw [he] at hline
  have hsum:=actualReferenceFiniteLpSumAE (actualReferenceActiveEdges B) (fun e=>w e • jointMomentumSpectrum (u e))
  have hmarked:∀ᵐ z:UnitTorus2 ∂volume,∀e:Site×Site,
      jointMomentumSpectrum (u e) z=actualReferenceFiberOfSpectrum n hn f hf z B-
        actualReferenceFiberOfSpectrum n hn f hf z (swapSet e.1 e.2 B):=
    ae_all_iff.mpr (fun e=>actualReferenceSpectrum_marked n hn f hf B hc e.1 e.2)
  have hsm:∀ᵐ z:UnitTorus2 ∂volume,∀e:Site×Site,(w e • jointMomentumSpectrum (u e)) z=w e*jointMomentumSpectrum (u e) z:=
    ae_all_iff.mpr (fun e=>by filter_upwards [Lp.coeFn_smul (w e) (jointMomentumSpectrum (u e))] with z hz;exact hz)
  filter_upwards [hline,hsum,hmarked,hsm] with z hz hsz hm hs
  change (∑e∈actualReferenceActiveEdges B,w e • jointMomentumSpectrum (u e)) z=
    actualReferenceFiberOfSpectrum n hn (actualDirectedPreserveKernel v n f) (actualDirectedPreserveKernelL2 v n f hf) z B at hz
  rw [←hz,hsz,actualDirectedPreserveKernel,if_pos hc]
  apply Finset.sum_congr rfl;intro e he
  rw [hs e,hm e];unfold w;ring

#print axioms actualDirectedPreserveKernelFiber
end
end ASEPTwoPin
