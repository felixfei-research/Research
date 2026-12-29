import ASEPFiniteRangePhysicalExchangeCoeffIdentity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeClosedGraphExchangeIdentity (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (f w:GlobalCloudL2) (hf:(f,w)∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (i:{z:Site // z∈D}) (x:Site) (hx:x≠0) (hy:x+i.val≠0) (B:Finset Site):
    (Real.sqrt (p i.val):ℂ)*(f (swapSet (squeezeSite x) (squeezeSite (x+i.val)) B)-f B)=
      asepFiniteRangeArrowGradientCoeff ρ D p f (i,Sum.inl x,B)-
      asepFiniteRangeArrowGradientCoeff ρ D p f (i,Sum.inl x,swapSet (squeezeSite x) (squeezeSite (x+i.val)) B):=by
  let C:=swapSet (squeezeSite x) (squeezeSite (x+i.val)) B
  let K:Set (GlobalCloudL2×GlobalCloudL2):={a|(Real.sqrt (p i.val):ℂ)*(a.1 C-a.1 B)=
    asepFiniteRangeArrowGradientCoeff ρ D p a.1 (i,Sum.inl x,B)-asepFiniteRangeArrowGradientCoeff ρ D p a.1 (i,Sum.inl x,C)}
  have hK:IsClosed K:=isClosed_eq
    (continuous_const.mul (((actualPalmL2CoeffEval C).continuous.comp continuous_fst).sub ((actualPalmL2CoeffEval B).continuous.comp continuous_fst)))
    (((asepFiniteRangeArrowGradientCoeffContinuous ρ D p (i,Sum.inl x,B)).comp continuous_fst).sub
      ((asepFiniteRangeArrowGradientCoeffContinuous ρ D p (i,Sum.inl x,C)).comp continuous_fst))
  have hsub:(↑(asepFiniteRangeCylinderGraph ρ D p):Set (GlobalCloudL2×GlobalCloudL2))⊆K:=by
    intro q hq
    obtain ⟨V,g,hG,rfl⟩:=asepFiniteRangeCylinderGraphExactPair ρ hρ hρ1 D hD p hp hpos q hq
    change (Real.sqrt (p i.val):ℂ)*(g C-g B)=(Real.sqrt (p i.val):ℂ)*actualPalmBulkSiteOperator ρ i.val x g B-(Real.sqrt (p i.val):ℂ)*actualPalmBulkSiteOperator ρ i.val x g C
    rw [asepFiniteRangePhysicalExchangeCoeffIdentity ρ hρ hρ1 V g hG i.val (hD i.val i.property) x hx hy B]
    ring
  exact closure_minimal hsub hK (by simpa only [←Submodule.topologicalClosure_coe] using hf)

theorem asepFiniteRangeGraphKernelPhysicalSwapInvariant (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (f:GlobalCloudL2) (hf:(f,0)∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (i:{z:Site // z∈D}) (hi:0<p i.val):
    ∀x:Site,x≠0→x+i.val≠0→∀B:Finset Site,f B=f (swapSet (squeezeSite x) (squeezeSite (x+i.val)) B):=by
  let G:=asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos (f,0) hf
  have hG:=asepFiniteRangeArrowGradientGraphEnergyUpper ρ hρ hρ1 D hD p hp hpos (f,0) hf
  change ‖G‖^2≤2*(-(inner ℂ f (0:GlobalCloudL2)).re) at hG
  simp only [inner_zero_right,Complex.zero_re,neg_zero,mul_zero] at hG
  have hg:G=0:=norm_eq_zero.mp (by nlinarith [norm_nonneg G])
  have h0:∀e:ASEPFiniteRangeArrowIndex D,asepFiniteRangeArrowGradientCoeff ρ D p f e=0:=by
    intro e;change G e=0;rw [hg];rfl
  intro x hx hy B
  have H:=asepFiniteRangeClosedGraphExchangeIdentity ρ hρ hρ1 D hD p hp hpos f 0 hf i x hx hy B
  rw [h0,h0,sub_zero] at H
  have hs:(Real.sqrt (p i.val):ℂ)≠0:=by exact_mod_cast Real.sqrt_ne_zero'.mpr hi
  exact (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hs)).symm

theorem asepFiniteRangeGraphKernelConstants (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (f:GlobalCloudL2) (hf:(f,0)∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (B:Finset Site) (hB:B.Nonempty):f B=0:=by
  obtain ⟨z,hz,hp'⟩:∃z∈D,0<p z:=by
    by_contra! h
    exact (not_lt_of_ge (Finset.sum_nonpos (fun j hj=>h j hj))) hpos
  let i:{z:Site // z∈D}:=⟨z,hz⟩
  have hswap:=asepFiniteRangeGraphKernelPhysicalSwapInvariant ρ hρ hρ1 D hD p hp hpos f hf i hp'
  have hn:z≠0:=hD z hz
  have hq:∃q:Site→+ℤ,0<q z:=by
    by_cases h:z.1=0
    · have h2:z.2≠0:=by intro h';apply hn;exact Prod.ext h h'
      rcases lt_or_gt_of_ne h2 with hneg|hpos
      · exact ⟨-(AddMonoidHom.snd ℤ ℤ),by simpa using neg_pos.mpr hneg⟩
      · exact ⟨AddMonoidHom.snd ℤ ℤ,hpos⟩
    · rcases lt_or_gt_of_ne h with hneg|hpos
      · exact ⟨-(AddMonoidHom.fst ℤ ℤ),by simpa using neg_pos.mpr hneg⟩
      · exact ⟨AddMonoidHom.fst ℤ ℤ,hpos⟩
  obtain ⟨q,hq⟩:=hq
  exact asepFiniteRangePuncturedAxisInvariantZeros f z q hq hswap B hB

#print axioms asepFiniteRangeClosedGraphExchangeIdentity
#print axioms asepFiniteRangeGraphKernelPhysicalSwapInvariant
#print axioms asepFiniteRangeGraphKernelConstants
end
end ASEPTwoPin
