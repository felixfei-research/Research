import ASEPFiniteRangeMarkedMismatchMeshDetection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedEnvLeftLocallyConstant (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (x:Site) (t:NNReal) (ht:0<t)
    (hfinite:∀N:ℕ,∀x:Site,(⨆S:Finset ℚ,actualPalmRatVariation N S x (asepFiniteRangeMarkedClampedEnv D a))<⊤):
    ∃l:NNReal,l<t∧∃b:Bool,∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedEnvRegularization D a v x=b:=by
  obtain ⟨l,hl,b,hb⟩:=actualPalmRightCoordinateLeftLocallyConstant (asepFiniteRangeMarkedClampedEnv D a) x (t:ℝ) (fun N=>hfinite N x)
  have ht':0<(t:ℝ):=by exact_mod_cast ht
  refine ⟨l.toNNReal,?_,b,fun v hlv hvt=>?_⟩
  · rw [←Real.toNNReal_coe (r:=t)]
    exact (Real.toNNReal_lt_toNNReal_iff ht').2 hl
  · have H:l<(v:ℝ):=(Real.le_coe_toNNReal l).trans_lt (by exact_mod_cast hlv)
    exact hb (v:ℝ) H (by exact_mod_cast hvt)

theorem asepFiniteRangeMarkedEnvRightLocallyConstant (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (x:Site) (t:NNReal)
    (hfinite:∀N:ℕ,∀x:Site,(⨆S:Finset ℚ,actualPalmRatVariation N S x (asepFiniteRangeMarkedClampedEnv D a))<⊤):
    ∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→asepFiniteRangeMarkedEnvRegularization D a v x=asepFiniteRangeMarkedEnvRegularization D a t x:=by
  obtain ⟨r,hr,h⟩:=actualPalmRightCoordinateRightLocallyConstant (asepFiniteRangeMarkedClampedEnv D a) x (t:ℝ) (fun N=>hfinite N x)
  have hr0:0<r:=t.2.trans_lt hr
  refine ⟨r.toNNReal,?_,fun v htv hvr=>?_⟩
  · apply NNReal.coe_lt_coe.mp
    rwa [Real.coe_toNNReal _ hr0.le]
  · have H:(v:ℝ)<r:=by
      have H':(v:ℝ)<(r.toNNReal:ℝ):=by exact_mod_cast hvr
      rwa [Real.coe_toNNReal _ hr0.le] at H'
    exact h v (by exact_mod_cast htv) H

theorem asepFiniteRangeMarkedPhysicalTagJumpAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
:
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      ∀t:NNReal,0<t→∃(c:(ASEPFiniteRangeCountRegister D)) (L:ActualPalmConfig),
      (∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedCountRegularization D a v=c)∧
      (∀x:Site,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedEnvRegularization D a v x=L x)∧
      (∀i:{z:Site // z∈D},c i<(asepFiniteRangeMarkedCountRegularization D a t) i→asepFiniteRangeArrowGate (i.val,none) L=true∧
        asepFiniteRangeMarkedEnvRegularization D a t=L∘asepFiniteRangeArrowPermutation (i.val,none)):=by
  filter_upwards [asepFiniteRangeMarkedNoEventuallyMismatchAE D ρ hρ hρ1 p hp,asepFiniteRangeMarkedEnvRatVariationFiniteAE D ρ hρ hρ1 p hp] with a ha hf
  intro t ht
  obtain ⟨lc,hlc,c,hc⟩:=asepFiniteRangeMarkedCountRegularizationLeftConstant D a t ht
  choose l h using fun x:Site=>asepFiniteRangeMarkedEnvLeftLocallyConstant D a x t ht hf
  choose L hL using fun x:Site=>(h x).2
  refine ⟨c,L,⟨lc,hlc,hc⟩,fun x=>⟨l x,(h x).1,hL x⟩,?_⟩
  intro i hi
  have H:∀x:Site,asepFiniteRangeArrowGate (i.val,none) L=true∧asepFiniteRangeMarkedEnvRegularization D a t x=L (asepFiniteRangeArrowPermutation (i.val,none) x):=by
    intro x
    let g:=squeezeSite (i.val)
    let y:=asepFiniteRangeArrowPermutation (i.val,none) x
    let l0:=max lc (max (l g) (l y))
    have hl0:l0<t:=max_lt hlc (max_lt (h g).1 (h y).1)
    obtain ⟨rc,hrc,hrC⟩:=asepFiniteRangeMarkedCountRegularizationRightConstant D a t
    obtain ⟨rx,hrx,hrX⟩:=asepFiniteRangeMarkedEnvRightLocallyConstant D a x t hf
    let r0:=min rc rx
    have hr0:t<r0:=lt_min hrc hrx
    by_contra hbad
    have hbad':asepFiniteRangeArrowGate (i.val,none) L≠true∨asepFiniteRangeMarkedEnvRegularization D a t x≠L y:=by
      by_contra! h0
      exact hbad h0
    obtain ⟨N,hN⟩:=exists_nat_gt t
    have hb:∀v w:NNReal,l0<v→v<t→t≤w→w<r0→
        asepFiniteRangeMarkedJointRegularization D a w∈asepFiniteRangeMarkedJumpMismatchEvent D i x (asepFiniteRangeMarkedJointRegularization D a v):=by
      intro v w hv hvt htw hw
      have hvC:=hc v (lt_of_le_of_lt (le_max_left _ _) hv) hvt
      have hvG:=hL g v (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hv) hvt
      have hvY:=hL y v (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hv) hvt
      have hwC:=hrC w htw (hw.trans_le (min_le_left _ _))
      have hwX:=hrX w htw (hw.trans_le (min_le_right _ _))
      change asepFiniteRangeMarkedCountRegularization D a v i<asepFiniteRangeMarkedCountRegularization D a w i∧
        (asepFiniteRangeArrowGate (i.val,none) (asepFiniteRangeMarkedEnvRegularization D a v)≠true∨
          asepFiniteRangeMarkedEnvRegularization D a w x≠asepFiniteRangeMarkedEnvRegularization D a v y)
      rw [hvC,hwC,hwX,hvY]
      constructor
      · exact hi
      · have he:asepFiniteRangeArrowGate (i.val,none) (asepFiniteRangeMarkedEnvRegularization D a v)=asepFiniteRangeArrowGate (i.val,none) L:=by
          change (!(asepFiniteRangeMarkedEnvRegularization D a v g))=(!L g)
          rw [hvG]
        rw [he]
        exact hbad'
    obtain ⟨M,hM⟩:=asepFiniteRangeMarkedMismatchDetected D a N t l0 r0 ht hN.le hl0 hr0 i x hb
    exact ha N M i x hM
  refine ⟨(H 0).1,?_⟩
  funext x
  exact (H x).2

#print axioms asepFiniteRangeMarkedEnvLeftLocallyConstant
#print axioms asepFiniteRangeMarkedEnvRightLocallyConstant
#print axioms asepFiniteRangeMarkedPhysicalTagJumpAE
end
end ASEPTwoPin
