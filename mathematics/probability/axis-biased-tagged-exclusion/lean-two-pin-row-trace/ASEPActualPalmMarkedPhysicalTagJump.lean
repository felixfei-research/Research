import ASEPActualPalmMarkedMismatchMeshDetection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedEnvLeftLocallyConstant (a:ActualPalmMarkedRealTimePath) (x:Site) (t:NNReal) (ht:0<t)
    (hfinite:∀N:ℕ,∀x:Site,(⨆S:Finset ℚ,actualPalmRatVariation N S x (actualPalmMarkedClampedEnv a))<⊤):
    ∃l:NNReal,l<t∧∃b:Bool,∀v:NNReal,l<v→v<t→actualPalmMarkedEnvRegularization a v x=b:=by
  obtain ⟨l,hl,b,hb⟩:=actualPalmRightCoordinateLeftLocallyConstant (actualPalmMarkedClampedEnv a) x (t:ℝ) (fun N=>hfinite N x)
  have ht':0<(t:ℝ):=by exact_mod_cast ht
  refine ⟨l.toNNReal,?_,b,fun v hlv hvt=>?_⟩
  · rw [←Real.toNNReal_coe (r:=t)]
    exact (Real.toNNReal_lt_toNNReal_iff ht').2 hl
  · have H:l<(v:ℝ):=(Real.le_coe_toNNReal l).trans_lt (by exact_mod_cast hlv)
    exact hb (v:ℝ) H (by exact_mod_cast hvt)

theorem actualPalmMarkedEnvRightLocallyConstant (a:ActualPalmMarkedRealTimePath) (x:Site) (t:NNReal)
    (hfinite:∀N:ℕ,∀x:Site,(⨆S:Finset ℚ,actualPalmRatVariation N S x (actualPalmMarkedClampedEnv a))<⊤):
    ∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualPalmMarkedEnvRegularization a v x=actualPalmMarkedEnvRegularization a t x:=by
  obtain ⟨r,hr,h⟩:=actualPalmRightCoordinateRightLocallyConstant (actualPalmMarkedClampedEnv a) x (t:ℝ) (fun N=>hfinite N x)
  have hr0:0<r:=t.2.trans_lt hr
  refine ⟨r.toNNReal,?_,fun v htv hvr=>?_⟩
  · apply NNReal.coe_lt_coe.mp
    rwa [Real.coe_toNNReal _ hr0.le]
  · have H:(v:ℝ)<r:=by
      have H':(v:ℝ)<(r.toNNReal:ℝ):=by exact_mod_cast hvr
      rwa [Real.coe_toNNReal _ hr0.le] at H'
    exact h v (by exact_mod_cast htv) H

theorem actualPalmMarkedPhysicalTagJumpAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑j:Fin 4,p j):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      ∀t:NNReal,0<t→∃(c:ActualPalmCountRegister) (L:ActualPalmConfig),
      (∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→actualPalmMarkedCountRegularization a v=c)∧
      (∀x:Site,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→actualPalmMarkedEnvRegularization a v x=L x)∧
      (∀i:Fin 4,c i<(actualPalmMarkedCountRegularization a t) i→actualPalmArrowGate (i,none) L=true∧
        actualPalmMarkedEnvRegularization a t=L∘actualPalmArrowPermutation (i,none)):=by
  filter_upwards [actualPalmMarkedNoEventuallyMismatchAE ρ hρ hρ1 p hp hpos,actualPalmMarkedEnvRatVariationFiniteAE ρ hρ hρ1 p hp hpos] with a ha hf
  intro t ht
  obtain ⟨lc,hlc,c,hc⟩:=actualPalmMarkedCountRegularizationLeftConstant a t ht
  choose l h using fun x:Site=>actualPalmMarkedEnvLeftLocallyConstant a x t ht hf
  choose L hL using fun x:Site=>(h x).2
  refine ⟨c,L,⟨lc,hlc,hc⟩,fun x=>⟨l x,(h x).1,hL x⟩,?_⟩
  intro i hi
  have H:∀x:Site,actualPalmArrowGate (i,none) L=true∧actualPalmMarkedEnvRegularization a t x=L (actualPalmArrowPermutation (i,none) x):=by
    intro x
    let g:=squeezeSite (actualPalmDirection (actualNearestTagKind i))
    let y:=actualPalmArrowPermutation (i,none) x
    let l0:=max lc (max (l g) (l y))
    have hl0:l0<t:=max_lt hlc (max_lt (h g).1 (h y).1)
    obtain ⟨rc,hrc,hrC⟩:=actualPalmMarkedCountRegularizationRightConstant a t
    obtain ⟨rx,hrx,hrX⟩:=actualPalmMarkedEnvRightLocallyConstant a x t hf
    let r0:=min rc rx
    have hr0:t<r0:=lt_min hrc hrx
    by_contra hbad
    have hbad':actualPalmArrowGate (i,none) L≠true∨actualPalmMarkedEnvRegularization a t x≠L y:=by
      by_contra! h0
      exact hbad h0
    obtain ⟨N,hN⟩:=exists_nat_gt t
    have hb:∀v w:NNReal,l0<v→v<t→t≤w→w<r0→
        actualPalmMarkedJointRegularization a w∈actualPalmMarkedJumpMismatchEvent i x (actualPalmMarkedJointRegularization a v):=by
      intro v w hv hvt htw hw
      have hvC:=hc v (lt_of_le_of_lt (le_max_left _ _) hv) hvt
      have hvG:=hL g v (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hv) hvt
      have hvY:=hL y v (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hv) hvt
      have hwC:=hrC w htw (hw.trans_le (min_le_left _ _))
      have hwX:=hrX w htw (hw.trans_le (min_le_right _ _))
      change actualPalmMarkedCountRegularization a v i<actualPalmMarkedCountRegularization a w i∧
        (actualPalmArrowGate (i,none) (actualPalmMarkedEnvRegularization a v)≠true∨
          actualPalmMarkedEnvRegularization a w x≠actualPalmMarkedEnvRegularization a v y)
      rw [hvC,hwC,hwX,hvY]
      constructor
      · exact hi
      · have he:actualPalmArrowGate (i,none) (actualPalmMarkedEnvRegularization a v)=actualPalmArrowGate (i,none) L:=by
          change (!(actualPalmMarkedEnvRegularization a v g))=(!L g)
          rw [hvG]
        rw [he]
        exact hbad'
    obtain ⟨M,hM⟩:=actualPalmMarkedMismatchDetected a N t l0 r0 ht hN.le hl0 hr0 i x hb
    exact ha N M i x hM
  refine ⟨(H 0).1,?_⟩
  funext x
  exact (H x).2

#print axioms actualPalmMarkedEnvLeftLocallyConstant
#print axioms actualPalmMarkedEnvRightLocallyConstant
#print axioms actualPalmMarkedPhysicalTagJumpAE
end
end ASEPTwoPin
