import ASEPActualPalmHomogeneousBulkCompletedUniformSquaredCutoff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmNonStripCompletedUniformSquaredCutoff (T q α ρ c γ C:ℝ)
    (hT:1≤T) (hq:0≤q) (hα:0<α) (hα1:α<1) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hC:0<C)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (r:ActualGlobalReferenceArrowL2) (hr:Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (f i)) atTop (𝓝 r))
    (g:ActualPalmArrowL2) (hg:Tendsto (fun i=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (f i)) atTop (𝓝 g))
    (Zstar:ℝ≥0∞) (hZstar:Zstar≠⊤)
    (hZ:∀i (μ:ℝ)(hμ:0<μ),
      let t:=fun n:ℕ=>T*((n:ℝ)+1)
      let w:=fun n:ℕ=>((n:ℝ)+1)^(-q)
      let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [t];linarith [show 0≤(n:ℝ) by positivity]
      (∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) μ (t (k+1)) (w (k+1)) α ρ 8 hμ (ht (k+1)) (actualPalmTaggedVelocity p) (actualCloudDegreeLpRestriction (f i).1.1 (k+1)))≤Zstar):

    let P:=fun i n:ℕ=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (P i n) (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n) (actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n)
    let u:=fun j n=>actualCloudDegreeLpRestriction (f j).1.1 n
    ActualDoubleUniformCutoffVanishing (fun i j m=>actualPalmNonStripRaisingPair ρ p (u j (m+1)) (F i (m+2) (F i (m+2) (u j (m+2))))-
        actualPalmNonStripRaisingPair ρ p (F i (m+1) (F i (m+1) (u j (m+1)))) (u j (m+2))):=by
  intro P F u
  let v:=actualPalmTaggedVelocity p
  let D:=fun (Q:GlobalCloudL2→GlobalCloudL2→ℂ) (i j m:ℕ)=>Q (u j (m+1)) (F i (m+2) (F i (m+2) (u j (m+2))))-
        Q (F i (m+1) (F i (m+1) (u j (m+1)))) (u j (m+2))
  let C0:=actualPalmMergedPinPair ρ v (0,0)
  let O:=fun (j:Fin 2) (u g:GlobalCloudL2)=>actualCylinderCoefficientInner g (actualPalmAxisAnchorOrdinaryDifference (0,0) j u)
  let V:=fun (u g:GlobalCloudL2)=>actualCylinderCoefficientInner g (actualPalmVerticalConveyorRaise u)
  let J:=fun (j:TaggedShiftKind) (u g:GlobalCloudL2)=>actualCylinderCoefficientInner g (actualPalmCutRaisingPhysicalCoeff ρ j u)
  let B:=fun (u g:GlobalCloudL2)=>actualBulkPureRaisingWeightedPair ρ actualPalmBulkForwardSites (actualPalmBulkForwardWeight p) u g
  let c0:ℂ:=Real.sqrt (ρ*(1-ρ))
  have hC0:ActualDoubleUniformCutoffVanishing (D C0):=actualPalmCommonCompletedUniformSquaredCutoff T q α ρ c γ C hT hq hα hα1 hc hγ hγ1 hC hρ hρ1 p hp hpos hx hy v (0,0) χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 M1 M2 hM1 hM2 hLip1 hLip2 f r hr Zstar hZstar hZ
  have hOrd (a b:Site) (hab:a=b∨neighbor a b) (axis:Fin 2) (rev:Bool):
      ActualDoubleUniformCutoffVanishing (D (actualOrdinaryPinDeltaPair a b (if rev then Pi.single axis 1 else -(Pi.single axis 1)))):=by
    rcases hab with rfl|hab
    · apply actualDoubleUniformCutoffOfEq _ _ _ actualDoubleUniformCutoffZero
      intro i j m;unfold D;rw [actualOrdinaryPinDeltaPairSame,actualOrdinaryPinDeltaPairSame,sub_zero]
    · exact actualPalmOrdinaryCompletedUniformSquaredCutoff ρ c γ C hc hγ hγ1 hC hρ hρ1 p hp hpos hx hy a b hab axis rev χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 M1 M2 hM1 hM2 hLip1 hLip2 f r hr g hg
  have hO (axis:Fin 2):ActualDoubleUniformCutoffVanishing (D (O axis)):=by
    obtain ⟨ha,hb0⟩:=actualPalmOrdinaryAnchorNeighbor axis
    let a:=squeezeSite (actualPalmDirection (actualPalmAxisForward axis))
    let b:=squeezeSite (-actualPalmDirection (actualPalmAxisForward axis))
    have hA:=hOrd a (0,0) ha axis true
    have hB:=hOrd b (0,0) hb0 axis false
    apply actualDoubleUniformCutoffOfEq _ _ _ (actualDoubleUniformCutoffAdd _ _ hA (actualDoubleUniformCutoffScale (-1) _ hB))
    intro i j m
    unfold O D a b;dsimp only
    rw [actualPalmAxisOrdinaryRaisePairExact,actualPalmAxisOrdinaryRaisePairExact]
    simp
    ring
  have hV:ActualDoubleUniformCutoffVanishing (D V):=by
    have hA:=actualPalmConveyorCompletedUniformSquaredCutoff ρ c γ C hc hγ hγ1 hC hρ hρ1 p hp hpos hx hy false (squeezeSite (0,1)) χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 M1 M2 hM1 hM2 hLip1 hLip2 f r hr
    have hB:=actualPalmConveyorCompletedUniformSquaredCutoff ρ c γ C hc hγ hγ1 hC hρ hρ1 p hp hpos hx hy true (squeezeSite (0,-1)) χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 M1 M2 hM1 hM2 hLip1 hLip2 f r hr
    apply actualDoubleUniformCutoffOfEq _ _ _ (actualDoubleUniformCutoffAdd _ _ hA (actualDoubleUniformCutoffScale (-1) _ hB))
    intro i j m;unfold D V
    rw [actualPalmVerticalConveyorRaisePairExact,actualPalmVerticalConveyorRaisePairExact];ring
  have hJ (tag:TaggedShiftKind) (htag:tag=.horizontalForward∨tag=.verticalForward):ActualDoubleUniformCutoffVanishing (D (J tag)):=by
    have h:=actualPalmCutCompletedUniformSquaredCutoff ρ c γ C hc hγ hγ1 hC hρ hρ1 p hp hpos hx hy tag htag χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 M1 M2 hM1 hM2 hLip1 hLip2 f r hr
    apply actualDoubleUniformCutoffOfEq _ _ _ (actualDoubleUniformCutoffScale (-2*c0) _ h)
    intro i j m;unfold D J c0
    rw [actualPalmCutRaisingPhysicalForm,actualPalmCutRaisingPhysicalForm];ring
  have hB:ActualDoubleUniformCutoffVanishing (D B):=actualPalmHomogeneousBulkCompletedUniformSquaredCutoff ρ actualPalmBulkForwardSites (actualPalmBulkForwardWeight p) actualPalmBulkForwardNeighbors χ1 χ2 hm1 hm2 hb1 hb2 M1 M2 γ c C hM1 hM2 hLip1 hLip2 hγ hγ1 hc hC hρ hρ1 p hp hpos hx hy f r hr
  let K:=fun i j m=>(ρ:ℂ)*D B i j m-2*c0*D C0 i j m+
      (-(ρ:ℂ)*c0)*((v 0:ℂ)*D (O 0) i j m+(v 1:ℂ)*D (O 1) i j m+(v 1:ℂ)*D V i j m)+
      (ρ:ℂ)*((v 0:ℂ)*D (J .horizontalForward) i j m+(v 1:ℂ)*D (J .verticalForward) i j m)
  have hK:ActualDoubleUniformCutoffVanishing K:=by
    unfold K
    apply actualDoubleUniformCutoffAdd
    · apply actualDoubleUniformCutoffAdd
      · apply actualDoubleUniformCutoffOfEq _ _ _ (actualDoubleUniformCutoffAdd _ _ (actualDoubleUniformCutoffScale (ρ:ℂ) _ hB) (actualDoubleUniformCutoffScale (-2*c0) _ hC0))
        intro i j m;ring
      · apply actualDoubleUniformCutoffScale
        apply actualDoubleUniformCutoffAdd
        · exact actualDoubleUniformCutoffAdd _ _ (actualDoubleUniformCutoffScale _ _ (hO 0)) (actualDoubleUniformCutoffScale _ _ (hO 1))
        · exact actualDoubleUniformCutoffScale _ _ hV
    · apply actualDoubleUniformCutoffScale
      exact actualDoubleUniformCutoffAdd _ _ (actualDoubleUniformCutoffScale _ _ (hJ .horizontalForward (Or.inl rfl))) (actualDoubleUniformCutoffScale _ _ (hJ .verticalForward (Or.inr rfl)))
  have hF (i n:ℕ) (hn:0<n) (q:GlobalCloudL2):∀B,B.card≠n→F i n q B=0:=by
    rw [show F i n q=actualFixedCutoffLp n hn (P i n) _ _ q from actualDegreeCutoffPackPos n hn _ _ _ _]
    exact actualFixedCutoffLpHomogeneous n hn _ _ _ q
  apply actualDoubleUniformCutoffOfEq _ K _ hK
  intro i j m
  unfold actualPalmNonStripRaisingPair
  rw [actualPalmFullRemovedRaisingPair ρ p (0,0) (m+1) _ _ (actualCloudDegreeLpHomogeneous _ _) (hF i (m+2) (by omega) _),
    actualPalmFullRemovedRaisingPair ρ p (0,0) (m+1) _ _ (hF i (m+1) (by omega) _) (actualCloudDegreeLpHomogeneous _ _)]
  unfold K D B C0 O V J c0 v
  ring

#print axioms actualPalmNonStripCompletedUniformSquaredCutoff
end
end ASEPTwoPin
