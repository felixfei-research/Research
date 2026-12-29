import ASEPActualPalmStripCompletedUniformCutoff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualDoubleUniformCutoffPrependZero (D:ℕ→ℕ→ℕ→ℂ) (h0:∀i j,D i j 0=0)
    (h:ActualDoubleUniformCutoffVanishing (fun i j m=>D i j (m+1))):
    ActualDoubleUniformCutoffVanishing D:=by
  intro ε hε
  obtain ⟨N,hN⟩:=h ε hε
  refine ⟨N,fun i hi j hj I=>?_⟩
  let J:= (I.filter fun k=>k≠0).image (fun k=>k-1)
  have hsum:∑k∈I,‖D i j k‖=∑k∈I.filter (fun k=>k≠0),‖D i j k‖:=by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h:k=0
    · subst k;simp [h0]
    · simp [h]
  rw [hsum]
  have he:∑k∈J,‖D i j (k+1)‖=∑k∈I.filter (fun k=>k≠0),‖D i j k‖:=by
    unfold J
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [show k-1+1=k by have hh: k≠0:=(Finset.mem_filter.mp hk).2;omega]
    · intro a ha b hb he
      have ha0:a≠0:=(Finset.mem_filter.mp ha).2
      have hb0:b≠0:=(Finset.mem_filter.mp hb).2
      change a-1=b-1 at he
      omega
  rw [←he]
  exact hN i hi j hj J

theorem actualFlatDiscrepancyPackSquaredZero (ρ:ℝ) (axis:Fin 2) (n:ℕ) (hn:0<n)
    (P:UnitTorus2→ℝ) (hp:Measurable P) (hb:∀z,0≤P z∧P z≤1) (g:GlobalCloudL2) (hg:∀B,B.card≠n→g B=0):
    (actualFlatBulkPreserveDiscrepancy ρ n (if axis=0 then (1,0) else (0,1))
      (if axis=0 then horizontalShiftEquiv 1 else tyEquiv)
      (actualDegreeCutoffPack n P hp hb (actualDegreeCutoffPack n P hp hb g)) g).re=0:=by
  let v:Site:=if axis=0 then (1,0) else (0,1)
  let e:=if axis=0 then horizontalShiftEquiv 1 else tyEquiv
  rw [actualDegreeCutoffPackPos n hn,actualDegreeCutoffPackPos n hn]
  let F:=actualFixedCutoffLp n hn P hp hb
  change (actualFlatBulkPreserveDiscrepancy ρ n v e (F (F g)) g).re=0
  have hv:neighbor (0,0) v:=by fin_cases axis <;> norm_num [v,neighbor]
  have hv0:v≠0:=by fin_cases axis <;> decide
  have ho: (actualOrdinaryTranslationSkewPair e (F (F g)) g).re=0:=by
    unfold e
    rw [←actualPalmOrdinaryAxisEquiv axis]
    exact actualMeanOrdinarySquaredCutoffZero n hn P hp hb (Pi.single axis 1) g
  rw [actualFlatBulkPreserveDiscrepancyExact ρ n v hv hv0 e _ _ (actualFixedCutoffLpHomogeneous _ _ _ _ _ _) hg]
  have hh:=actualFlatBulkSquaredCutoffZero ρ v hv hv0 n hn P hp hb g hg
  change (actualHomogeneousPureBulkPair ρ v g (F (F g))+(1-(ρ:ℂ))*actualOrdinaryTranslationSkewPair e (F (F g)) g-(ρ:ℂ)*actualOrdinaryTranslationSkewPair e (F (F g)) g).re=0
  simp [Complex.add_re,Complex.sub_re,Complex.mul_re,ho,show (actualHomogeneousPureBulkPair ρ v g (F (F g))).re=0 from hh]

theorem actualPalmSameDegreeCompletedUniformSquaredCutoff (ρ c γ C:ℝ) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hC:0<C) (hC1:C≤1)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (r:ActualGlobalReferenceArrowL2) (hr:Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (f i)) atTop (𝓝 r))
:
    let P:=fun i n:ℕ=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (P i n) (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n) (actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n)
    let u:=fun j n=>actualCloudDegreeLpRestriction (f j).1.1 n
    ActualDoubleUniformCutoffVanishing (fun i j m=>(actualPalmSameDegreeNonStripRemainder ρ p (m+1)
      (F i (m+1) (F i (m+1) (u j (m+1)))) (u j (m+1))).re):=by
  intro P F u
  let V:=actualPalmTaggedVelocity p
  let Q:=fun i j m=>F i (m+1) (F i (m+1) (u j (m+1)))
  let G:=fun j m=>u j (m+1)
  let K:=fun tag i j m=>((actualPhysicalPinnedAnchorForm ρ tag (Q i j m) (G j m)).re:ℂ)
  let M:=fun i j m=>((actualMeanConveyorRemainderForm (Q i j m) (G j m)).re:ℂ)
  have hK (tag:TaggedShiftKind) (ht:tag=.horizontalForward∨tag=.verticalForward):ActualDoubleUniformCutoffVanishing (K tag):=by
    apply actualDoubleUniformCutoffPrependZero
    · intro i j
      unfold K Q G
      rw [actualPhysicalPinnedAnchorFormDegreeOneZero]
      · simp
      · rw [show 0+1=1 by omega]
        rw [show F i 1 (F i 1 (u j 1))=actualFixedCutoffLp 1 (by omega) (P i 1) _ _ (F i 1 (u j 1)) from actualDegreeCutoffPackPos _ (by omega) _ _ _ _]
        exact actualFixedCutoffLpHomogeneous _ _ _ _ _ _
    · exact actualPalmPinnedCompletedUniformSquaredCutoff ρ c γ C hc hγ hγ1 hC hC1 hρ hρ1 p hp hpos hx hy tag ht χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 f r hr
  have hOrd (i j m:ℕ):(actualOrdinaryTranslationSkewPair tyEquiv (Q i j m) (G j m)).re=0:=by
    unfold Q G F
    rw [actualDegreeCutoffPackPos _ (by omega),actualDegreeCutoffPackPos _ (by omega)]
    rw [←show jointSiteShiftEquiv (Pi.single (1:Fin 2) 1)=tyEquiv by rw [actualPalmOrdinaryAxisEquiv];simp]
    exact actualMeanOrdinarySquaredCutoffZero _ (by omega) _ _ _ _ _
  have hM:ActualDoubleUniformCutoffVanishing M:=by
    apply actualDoubleUniformCutoffOfEq _ _ _ (actualPalmMeanConveyorCompletedUniformSquaredCutoff ρ c γ C hc hγ hγ1 hC hC1 hρ hρ1 p hp hpos hx hy χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 f r hr)
    intro i j m
    unfold M actualMeanConveyorRemainderForm
    rw [Complex.sub_re,hOrd,sub_zero]
  have hFlat (axis:Fin 2) (i j m:ℕ):
    (actualFlatBulkPreserveDiscrepancy ρ (m+1) (if axis=0 then (1,0) else (0,1))
      (if axis=0 then horizontalShiftEquiv 1 else tyEquiv) (Q i j m) (G j m)).re=0:=
    actualFlatDiscrepancyPackSquaredZero ρ axis (m+1) (by omega) _ _ _ _ (actualCloudDegreeLpHomogeneous _ _)
  have h:=actualDoubleUniformCutoffAdd _ _ (actualDoubleUniformCutoffScale (((V 0/2:ℝ):ℂ)) _ (hK .horizontalForward (.inl rfl)))
    (actualDoubleUniformCutoffScale (((V 1/2:ℝ):ℂ)) _ (actualDoubleUniformCutoffAdd _ _ (hK .verticalForward (.inr rfl)) (actualDoubleUniformCutoffScale ((1-ρ:ℝ):ℂ) _ hM)))
  apply actualDoubleUniformCutoffOfEq _ _ _ h
  intro i j m
  change ((actualPalmSameDegreeNonStripRemainder ρ p (m+1) (Q i j m) (G j m)).re:ℂ)=_
  have hX:=hFlat 0 i j m
  have hY:=hFlat 1 i j m
  change (actualFlatBulkPreserveDiscrepancy ρ (m+1) (1,0) (horizontalShiftEquiv 1) (Q i j m) (G j m)).re=0 at hX
  change (actualFlatBulkPreserveDiscrepancy ρ (m+1) (0,1) tyEquiv (Q i j m) (G j m)).re=0 at hY
  unfold actualPalmSameDegreeNonStripRemainder K M V
  simp only [Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,hX,hY]
  norm_num
  <;> push_cast <;> ring

#print axioms actualDoubleUniformCutoffPrependZero
#print axioms actualFlatDiscrepancyPackSquaredZero
#print axioms actualPalmSameDegreeCompletedUniformSquaredCutoff
end
end ASEPTwoPin
