import ASEPFiniteRangeMarkedRightCountModification
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedCountRegularization (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal):(ASEPFiniteRangeCountRegister D):=
  fun i=>asepFiniteRangeMarkedRightCount D a t i

theorem asepFiniteRangeMarkedCountRegularizationMono (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    Monotone (asepFiniteRangeMarkedCountRegularization D a):=
  fun _ _ h i=>asepFiniteRangeMarkedRightCountMono D a i h

theorem asepFiniteRangeMarkedCountRegularizationMeasurable (D:Finset Site) (t:NNReal):
    Measurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>asepFiniteRangeMarkedCountRegularization D a t):=
  measurable_pi_lambda _ fun i=>asepFiniteRangeMarkedRightCountMeasurable D t i

theorem asepFiniteRangeMarkedCountRegularizationRightConstant (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal):
    ∃u:NNReal,t<u∧∀v:NNReal,t≤v→v<u→asepFiniteRangeMarkedCountRegularization D a v=asepFiniteRangeMarkedCountRegularization D a t:=by
  by_cases hD:D.Nonempty
  · letI:Nonempty {z:Site // z∈D}:=⟨⟨hD.choose,hD.choose_spec⟩⟩
    choose u hu using fun i:{z:Site // z∈D}=>asepFiniteRangeMarkedRightCountRightConstant D a i t
    let U:NNReal:=Finset.univ.inf' (Finset.univ_nonempty) u
    refine ⟨U,?_,fun v htv hv=>?_⟩
    · exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _=>(hu i).1
    · funext i
      exact (hu i).2 v htv (lt_of_lt_of_le hv (Finset.inf'_le _ (Finset.mem_univ i)))
  · refine ⟨t+1,by simp,fun v _ _=>?_⟩
    funext i
    exact False.elim (hD ⟨i.val,i.property⟩)

theorem asepFiniteRangeMarkedCountRegularizationLeftConstant (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal) (ht:0<t):
    ∃u:NNReal,u<t∧∃c:(ASEPFiniteRangeCountRegister D),∀v:NNReal,u<v→v<t→asepFiniteRangeMarkedCountRegularization D a v=c:=by
  by_cases hD:D.Nonempty
  · letI:Nonempty {z:Site // z∈D}:=⟨⟨hD.choose,hD.choose_spec⟩⟩
    choose u hu using fun i:{z:Site // z∈D}=>asepFiniteRangeMarkedRightCountLeftConstant D a i t ht
    choose c hc using fun i:{z:Site // z∈D}=>(hu i).2
    let U:NNReal:=Finset.univ.sup' (Finset.univ_nonempty) u
    refine ⟨U,?_,c,fun v huv hv=>?_⟩
    · exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _=>(hu i).1
    · funext i
      exact hc i v (lt_of_le_of_lt (Finset.le_sup' _ (Finset.mem_univ i)) huv) hv
  · refine ⟨0,ht,0,fun v _ _=>?_⟩
    funext i
    exact False.elim (hD ⟨i.val,i.property⟩)

theorem asepFiniteRangeMarkedCountRegularizationModification (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (t:NNReal):
    ∀ᵐ a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      asepFiniteRangeMarkedCountRegularization D a t=(asepFiniteRangeMarkedPathState D a t).2:=by
  have H:∀ᵐ a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀i:{z:Site // z∈D},
      asepFiniteRangeMarkedRightCount D a t i=(asepFiniteRangeMarkedPathState D a t).2 i:=by
    rw [ae_all_iff]
    exact asepFiniteRangeMarkedRightCountModificationAE D ρ hρ hρ1 p hp t
  filter_upwards [H] with a ha
  funext i
  exact ha i

def asepFiniteRangeMarkedCountRegularizedState (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal):(ASEPFiniteRangeMarkedState D):=
  ((asepFiniteRangeMarkedPathState D a t).1,asepFiniteRangeMarkedCountRegularization D a t)

theorem asepFiniteRangeMarkedCountRegularizedStateMeasurable (D:Finset Site) (t:NNReal):
    Measurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>asepFiniteRangeMarkedCountRegularizedState D a t):=
  (measurable_fst.comp (asepFiniteRangeMarkedPathStateMeasurable D t)).prodMk (asepFiniteRangeMarkedCountRegularizationMeasurable D t)

theorem asepFiniteRangeMarkedCountRegularizedStateModification (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (t:NNReal):
    ∀ᵐ a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      asepFiniteRangeMarkedCountRegularizedState D a t=asepFiniteRangeMarkedPathState D a t:=by
  filter_upwards [asepFiniteRangeMarkedCountRegularizationModification D ρ hρ hρ1 p hp t] with a ha
  exact Prod.ext rfl ha

theorem asepFiniteRangeMarkedCountRegularizedGridLaw (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Finset NNReal) (hS:S.Nonempty):
    Measure.map (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun i=>asepFiniteRangeMarkedCountRegularizedState D a (actualPalmMarkedTimeGrid S hS i))
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp S hS:=by
  rw [←asepFiniteRangeMarkedRealTimeDecodedGridLaw]
  apply Measure.map_congr
  have H:∀ᵐ a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀i:Fin (actualPalmMarkedTimeSize S+1),
      asepFiniteRangeMarkedCountRegularizedState D a (actualPalmMarkedTimeGrid S hS i)=asepFiniteRangeMarkedPathState D a (actualPalmMarkedTimeGrid S hS i):=by
    rw [ae_all_iff]
    exact fun i=>asepFiniteRangeMarkedCountRegularizedStateModification D ρ hρ hρ1 p hp _
  filter_upwards [H] with a ha
  funext i;exact ha i

#print axioms asepFiniteRangeMarkedCountRegularizationMono
#print axioms asepFiniteRangeMarkedCountRegularizationMeasurable
#print axioms asepFiniteRangeMarkedCountRegularizationRightConstant
#print axioms asepFiniteRangeMarkedCountRegularizationLeftConstant
#print axioms asepFiniteRangeMarkedCountRegularizationModification
#print axioms asepFiniteRangeMarkedCountRegularizedStateMeasurable
#print axioms asepFiniteRangeMarkedCountRegularizedStateModification
#print axioms asepFiniteRangeMarkedCountRegularizedGridLaw
end
end ASEPTwoPin
