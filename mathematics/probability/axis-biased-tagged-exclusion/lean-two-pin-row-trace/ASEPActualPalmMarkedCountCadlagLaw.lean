import ASEPActualPalmMarkedRightCountModification
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedCountRegularization (a:ActualPalmMarkedRealTimePath) (t:NNReal):ActualPalmCountRegister:=
  fun i=>actualPalmMarkedRightCount a t i

theorem actualPalmMarkedCountRegularizationMono (a:ActualPalmMarkedRealTimePath):
    Monotone (actualPalmMarkedCountRegularization a):=
  fun _ _ h i=>actualPalmMarkedRightCountMono a i h

theorem actualPalmMarkedCountRegularizationMeasurable (t:NNReal):
    Measurable (fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedCountRegularization a t):=
  measurable_pi_lambda _ fun i=>actualPalmMarkedRightCountMeasurable t i

theorem actualPalmMarkedCountRegularizationRightConstant (a:ActualPalmMarkedRealTimePath) (t:NNReal):
    ∃u:NNReal,t<u∧∀v:NNReal,t≤v→v<u→actualPalmMarkedCountRegularization a v=actualPalmMarkedCountRegularization a t:=by
  choose u hu using fun i:Fin 4=>actualPalmMarkedRightCountRightConstant a i t
  let U:NNReal:=Finset.univ.inf' (Finset.univ_nonempty) u
  refine ⟨U,?_,fun v htv hv=>?_⟩
  · exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _=>(hu i).1
  · funext i
    exact (hu i).2 v htv (lt_of_lt_of_le hv (Finset.inf'_le _ (Finset.mem_univ i)))

theorem actualPalmMarkedCountRegularizationLeftConstant (a:ActualPalmMarkedRealTimePath) (t:NNReal) (ht:0<t):
    ∃u:NNReal,u<t∧∃c:ActualPalmCountRegister,∀v:NNReal,u<v→v<t→actualPalmMarkedCountRegularization a v=c:=by
  choose u hu using fun i:Fin 4=>actualPalmMarkedRightCountLeftConstant a i t ht
  choose c hc using fun i:Fin 4=>(hu i).2
  let U:NNReal:=Finset.univ.sup' (Finset.univ_nonempty) u
  refine ⟨U,?_,c,fun v huv hv=>?_⟩
  · exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _=>(hu i).1
  · funext i
    exact hc i v (lt_of_le_of_lt (Finset.le_sup' _ (Finset.mem_univ i)) huv) hv

theorem actualPalmMarkedCountRegularizationModification (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:NNReal):
    ∀ᵐ a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      actualPalmMarkedCountRegularization a t=(actualPalmMarkedPathState a t).2:=by
  have H:∀ᵐ a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀i:Fin 4,
      actualPalmMarkedRightCount a t i=(actualPalmMarkedPathState a t).2 i:=by
    rw [ae_all_iff]
    exact actualPalmMarkedRightCountModificationAE ρ hρ hρ1 p hp t
  filter_upwards [H] with a ha
  funext i
  exact ha i

def actualPalmMarkedCountRegularizedState (a:ActualPalmMarkedRealTimePath) (t:NNReal):ActualPalmMarkedState:=
  ((actualPalmMarkedPathState a t).1,actualPalmMarkedCountRegularization a t)

theorem actualPalmMarkedCountRegularizedStateMeasurable (t:NNReal):
    Measurable (fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedCountRegularizedState a t):=
  (measurable_fst.comp (actualPalmMarkedPathStateMeasurable t)).prodMk (actualPalmMarkedCountRegularizationMeasurable t)

theorem actualPalmMarkedCountRegularizedStateModification (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:NNReal):
    ∀ᵐ a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      actualPalmMarkedCountRegularizedState a t=actualPalmMarkedPathState a t:=by
  filter_upwards [actualPalmMarkedCountRegularizationModification ρ hρ hρ1 p hp t] with a ha
  exact Prod.ext rfl ha

theorem actualPalmMarkedCountRegularizedGridLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Finset NNReal) (hS:S.Nonempty):
    Measure.map (fun a:ActualPalmMarkedRealTimePath=>fun i=>actualPalmMarkedCountRegularizedState a (actualPalmMarkedTimeGrid S hS i))
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp S hS:=by
  rw [←actualPalmMarkedRealTimeDecodedGridLaw]
  apply Measure.map_congr
  have H:∀ᵐ a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀i:Fin (actualPalmMarkedTimeSize S+1),
      actualPalmMarkedCountRegularizedState a (actualPalmMarkedTimeGrid S hS i)=actualPalmMarkedPathState a (actualPalmMarkedTimeGrid S hS i):=by
    rw [ae_all_iff]
    exact fun i=>actualPalmMarkedCountRegularizedStateModification ρ hρ hρ1 p hp _
  filter_upwards [H] with a ha
  funext i;exact ha i

#print axioms actualPalmMarkedCountRegularizationMono
#print axioms actualPalmMarkedCountRegularizationMeasurable
#print axioms actualPalmMarkedCountRegularizationRightConstant
#print axioms actualPalmMarkedCountRegularizationLeftConstant
#print axioms actualPalmMarkedCountRegularizationModification
#print axioms actualPalmMarkedCountRegularizedStateMeasurable
#print axioms actualPalmMarkedCountRegularizedStateModification
#print axioms actualPalmMarkedCountRegularizedGridLaw
end
end ASEPTwoPin
