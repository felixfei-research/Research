import LuRowlettFiniteLiftNodes
open Set Filter Metric Real
open scoped Topology
namespace LuRowlettLogPotential
noncomputable section

variable {X Y:Type*} [MetricSpace X] [MetricSpace Y]
    {F:X→Y} {b:X} {δ L:ℝ}
    (Q:QuantitativeCharts F (closedBall b (4*L+1)) δ) (H:ℝ→ℝ→Y)
    (hL:0≤L)
    (hH:∀ s∈unitIntervalSet,∀ t∈unitIntervalSet,∀ u∈unitIntervalSet,dist (H s t) (H s u)≤L*|t-u|)
    (hstart:∀ s∈unitIntervalSet,H s 0=F b)
    (m:ℕ) (hm:0<m) (hsmall:L/(m:ℝ)<δ/4)

include hm in
theorem liftGridSelf : liftGrid m m=1:=by unfold liftGrid; exact div_self (by exact_mod_cast hm.ne')

include hL in
theorem constantLiftNodes (hconst:∀ t,H 0 t=F b) (j:ℕ) :
    finiteLiftNode Q H b m j 0=b := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change Q.inv (finiteLiftNode Q H b m j 0) (H 0 (liftGrid m (j+1)))=b
    rw [ih,hconst]
    exact Q.center b (mem_closedBall_self (by linarith))

include hL hH hstart hm hsmall in
theorem finiteLiftEndpointsClosed (hcont:∀ t,ContinuousOn (fun s=>H s t) unitIntervalSet)
    (hend:∀ s∈unitIntervalSet,H s 1=F b)
    (hconst:∀ t,H 0 t=F b) :
    ∀ s∈unitIntervalSet,finiteLiftNode Q H b m m s=b := by
  let E:=fun s=>dist (finiteLiftNode Q H b m m s) b
  have hE:ContinuousOn E unitIntervalSet:=by
    exact continuous_dist.continuousOn.comp ((finiteLiftNodeContinuous Q H hL hH hstart m hm hsmall hcont m le_rfl).prodMk continuous_const.continuousOn) (fun _ _=>Set.mem_univ _)
  have hE0:E 0=0:=by unfold E; rw [constantLiftNodes Q H hL m hconst,dist_self]
  have hmem0:(0:ℝ)∈unitIntervalSet:=⟨le_rfl,zero_le_one⟩
  have hb:b∈closedBall b (4*L+1):=mem_closedBall_self (by linarith)
  have hgap:∀ s∈unitIntervalSet,E s<4*δ→finiteLiftNode Q H b m m s=b:=by
    intro s hs hnear
    obtain ⟨he,_⟩:=finiteLiftNodeProperties Q H hL hH hstart m hm hsmall m le_rfl s hs
    rw [liftGridSelf m hm,hend s hs] at he
    have h:=Q.unique b hb (F b) (by rw [dist_self]; exact Q.δpos) _ hnear he
    rw [Q.center b hb] at h; exact h
  intro s hs
  by_contra hne
  have hfar:4*δ≤E s:=le_of_not_gt (fun h=>hne (hgap s hs h))
  have hi:(2*δ)∈Icc (E 0) (E s):=by rw [hE0]; exact ⟨by linarith [Q.δpos],by linarith [Q.δpos]⟩
  have hspan: Icc (E 0) (E s) ⊆ E '' unitIntervalSet:=
    isPreconnected_Icc.intermediate_value hmem0 hs hE
  obtain ⟨t,ht,he⟩:=hspan hi
  have htclose:E t<4*δ:=by linarith [Q.δpos]
  have hzero:E t=0:=by unfold E; rw [hgap t ht htclose,dist_self]
  linarith [Q.δpos]

#print axioms finiteLiftEndpointsClosed
end
end LuRowlettLogPotential
