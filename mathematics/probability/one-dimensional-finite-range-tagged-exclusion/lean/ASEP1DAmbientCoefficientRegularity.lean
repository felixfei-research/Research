import ASEP1DActualAmbientEnvRegularity
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem finiteIntLeftWindow (f:NNReal→ℤ→Bool) (L:ℤ→Bool) (t:NNReal) (ht:0<t)
    (h:∀x:ℤ,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→f v x=L x) (W:Finset ℤ):
    ∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→∀x∈W,f v x=L x:=by
  induction W using Finset.induction_on with
  | empty=>exact ⟨0,ht,fun _ _ _ _ hx=>False.elim (Finset.notMem_empty _ hx)⟩
  | @insert x W hx ih=>
    obtain ⟨l,hl,hW⟩:=ih
    obtain ⟨r,hr,hx'⟩:=h x
    refine ⟨max l r,max_lt hl hr,fun v hv hvt y hy=>?_⟩
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hx' v ((le_max_right _ _).trans_lt hv) hvt
    · exact hW v ((le_max_left _ _).trans_lt hv) hvt y hy
theorem finiteIntRightWindow (f:NNReal→ℤ→Bool) (t:NNReal)
    (h:∀x:ℤ,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→f v x=f t x) (W:Finset ℤ):
    ∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→∀x∈W,f v x=f t x:=by
  induction W using Finset.induction_on with
  | empty=>exact ⟨t+1,by exact lt_add_of_pos_right t (by norm_num),fun _ _ _ _ hx=>False.elim (Finset.notMem_empty _ hx)⟩
  | @insert x W hx ih=>
    obtain ⟨l,hl,hW⟩:=ih
    obtain ⟨r,hr,hx'⟩:=h x
    refine ⟨min l r,lt_min hl hr,fun v hv hvr y hy=>?_⟩
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hx' v hv (hvr.trans_le (min_le_right _ _))
    · exact hW v hv (hvr.trans_le (min_le_left _ _)) y hy
def ambientArrowCoefficient (S:Finset ℤ) (b w:ℤ) (F:(ℤ→Bool)→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  F (orderArrowUpdate (actualAmbientOrderEnv S a t) (ambientTagOffset S a t+b) w)-F (actualAmbientOrderEnv S a t)
def ambientArrowCoefficientBefore (S:Finset ℤ) (b w:ℤ) (F:(ℤ→Bool)→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  F (orderArrowUpdate (ambientOrderEnvBefore S a t) (ambientTagOffsetBefore S a t+b) w)-F (ambientOrderEnvBefore S a t)
theorem ambientArrowCoefficient_locallyRegAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (b w R L:ℤ) (hR:0≤R) (hL:0≤L) (hw:|w|≤L) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→leftConstantAt (ambientArrowCoefficient S b w F a) t (ambientArrowCoefficientBefore S b w F a t))∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→ambientArrowCoefficient S b w F a v=ambientArrowCoefficient S b w F a t):=by
  filter_upwards [actualAmbientEnvCoord_locallyRegAE S hS ρ hρ hρ1 p hp,ambientTagOffset_locallyRegAE S hS ρ hρ hρ1 p hp] with a henv hoff
  let W:=Finset.Icc (-(R+2*L)) (R+2*L)
  constructor
  · intro t ht
    obtain ⟨l,hl,hL1⟩:=hoff.1 t ht
    obtain ⟨r,hr,hR1⟩:=finiteIntLeftWindow (fun v=>palmOccupation (actualAmbientOrderEnv S a v)) (palmOccupation (ambientOrderEnvBefore S a t)) t ht (fun x=>(henv x).1 t ht) W
    refine ⟨max l r,max_lt hl hr,fun v hv hvt=>?_⟩
    unfold ambientArrowCoefficient ambientArrowCoefficientBefore
    rw [hL1 v ((le_max_left _ _).trans_lt hv) hvt]
    exact orderArrowIncrement_support R L hR hL (ambientTagOffsetBefore S a t+b) w hw F hF _ _
      (fun x hx=>hR1 v ((le_max_right _ _).trans_lt hv) hvt x (by unfold W;rw [Finset.mem_Icc];exact abs_le.mp hx))
  · intro t
    obtain ⟨l,hl,hL1⟩:=hoff.2 t
    obtain ⟨r,hr,hR1⟩:=finiteIntRightWindow (fun v=>palmOccupation (actualAmbientOrderEnv S a v)) t (fun x=>(henv x).2 t) W
    refine ⟨min l r,lt_min hl hr,fun v hv hvt=>?_⟩
    unfold ambientArrowCoefficient
    rw [hL1 v hv (hvt.trans_le (min_le_left _ _))]
    exact orderArrowIncrement_support R L hR hL (ambientTagOffset S a t+b) w hw F hF _ _
      (fun x hx=>hR1 v hv (hvt.trans_le (min_le_right _ _)) x (by unfold W;rw [Finset.mem_Icc];exact abs_le.mp hx))
#print axioms finiteIntLeftWindow
#print axioms finiteIntRightWindow
#print axioms ambientArrowCoefficient_locallyRegAE
end
end ASEP1D
