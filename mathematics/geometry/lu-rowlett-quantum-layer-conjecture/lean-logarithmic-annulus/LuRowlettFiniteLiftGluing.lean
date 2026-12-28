import LuRowlettFiniteLiftCells
open Set Filter Metric Real
open scoped Topology
namespace LuRowlettLogPotential
noncomputable section

def liftThrough {X Y:Type*} [MetricSpace X] [MetricSpace Y]
    {F:X→Y} {K:Set X} {δ:ℝ} (Q:QuantitativeCharts F K δ)
    (H:ℝ→ℝ→Y) (b:X) (m:ℕ) : ℕ→(ℝ×ℝ)→X
  | 0 => fun _=>b
  | j+1 => fun p=>if p.2≤liftGrid m j then liftThrough Q H b m j p else liftCell Q H b m j p

variable {X Y:Type*} [MetricSpace X] [MetricSpace Y]
    {F:X→Y} {b:X} {δ L:ℝ}
    (Q:QuantitativeCharts F (closedBall b (4*L+1)) δ) (H:ℝ→ℝ→Y)
    (hL:0≤L)
    (hH:∀ s∈unitIntervalSet,∀ t∈unitIntervalSet,∀ u∈unitIntervalSet,dist (H s t) (H s u)≤L*|t-u|)
    (hstart:∀ s∈unitIntervalSet,H s 0=F b)
    (m:ℕ) (hm:0<m) (hsmall:L/(m:ℝ)<δ/4)

include hm in
theorem gridStrict (j:ℕ) : liftGrid m j<liftGrid m (j+1):=by
  rw [gridStep]; exact lt_add_of_pos_right _ (by positivity)

include hm in
theorem liftThroughEndpoint (j:ℕ) (s:ℝ) :
    liftThrough Q H b m j (s,liftGrid m j)=finiteLiftNode Q H b m j s := by
  cases j with
  | zero => rfl
  | succ j =>
    change (if liftGrid m (j+1)≤liftGrid m j then _ else _) = _
    rw [if_neg (not_le.mpr (gridStrict m hm j))]
    exact liftCellEnd Q H m j s

theorem liftThroughOldStrip (j:ℕ) :
    EqOn (liftThrough Q H b m (j+1)) (liftThrough Q H b m j) (liftStrip m j) := by
  intro p hp
  change (if p.2≤liftGrid m j then _ else _) = _
  rw [if_pos hp.2.2]

include hL hH hstart hm hsmall in
theorem liftThroughNewCell (j:ℕ) (hj:j<m) :
    EqOn (liftThrough Q H b m (j+1)) (liftCell Q H b m j) (liftCellSet m j) := by
  intro p hp
  change (if p.2≤liftGrid m j then _ else _) = _
  split_ifs with h
  · have he:p.2=liftGrid m j:=le_antisymm h hp.2.1
    have hp':p=(p.1,liftGrid m j):=Prod.ext rfl he
    rw [hp',liftThroughEndpoint Q H m hm j p.1,liftCellStart Q H hL hH hstart m hm hsmall j hj p.1 hp.1]
  · rfl

include hL hH hstart hm hsmall in
theorem liftThroughProperties (j:ℕ) (hj:j≤m)
    (hcont:ContinuousOn (fun p : ℝ×ℝ=>H p.1 p.2) (unitIntervalSet×ˢ unitIntervalSet)) :
    ContinuousOn (liftThrough Q H b m j) (liftStrip m j) ∧
    (∀ p∈liftStrip m j,F (liftThrough Q H b m j p)=H p.1 p.2 ∧
      dist (liftThrough Q H b m j p) b≤2*L*p.2) := by
  induction j with
  | zero =>
    refine ⟨continuous_const.continuousOn,?_⟩
    intro p hp
    have ht:p.2=0:=le_antisymm (by simpa [liftGrid] using hp.2.2) hp.2.1
    simp [liftThrough,ht,hstart p.1 hp.1]
  | succ j ih =>
    obtain ⟨hc,hp⟩:=ih (Nat.le_of_succ_le hj)
    have hj':j<m:=hj
    have hOld:=liftThroughOldStrip Q H m j
    have hNew:=liftThroughNewCell Q H hL hH hstart m hm hsmall j hj'
    have hS:IsClosed (liftStrip m j):=isClosed_Icc.prod isClosed_Icc
    have hC:IsClosed (liftCellSet m j):=isClosed_Icc.prod isClosed_Icc
    have hcontNew:=liftCellContinuous Q H hL hH hstart m hm hsmall hcont j hj'
    refine ⟨?_,?_⟩
    · rw [←liftStripUnion m j hm]; exact (hc.congr hOld).union_of_isClosed (hcontNew.congr hNew) hS hC
    · intro p hp'
      rw [←liftStripUnion m j hm] at hp'
      rcases hp' with h|h
      · rw [hOld h]; exact hp p h
      · rw [hNew h]; exact liftCellProperties Q H hL hH hstart m hm hsmall j hj' p h

#print axioms liftThroughProperties
end
end LuRowlettLogPotential
