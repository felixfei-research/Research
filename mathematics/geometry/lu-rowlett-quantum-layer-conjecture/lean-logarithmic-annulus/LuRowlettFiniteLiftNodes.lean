import LuRowlettQuantitativeLocalInverse
open Set Filter Metric Real
open scoped Topology
namespace LuRowlettLogPotential
noncomputable section

def unitIntervalSet : Set ℝ:=Icc 0 1
def liftGrid (m j:ℕ) : ℝ := (j:ℝ)/(m:ℝ)

def finiteLiftNode {X Y:Type*} [MetricSpace X] [MetricSpace Y]
    {F:X→Y} {K:Set X} {δ:ℝ} (Q:QuantitativeCharts F K δ)
    (H:ℝ→ℝ→Y) (b:X) (m:ℕ) : ℕ→ℝ→X
  | 0 => fun _=>b
  | j+1 => fun s=>Q.inv (finiteLiftNode Q H b m j s) (H s (liftGrid m (j+1)))

theorem liftGridMem (m j:ℕ) (hm:0<m) (hj:j≤m) : liftGrid m j∈unitIntervalSet := by
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  exact ⟨by unfold liftGrid; positivity, (div_le_one hmR).2 (by exact_mod_cast hj)⟩

theorem gridDistance (m j:ℕ) (hm:0<m) :
    |liftGrid m (j+1)-liftGrid m j|=1/(m:ℝ) := by
  unfold liftGrid
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  rw [←sub_div,show ((j+1:ℕ):ℝ)-(j:ℝ)=1 by push_cast; ring,abs_of_nonneg (by positivity)]

variable {X Y:Type*} [MetricSpace X] [MetricSpace Y]
    {F:X→Y} {b:X} {δ L:ℝ}
    (Q:QuantitativeCharts F (closedBall b (4*L+1)) δ) (H:ℝ→ℝ→Y)
    (hL:0≤L)
    (hH:∀ s∈unitIntervalSet,∀ t∈unitIntervalSet,∀ u∈unitIntervalSet,dist (H s t) (H s u)≤L*|t-u|)
    (hstart:∀ s∈unitIntervalSet,H s 0=F b)
    (m:ℕ) (hm:0<m) (hsmall:L/(m:ℝ)<δ/4)

include hL hH hstart hm hsmall in
theorem finiteLiftNodeProperties (j:ℕ) (hj:j≤m) (s:ℝ) (hs:s∈unitIntervalSet) :
    F (finiteLiftNode Q H b m j s)=H s (liftGrid m j) ∧
    dist (finiteLiftNode Q H b m j s) b≤2*L*liftGrid m j := by
  induction j with
  | zero => simp [finiteLiftNode,liftGrid,hstart s hs]
  | succ j ih =>
    have hlt:j≤m:=Nat.le_of_succ_le hj
    obtain ⟨he,hd⟩:=ih hlt
    let x:=finiteLiftNode Q H b m j s
    have hx:x∈closedBall b (4*L+1):=by
      rw [mem_closedBall]
      have hle:=mul_le_mul_of_nonneg_left (liftGridMem m j hm hlt).2 (show 0≤2*L by linarith)
      dsimp [x]
      linarith
    have hstep:dist (H s (liftGrid m (j+1))) (F x)≤L/(m:ℝ):=by
      rw [show F x=H s (liftGrid m j) from he]
      have h:=hH s hs (liftGrid m (j+1)) (liftGridMem m (j+1) hm hj) (liftGrid m j) (liftGridMem m j hm hlt)
      rw [gridDistance m j hm] at h
      simpa [div_eq_mul_inv] using h
    have hstep':dist (H s (liftGrid m (j+1))) (F x)<δ:=by linarith [Q.δpos]
    refine ⟨Q.right_inv x hx _ hstep',?_⟩
    have hi:=Q.near x hx (H s (liftGrid m (j+1))) hstep'
    have ht:=dist_triangle (Q.inv x (H s (liftGrid m (j+1)))) x b
    have hg:liftGrid m (j+1)=liftGrid m j+1/(m:ℝ):=by unfold liftGrid; push_cast; rw [add_div]
    change dist (Q.inv x (H s (liftGrid m (j+1)))) b≤_
    change dist x b≤2*L*liftGrid m j at hd
    calc
      _ ≤ dist (Q.inv x (H s (liftGrid m (j+1)))) x+dist x b:=ht
      _ ≤ 2*(L/(m:ℝ))+2*L*liftGrid m j:=add_le_add (hi.trans (mul_le_mul_of_nonneg_left hstep (by norm_num))) hd
      _ = _ := by rw [hg]; ring

include hL hH hstart hm hsmall in
theorem finiteLiftNodeContinuous (hcont:∀ t,ContinuousOn (fun s=>H s t) unitIntervalSet)
    (j:ℕ) (hj:j≤m) :
    ContinuousOn (finiteLiftNode Q H b m j) unitIntervalSet := by
  induction j with
  | zero => exact continuous_const.continuousOn
  | succ j ih =>
    have hj':j≤m:=Nat.le_of_succ_le hj
    have hf:=ih hj'
    have hp:ContinuousOn (fun s=>(finiteLiftNode Q H b m j s,H s (liftGrid m (j+1)))) unitIntervalSet:=
      hf.prodMk (hcont _)
    apply Q.inverseContinuousOn.comp hp
    intro s hs
    obtain ⟨he,hd⟩:=finiteLiftNodeProperties Q H hL hH hstart m hm hsmall j hj' s hs
    constructor
    · rw [mem_closedBall]
      have hh:=mul_le_mul_of_nonneg_left (liftGridMem m j hm hj').2 (show 0≤2*L by linarith)
      dsimp; linarith
    · change dist (H s (liftGrid m (j+1))) (F (finiteLiftNode Q H b m j s))<δ/4
      rw [he]
      have h:=hH s hs (liftGrid m (j+1)) (liftGridMem m (j+1) hm hj) (liftGrid m j) (liftGridMem m j hm hj')
      rw [gridDistance m j hm] at h
      exact h.trans_lt (by simpa [div_eq_mul_inv] using hsmall)

#print axioms finiteLiftNodeProperties
#print axioms finiteLiftNodeContinuous
end
end LuRowlettLogPotential
