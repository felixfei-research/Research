import LuRowlettFiniteLiftEndpoints
open Set Filter Metric Real
open scoped Topology
namespace LuRowlettLogPotential
noncomputable section

def liftStrip (m j:ℕ) : Set (ℝ×ℝ) := unitIntervalSet ×ˢ Icc 0 (liftGrid m j)
def liftCellSet (m j:ℕ) : Set (ℝ×ℝ) := unitIntervalSet ×ˢ Icc (liftGrid m j) (liftGrid m (j+1))
def liftCell {X Y:Type*} [MetricSpace X] [MetricSpace Y]
    {F:X→Y} {K:Set X} {δ:ℝ} (Q:QuantitativeCharts F K δ)
    (H:ℝ→ℝ→Y) (b:X) (m j:ℕ) (p:ℝ×ℝ) : X :=
  Q.inv (finiteLiftNode Q H b m j p.1) (H p.1 p.2)

theorem gridStep (m j:ℕ) : liftGrid m (j+1)=liftGrid m j+1/(m:ℝ):=by
  unfold liftGrid; push_cast; rw [add_div]

theorem gridMono (m j:ℕ) (hm:0<m) : liftGrid m j≤liftGrid m (j+1):=by
  rw [gridStep]; exact le_add_of_nonneg_right (by positivity)

theorem liftStripUnion (m j:ℕ) (hm:0<m) :
    liftStrip m j ∪ liftCellSet m j=liftStrip m (j+1):=by
  ext p
  change (p.1∈unitIntervalSet ∧ (0≤p.2 ∧ p.2≤liftGrid m j)) ∨
    (p.1∈unitIntervalSet ∧ (liftGrid m j≤p.2 ∧ p.2≤liftGrid m (j+1))) ↔
    p.1∈unitIntervalSet ∧ (0≤p.2 ∧ p.2≤liftGrid m (j+1))
  have h:=gridMono m j hm
  have hz:0≤liftGrid m j:=by unfold liftGrid; positivity
  constructor
  · rintro (⟨h1,h2,h3⟩|⟨h1,h2,h3⟩)
    · exact ⟨h1,h2,h3.trans h⟩
    · exact ⟨h1,hz.trans h2,h3⟩
  · rintro ⟨h1,h2,h3⟩
    rcases le_total p.2 (liftGrid m j) with hc|hc
    · exact Or.inl ⟨h1,h2,hc⟩
    · exact Or.inr ⟨h1,hc,h3⟩

variable {X Y:Type*} [MetricSpace X] [MetricSpace Y]
    {F:X→Y} {b:X} {δ L:ℝ}
    (Q:QuantitativeCharts F (closedBall b (4*L+1)) δ) (H:ℝ→ℝ→Y)
    (hL:0≤L)
    (hH:∀ s∈unitIntervalSet,∀ t∈unitIntervalSet,∀ u∈unitIntervalSet,dist (H s t) (H s u)≤L*|t-u|)
    (hstart:∀ s∈unitIntervalSet,H s 0=F b)
    (m:ℕ) (hm:0<m) (hsmall:L/(m:ℝ)<δ/4)

include hL hH hstart hm hsmall in
theorem liftCellProperties (j:ℕ) (hj:j<m) (p:ℝ×ℝ) (hp:p∈liftCellSet m j) :
    F (liftCell Q H b m j p)=H p.1 p.2 ∧
    dist (liftCell Q H b m j p) b≤2*L*p.2 := by
  have hj':j≤m:=hj.le
  obtain ⟨he,hd⟩:=finiteLiftNodeProperties Q H hL hH hstart m hm hsmall j hj' p.1 hp.1
  let x:=finiteLiftNode Q H b m j p.1
  have hx:x∈closedBall b (4*L+1):=by
    rw [mem_closedBall]; change dist x b≤_
    have hh:=mul_le_mul_of_nonneg_left (liftGridMem m j hm hj').2 (show 0≤2*L by linarith)
    change dist x b≤2*L*liftGrid m j at hd; linarith
  have ht:p.2∈unitIntervalSet:=⟨(liftGridMem m j hm hj').1.trans hp.2.1,
    hp.2.2.trans (liftGridMem m (j+1) hm hj).2⟩
  have hstep:dist (H p.1 p.2) (F x)≤L*(p.2-liftGrid m j):=by
    rw [show F x=H p.1 (liftGrid m j) from he]
    have hh:=hH p.1 hp.1 p.2 ht (liftGrid m j) (liftGridMem m j hm hj')
    rw [abs_of_nonneg (sub_nonneg.mpr hp.2.1)] at hh
    exact hh
  have htstep:p.2-liftGrid m j≤1/(m:ℝ):=by linarith [hp.2.2,gridStep m j]
  have hstep':dist (H p.1 p.2) (F x)<δ:=by
    have h:=hstep.trans (mul_le_mul_of_nonneg_left htstep hL)
    rw [mul_one_div] at h
    linarith [Q.δpos]
  refine ⟨Q.right_inv x hx _ hstep',?_⟩
  change dist (Q.inv x (H p.1 p.2)) b≤_
  change dist x b≤2*L*liftGrid m j at hd
  calc
    _≤dist (Q.inv x (H p.1 p.2)) x+dist x b:=dist_triangle _ _ _
    _≤2*dist (H p.1 p.2) (F x)+2*L*liftGrid m j:=add_le_add (Q.near x hx _ hstep') hd
    _≤2*(L*(p.2-liftGrid m j))+2*L*liftGrid m j:=add_le_add (mul_le_mul_of_nonneg_left hstep (by norm_num)) le_rfl
    _=_:=by ring

include hL hH hstart hm hsmall in
theorem liftCellContinuous (hcont:ContinuousOn (fun p : ℝ×ℝ=>H p.1 p.2) (unitIntervalSet×ˢ unitIntervalSet))
    (j:ℕ) (hj:j<m) :
    ContinuousOn (liftCell Q H b m j) (liftCellSet m j) := by
  have hs:liftCellSet m j⊆unitIntervalSet×ˢ unitIntervalSet:=by
    intro p hp
    exact ⟨hp.1,(liftGridMem m j hm hj.le).1.trans hp.2.1,hp.2.2.trans (liftGridMem m (j+1) hm hj).2⟩
  have hcs:∀ t∈unitIntervalSet,ContinuousOn (fun s=>H s t) unitIntervalSet:=by
    intro t ht
    exact hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hz=>⟨hz,ht⟩)
  -- The node induction only uses slices with grid time in the unit interval.
  have hnode:ContinuousOn (finiteLiftNode Q H b m j) unitIntervalSet:=by
    induction j with
    | zero => exact continuous_const.continuousOn
    | succ k ih =>
      have hk:k<m:=Nat.lt_of_succ_lt hj
      have hh:=ih hk (by intro p hp; exact ⟨hp.1,(liftGridMem m k hm hk.le).1.trans hp.2.1,hp.2.2.trans (liftGridMem m (k+1) hm hj.le).2⟩)
      apply Q.inverseContinuousOn.comp (hh.prodMk (hcs _ (liftGridMem m (k+1) hm hj.le)))
      intro s hz
      obtain ⟨he,hd⟩:=finiteLiftNodeProperties Q H hL hH hstart m hm hsmall k hk.le s hz
      constructor
      · rw [mem_closedBall]; dsimp
        have h:=mul_le_mul_of_nonneg_left (liftGridMem m k hm hk.le).2 (show 0≤2*L by linarith)
        linarith
      · change dist (H s (liftGrid m (k+1))) (F (finiteLiftNode Q H b m k s))<δ/4
        rw [he]
        have h:=hH s hz _ (liftGridMem m (k+1) hm hj.le) _ (liftGridMem m k hm hk.le)
        rw [gridDistance m k hm] at h
        exact h.trans_lt (by simpa [div_eq_mul_inv] using hsmall)
  have hp:ContinuousOn (fun p : ℝ×ℝ=>(finiteLiftNode Q H b m j p.1,H p.1 p.2)) (liftCellSet m j):=
    (hnode.comp continuous_fst.continuousOn (fun p hp=>hp.1)).prodMk (hcont.mono hs)
  apply Q.inverseContinuousOn.comp hp
  intro p hp
  obtain ⟨he,hd⟩:=finiteLiftNodeProperties Q H hL hH hstart m hm hsmall j hj.le p.1 hp.1
  constructor
  · rw [mem_closedBall]; dsimp
    have hh:=mul_le_mul_of_nonneg_left (liftGridMem m j hm hj.le).2 (show 0≤2*L by linarith)
    linarith
  · change dist (H p.1 p.2) (F (finiteLiftNode Q H b m j p.1))<δ/4
    rw [he]
    have h:=hH p.1 hp.1 p.2 ((hs hp).2) _ (liftGridMem m j hm hj.le)
    rw [abs_of_nonneg (sub_nonneg.mpr hp.2.1)] at h
    have hstep:p.2-liftGrid m j≤1/(m:ℝ):=by linarith [hp.2.2,gridStep m j]
    exact (h.trans (mul_le_mul_of_nonneg_left hstep hL)).trans_lt (by simpa [div_eq_mul_inv] using hsmall)

include hL hH hstart hm hsmall in
theorem liftCellStart (j:ℕ) (hj:j<m) (s:ℝ) (hs:s∈unitIntervalSet) :
    liftCell Q H b m j (s,liftGrid m j)=finiteLiftNode Q H b m j s := by
  obtain ⟨he,hd⟩:=finiteLiftNodeProperties Q H hL hH hstart m hm hsmall j hj.le s hs
  unfold liftCell
  rw [←he]
  apply Q.center
  rw [mem_closedBall]
  have hh:=mul_le_mul_of_nonneg_left (liftGridMem m j hm hj.le).2 (show 0≤2*L by linarith)
  linarith

theorem liftCellEnd (j:ℕ) (s:ℝ) :
    liftCell Q H b m j (s,liftGrid m (j+1))=finiteLiftNode Q H b m (j+1) s := rfl

#print axioms liftCellProperties
#print axioms liftCellContinuous
#print axioms liftCellStart
end
end LuRowlettLogPotential
