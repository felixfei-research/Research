import LuRowlettFiniteLiftGluing
open Set Filter Metric Real
open scoped Topology
namespace LuRowlettLogPotential
noncomputable section

variable {X Y:Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F:X→Y} {b:X} {δ L:ℝ}
    (Q:QuantitativeCharts F (closedBall b (4*L+1)) δ) (γ:ℝ→X)
    (hL:0≤L)
    (hγ:∀ t∈unitIntervalSet,∀ u∈unitIntervalSet,dist (γ t) (γ u)≤L*|t-u|)
    (h0:γ 0=b) (h1:γ 1=b)
    (hF:∀ t∈unitIntervalSet,∀ u∈unitIntervalSet,dist (F (γ t)) (F (γ u))≤dist (γ t) (γ u))

def radialProjectedHomotopy (F:X→Y) (γ:ℝ→X) (b:X) (s t:ℝ) : Y :=
  F b+s • (F (γ t)-F b)

theorem radialProjectionAtOne (t:ℝ) : radialProjectedHomotopy F γ b 1 t=F (γ t):=by
  unfold radialProjectedHomotopy; simp

theorem radialProjectionAtZero (t:ℝ) : radialProjectedHomotopy F γ b 0 t=F b:=by
  unfold radialProjectedHomotopy; simp

include h0 in
theorem radialProjectionStart (s:ℝ) : radialProjectedHomotopy F γ b s 0=F b:=by simp [radialProjectedHomotopy,h0]

include h1 in
theorem radialProjectionEnd (s:ℝ) : radialProjectedHomotopy F γ b s 1=F b:=by simp [radialProjectedHomotopy,h1]

include hγ hF in
theorem radialProjectionLipschitz (s:ℝ) (hs:s∈unitIntervalSet)
    (t:ℝ) (ht:t∈unitIntervalSet) (u:ℝ) (hu:u∈unitIntervalSet) :
    dist (radialProjectedHomotopy F γ b s t) (radialProjectedHomotopy F γ b s u)≤L*|t-u|:=by
  unfold radialProjectedHomotopy
  rw [dist_eq_norm,add_sub_add_left_eq_sub,←smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
  calc
    _≤s*dist (γ t) (γ u):=mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hF t ht u hu) hs.1
    _≤dist (γ t) (γ u):=by nlinarith [mul_le_mul_of_nonneg_right hs.2 (dist_nonneg (x:=γ t) (y:=γ u))]
    _≤_:=hγ t ht u hu

include h0 hγ hL in
theorem loopInIntrinsicBall (t:ℝ) (ht:t∈unitIntervalSet) : dist (γ t) b≤L:=by
  have hh:=hγ t ht 0 ⟨le_rfl,zero_le_one⟩
  rw [h0,sub_zero,abs_of_nonneg ht.1] at hh
  exact hh.trans (mul_le_of_le_one_right hL ht.2)

include hL hγ h0 hF in
theorem originalLoopNode (m:ℕ) (hm:0<m) (hsmall:L/(m:ℝ)<δ/4)
    (j:ℕ) (hj:j≤m) :
    finiteLiftNode Q (radialProjectedHomotopy F γ b) b m j 1=γ (liftGrid m j) := by
  induction j with
  | zero => simpa [finiteLiftNode,liftGrid] using h0.symm
  | succ j ih =>
    have hj':j≤m:=Nat.le_of_succ_le hj
    have hnode:=ih hj'
    change Q.inv (finiteLiftNode Q (radialProjectedHomotopy F γ b) b m j 1)
      (radialProjectedHomotopy F γ b 1 (liftGrid m (j+1)))=γ (liftGrid m (j+1))
    rw [hnode,radialProjectionAtOne]
    symm
    apply Q.unique
    · rw [mem_closedBall]; linarith [loopInIntrinsicBall γ hL hγ h0 (liftGrid m j) (liftGridMem m j hm hj')]
    · have h:=hF (liftGrid m (j+1)) (liftGridMem m (j+1) hm hj) (liftGrid m j) (liftGridMem m j hm hj')
      have hh:=hγ (liftGrid m (j+1)) (liftGridMem m (j+1) hm hj) (liftGrid m j) (liftGridMem m j hm hj')
      rw [gridDistance m j hm,mul_one_div] at hh
      linarith [Q.δpos]
    · have hh:=hγ (liftGrid m (j+1)) (liftGridMem m (j+1) hm hj) (liftGrid m j) (liftGridMem m j hm hj')
      rw [gridDistance m j hm,mul_one_div] at hh
      linarith [Q.δpos]
    · rfl

include hL hγ h0 hF in
theorem originalLoopCell (m:ℕ) (hm:0<m) (hsmall:L/(m:ℝ)<δ/4)
    (j:ℕ) (hj:j<m) (t:ℝ) (ht:t∈Icc (liftGrid m j) (liftGrid m (j+1))) :
    liftCell Q (radialProjectedHomotopy F γ b) b m j (1,t)=γ t := by
  have ht':t∈unitIntervalSet:=⟨(liftGridMem m j hm hj.le).1.trans ht.1,ht.2.trans (liftGridMem m (j+1) hm hj).2⟩
  have hg:=liftGridMem m j hm hj.le
  have hh:=hγ t ht' (liftGrid m j) hg
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at hh
  have hstep:t-liftGrid m j≤1/(m:ℝ):=by linarith [ht.2,gridStep m j]
  have hd:dist (γ t) (γ (liftGrid m j))≤L/(m:ℝ):=by
    exact hh.trans (by simpa [mul_one_div] using mul_le_mul_of_nonneg_left hstep hL)
  unfold liftCell
  rw [originalLoopNode Q γ hL hγ h0 hF m hm hsmall j hj.le,radialProjectionAtOne]
  symm
  apply Q.unique
  · rw [mem_closedBall]; linarith [loopInIntrinsicBall γ hL hγ h0 (liftGrid m j) hg]
  · linarith [hF t ht' (liftGrid m j) hg,Q.δpos]
  · linarith [Q.δpos]
  · rfl

include hL hγ h0 hF in
theorem originalLoopLift (m:ℕ) (hm:0<m) (hsmall:L/(m:ℝ)<δ/4)
    (j:ℕ) (hj:j≤m) (t:ℝ) (ht:t∈Icc 0 (liftGrid m j)) :
    liftThrough Q (radialProjectedHomotopy F γ b) b m j (1,t)=γ t := by
  induction j with
  | zero =>
    have ht0:t=0:=le_antisymm (by simpa [liftGrid] using ht.2) ht.1
    simp [liftThrough,ht0,h0]
  | succ j ih =>
    change (if t≤liftGrid m j then _ else _) = _
    split_ifs with h
    · exact ih (Nat.le_of_succ_le hj) ⟨ht.1,h⟩
    · exact originalLoopCell Q γ hL hγ h0 hF m hm hsmall j hj t ⟨le_of_lt (lt_of_not_ge h),ht.2⟩

include hL in
theorem constantLoopLift (m j:ℕ) (t:ℝ) :
    liftThrough Q (radialProjectedHomotopy F γ b) b m j (0,t)=b := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (if t≤liftGrid m j then _ else _) = _
    split_ifs
    · exact ih
    · unfold liftCell
      rw [constantLiftNodes Q (radialProjectedHomotopy F γ b) hL m (radialProjectionAtZero γ) j,radialProjectionAtZero]
      exact Q.center b (mem_closedBall_self (by linarith))

include Q hL hγ h0 h1 hF in
theorem quantitativeLoopContraction (hcont:Continuous (F ∘ γ)) :
    ∃ K:ℝ×ℝ→X,
      ContinuousOn K (unitIntervalSet×ˢ unitIntervalSet) ∧
      (∀ t∈unitIntervalSet,K (0,t)=b ∧ K (1,t)=γ t) ∧
      (∀ s∈unitIntervalSet,K (s,0)=b ∧ K (s,1)=b) ∧
      (∀ p∈unitIntervalSet×ˢ unitIntervalSet,dist (K p) b≤2*L ∧
        F (K p)=radialProjectedHomotopy F γ b p.1 p.2) := by
  obtain ⟨m,hm⟩:=exists_nat_gt (4*L/δ)
  have hmpos:0<m:=by
    have h0:0≤4*L/δ:=div_nonneg (by linarith) Q.δpos.le
    exact_mod_cast (h0.trans_lt hm)
  have hsmall:L/(m:ℝ)<δ/4:=by
    apply (div_lt_iff₀ (show 0<(m:ℝ) by exact_mod_cast hmpos)).2
    have h:4*L< (m:ℝ)*δ:=(div_lt_iff₀ Q.δpos).mp hm
    nlinarith
  let H:=radialProjectedHomotopy F γ b
  have hH:=radialProjectionLipschitz (b:=b) γ hγ hF
  have hs:∀ s∈unitIntervalSet,H s 0=F b:=fun s _=>radialProjectionStart γ h0 s
  have hc:Continuous (fun p : ℝ×ℝ=>H p.1 p.2):=
    continuous_const.add (continuous_fst.smul ((hcont.comp continuous_snd).sub continuous_const))
  have heq:liftStrip m m=unitIntervalSet×ˢ unitIntervalSet:=by unfold liftStrip; rw [liftGridSelf m hmpos]; rfl
  obtain ⟨hcontK,hprop⟩:=liftThroughProperties Q H hL hH hs m hmpos hsmall m le_rfl hc.continuousOn
  rw [heq] at hcontK hprop
  refine ⟨liftThrough Q H b m m,hcontK,?_,?_,?_⟩
  · intro t ht
    refine ⟨constantLoopLift Q γ hL m m t,?_⟩
    exact originalLoopLift Q γ hL hγ h0 hF m hmpos hsmall m le_rfl t (by rwa [liftGridSelf m hmpos])
  · intro s hs'
    constructor
    · -- Every cut uses the previous strip at t=0.
      have hz:∀ j, liftThrough Q H b m j (s,0)=b:=by
        intro j; induction j with
        | zero => rfl
        | succ j ih => change (if 0≤liftGrid m j then _ else _) = _; rw [if_pos (by unfold liftGrid; positivity),ih]
      exact hz m
    · calc
        _ = liftThrough Q H b m m (s,liftGrid m m):=congrArg (fun t:ℝ=>liftThrough Q H b m m (s,t)) (liftGridSelf m hmpos).symm
        _ = finiteLiftNode Q H b m m s:=liftThroughEndpoint Q H m hmpos m s
        _ = b:=finiteLiftEndpointsClosed Q H hL hH hs m hmpos hsmall
          (fun t=> (hc.comp (continuous_id.prodMk continuous_const)).continuousOn)
          (fun s _=>radialProjectionEnd γ h1 s) (radialProjectionAtZero γ) s hs'
  · intro p hp
    obtain ⟨hf,hd⟩:=hprop p hp
    exact ⟨hd.trans (by nlinarith [hp.2.2]),hf⟩

#print axioms quantitativeLoopContraction
end
end LuRowlettLogPotential
