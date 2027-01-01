import RobinStripLimitData
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 2600000
def StripLimitData.tail (s:StripLimitData) (N:ℕ):StripLimitData := {
  s with
  K:=fun n=>s.K (n+N)
  β:=fun n=>s.β (n+N)
  hβ:=fun n=>s.hβ (n+N)
  E:=fun n=>s.E (n+N)
  u:=fun n=>s.u (n+N)
  pLimit:=by
    rcases s.pLimit with ⟨h,hk⟩|⟨h,hk⟩
    · exact Or.inl ⟨h.comp (tendsto_add_atTop_nat N),hk⟩
    · exact Or.inr ⟨h.comp (tendsto_add_atTop_nat N),hk⟩
  hR:=fun n=>s.hR (n+N)
  hρ:=s.hρ.comp (tendsto_add_atTop_nat N)
  hGap:=s.hGap.comp (tendsto_add_atTop_nat N)
  hE0:=fun i=>(s.hE0 i).comp (tendsto_add_atTop_nat N)
  hEigen:=fun n=>s.hEigen (n+N)
  hMass:=fun n=>s.hMass (n+N)
  hBound:=fun n=>s.hBound (n+N)
  hTrace:=fun n=>s.hTrace (n+N)
  hV:=fun i=>(s.hV i).comp (tendsto_add_atTop_nat N)
  hP:=fun j i L=>(s.hP j i L).comp (tendsto_add_atTop_nat N)
  hS:=fun l r hl hr=>(tendsto_add_atTop_nat N).eventually (s.hS l r hl hr)
  hQ:=by
    intro l r hl hr
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact (tendsto_add_atTop_nat N).eventually ((Metric.tendstoUniformlyOn_iff.mp (s.hQ l r hl hr)) ε hε)
  hRoof:=by
    intro l r hl hr
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact (tendsto_add_atTop_nat N).eventually ((Metric.tendstoUniformlyOn_iff.mp (s.hRoof l r hl hr)) ε hε)
  hFloor:=by
    intro l r hl hr
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact (tendsto_add_atTop_nat N).eventually ((Metric.tendstoUniformlyOn_iff.mp (s.hFloor l r hl hr)) ε hε)
}
def StripLimitData.surplus (s:StripLimitData):ℝ:=by
  classical
  exact if Tendsto (fun n=>s.β n*alignedThickness (s.K n)) atTop (𝓝 s.p) then s.p*s.a^2*Real.cos (s.k/2)^2 else 0
theorem StripLimitData.tail_surplus (s:StripLimitData) (N:ℕ):(s.tail N).surplus=s.surplus := by
  classical
  unfold surplus
  change (if Tendsto (fun n=>s.β (n+N)*alignedThickness (s.K (n+N))) atTop (𝓝 s.p) then s.p*s.a^2*Real.cos (s.k/2)^2 else 0)=_
  rcases s.pLimit with ⟨h,hk⟩|⟨h,hk⟩
  · rw [if_pos h]
    have H:Tendsto (fun n=>s.β (n+N)*alignedThickness (s.K (n+N))) atTop (𝓝 s.p):=h.comp (tendsto_add_atTop_nat N)
    rw [if_pos H]
  · have no (f:ℕ→ℝ) (H:Tendsto f atTop atTop):¬Tendsto f atTop (𝓝 s.p):=by
      intro hL
      have H1:∀ᶠ n in atTop,s.p+1≤f n:=(tendsto_atTop.1 H) _
      have H2:∀ᶠ n in atTop,f n<s.p+1:=hL.eventually (gt_mem_nhds (by linarith))
      obtain ⟨n,h1,h2⟩:=(H1.and H2).exists
      exact (not_lt_of_ge h1) h2
    have H:Tendsto (fun n=>s.β (n+N)*alignedThickness (s.K (n+N))) atTop atTop:=h.comp (tendsto_add_atTop_nat N)
    rw [if_neg (no _ h),if_neg (no _ H)]
#print axioms StripLimitData.tail_surplus
end RobinFull
