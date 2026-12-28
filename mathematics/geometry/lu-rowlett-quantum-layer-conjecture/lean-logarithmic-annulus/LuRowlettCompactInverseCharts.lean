import LuRowlettQuantitativeLoopContraction
open Set Filter Metric
namespace LuRowlettLogPotential
noncomputable section

/-- A single metric local inverse chart. The derivative-to-Lipschitz estimate is
a differential-geometric input, while compact uniformization is proved below. -/
structure PointInverseChart {X Y:Type*} [MetricSpace X] [MetricSpace Y] (F:X→Y) (x:X) where
  radius : ℝ
  radius_pos : 0<radius
  inv : Y→X
  right_inv : ∀ y,dist y (F x)<radius → F (inv y)=y
  lipschitz : ∀ y z,dist y (F x)<radius → dist z (F x)<radius → dist (inv y) (inv z)≤2*dist y z
  unique : ∀ y,dist y (F x)<radius → ∀ u,dist u x<4*radius → F u=y → u=inv y

variable {X Y:Type*} [MetricSpace X] [MetricSpace Y] {F:X→Y} {K:Set X}

theorem compactUniformCharts (hK:IsCompact K) (hn:K.Nonempty) (hF:Continuous F)
    (hchart:∀ x∈K,Nonempty (PointInverseChart F x)) :
    ∃ δ:ℝ,Nonempty (QuantitativeCharts F K δ) := by
  classical
  let C:=fun x:K=>Classical.choice (hchart x.val x.property)
  let U:=fun x:K=>ball x.val ((C x).radius/4) ∩ F ⁻¹' ball (F x.val) ((C x).radius/4)
  have hU:∀ x,IsOpen (U x):=fun x=>isOpen_ball.inter (isOpen_ball.preimage hF)
  have hcover:K⊆⋃ x,U x:=by
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨⟨x,hx⟩,?_⟩
    exact ⟨by rw [mem_ball,dist_self]; linarith [(C ⟨x,hx⟩).radius_pos],
      by change dist (F x) (F x)<_; rw [dist_self]; linarith [(C ⟨x,hx⟩).radius_pos]⟩
  obtain ⟨T,hT⟩:=hK.elim_finite_subcover U hU hcover
  have hTn:T.Nonempty:=by
    obtain ⟨x,hx⟩:=hn
    obtain ⟨i,hi,_⟩:=mem_iUnion₂.mp (hT hx)
    exact ⟨i,hi⟩
  let R:=T.image (fun x=>(C x).radius/4)
  have hRn:R.Nonempty:=hTn.image _
  let δ:=R.min' hRn
  have hδ:0<δ:=by
    obtain ⟨x,hx,he⟩:=Finset.mem_image.mp (R.min'_mem hRn)
    change 0<R.min' hRn
    rw [←he]; linarith [(C x).radius_pos]
  have hδle:∀ x∈T,δ≤(C x).radius/4:=fun x hx=>R.min'_le _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  have hex:∀ x∈K,∃ i:K,i∈T ∧ x∈U i:=by
    intro x hx; obtain ⟨i,hi,hxi⟩:=mem_iUnion₂.mp (hT hx); exact ⟨i,hi,hxi⟩
  let I:=fun x:X=>if hx:x∈K then Classical.choose (hex x hx) else Classical.choice (show Nonempty K from hn.to_subtype)
  have hI:∀ x∈K,I x∈T ∧ x∈U (I x):=by
    intro x hx
    simp only [I,dif_pos hx]; exact Classical.choose_spec (hex x hx)
  let inv:=fun (x:X) (y:Y)=>(C (I x)).inv y
  have hy:∀ x∈K,∀ y,dist y (F x)<δ→dist y (F (I x).val)<(C (I x)).radius:=by
    intro x hx y hy
    have hxF:dist (F x) (F (I x).val)<(C (I x)).radius/4:=(hI x hx).2.2
    linarith [dist_triangle y (F x) (F (I x).val),hδle (I x) (hI x hx).1,(C (I x)).radius_pos]
  have hcenter:∀ x∈K, inv x (F x)=x:=by
    intro x hx
    have hmem:=hI x hx
    have hxX:dist x (I x).val<(C (I x)).radius/4:=hmem.2.1
    have hxF:dist (F x) (F (I x).val)<(C (I x)).radius/4:=hmem.2.2
    exact ((C (I x)).unique (F x) (by linarith [(C (I x)).radius_pos])
      x (by linarith [(C (I x)).radius_pos]) rfl).symm
  refine ⟨δ,⟨⟨inv,hδ,?_,hcenter,?_,?_,?_⟩⟩⟩
  · intro x hx y hy'
    exact (C (I x)).right_inv y (hy x hx y hy')
  · intro x hx y hy'
    calc
      dist (inv x y) x = dist (inv x y) (inv x (F x)) := congrArg (dist (inv x y)) (hcenter x hx).symm
      _ ≤ _ := (C (I x)).lipschitz y (F x) (hy x hx y hy') (hy x hx (F x) (by simpa using hδ))
  · intro x hx y z hy' hz'
    exact (C (I x)).lipschitz y z (hy x hx y hy') (hy x hx z hz')
  · intro x hx y hy' u hu hFu
    have hxX:dist x (I x).val<(C (I x)).radius/4:=(hI x hx).2.1
    have hu':dist u (I x).val<4*(C (I x)).radius:=by
      linarith [dist_triangle u x (I x).val,hδle (I x) (hI x hx).1,(C (I x)).radius_pos]
    exact (C (I x)).unique y (hy x hx y hy') u hu' hFu

#print axioms compactUniformCharts
end
end LuRowlettLogPotential
