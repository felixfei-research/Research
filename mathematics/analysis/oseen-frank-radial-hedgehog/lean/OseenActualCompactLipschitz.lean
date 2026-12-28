import OseenActualWeakGradientScope
open Real Set Filter MeasureTheory
noncomputable section
namespace OseenRecovery

theorem localLipCompactSmallPairs {E F:Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {g:E→F}
    (h:∀ x,LocalLipAt g x) {S:Set E} (hS:IsCompact S) :
    ∃ K:NNReal,∃ δ>0,∀ x∈S,∀ y,dist x y<δ→dist (g x) (g y)≤K*dist x y := by
  choose K U hU hK using h
  have hball (x:E):∃ r>0,Metric.ball x r⊆U x:=Metric.mem_nhds_iff.mp (hU x)
  choose R hR hRU using hball
  let V:=fun x=>Metric.ball x (R x)
  have ho (x:E):IsOpen (V x):=Metric.isOpen_ball
  have hcover:S⊆⋃ x,V x := by intro x _; exact mem_iUnion.mpr ⟨x,Metric.mem_ball_self (hR x)⟩
  obtain ⟨t,ht⟩:=hS.elim_finite_subcover V ho hcover
  let W:=fun x:t=>V x.1
  have ht' : S⊆⋃ x,W x := by
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp (ht hx)
    obtain ⟨j,hj⟩:=mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,j⟩,hj⟩
  obtain ⟨Q,hQ,hq⟩:=lebesgue_number_lemma hS (fun i:t=>ho i.1) ht'
  obtain ⟨δ,hδ,hδQ⟩:=Metric.uniformity_basis_dist.mem_iff.mp hQ
  refine ⟨t.sup K,δ,hδ,?_⟩
  intro x hx y hy
  obtain ⟨i,hi⟩:=hq x hx
  have hx' : x∈W i:=hi (hδQ (show dist x x<δ by simpa))
  have hy' : y∈W i:=hi (hδQ hy)
  exact ((hK i.1).dist_le_mul x (hRU _ hx') y (hRU _ hy')).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (Finset.le_sup i.2)) dist_nonneg)

theorem localLipComponent {u:Vec3→Vec3} {x:Vec3} (h:LocalLipAt u x) (i:Fin 3) :
    LocalLipAt (fun y=>u y i) x :=
  localLipComp h (localLipAtContDiff (by fun_prop : ContDiffAt ℝ 1 (fun z:Vec3=>z i) (u x)))

theorem localLipMul {E:Type*} [PseudoMetricSpace E] {f g:E→ℝ} {x:E} (hf:LocalLipAt f x) (hg:LocalLipAt g x) :
    LocalLipAt (fun y=>f y*g y) x :=
  localLipComp (localLipProd hf hg) (localLipAtContDiff (by fun_prop : ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>z.1*z.2) (f x,g x)))

#print axioms localLipCompactSmallPairs
end OseenRecovery
