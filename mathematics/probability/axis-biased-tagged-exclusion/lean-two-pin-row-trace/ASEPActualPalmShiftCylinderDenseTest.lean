import ASEPActualPalmUniformHomogeneousGeneratorTest
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4500000

theorem actualJointShiftCloudSubset (k:Fin 2→ℤ) (A B:Finset Site) (h:A⊆B):
    jointShiftCloud k A⊆jointShiftCloud k B:=by
  intro x hx
  obtain ⟨y,hy,rfl⟩:=(jointShiftCloud_mem k A x).mp hx
  exact (jointShiftCloud_mem k B _).mpr ⟨y,h hy,rfl⟩

theorem actualPalmTotalShiftLaplacianCylinderSupport (u:GlobalCloudL2) (V:Finset Site) (hU:∀B,¬B⊆V→u B=0):
    ∃W:Finset Site,∀B,¬B⊆W→actualPalmTotalShiftLaplacian u B=0:=by
  let W:=V ∪ jointShiftCloud (Pi.single 0 1) V ∪ jointShiftCloud (-(Pi.single 0 1)) V ∪
    jointShiftCloud (Pi.single 1 1) V ∪ jointShiftCloud (-(Pi.single 1 1)) V
  refine ⟨W,fun B hB=>?_⟩
  have hV:V⊆W:=by unfold W;intro x hx;simp [hx]
  have h (k:Fin 2→ℤ) (hk:jointShiftCloud k V⊆W):u (jointShiftCloud (-k) B)=0:=by
    apply hU
    intro h
    apply hB
    have hh:=actualJointShiftCloudSubset k (jointShiftCloud (-k) B) V h
    rw [jointShiftCloud_add,neg_add_cancel,jointShiftCloud_zero'] at hh
    exact hh.trans hk
  rw [actualPalmTotalShiftLaplacianApply,Fin.sum_univ_two]
  simp only [lp.coeFn_add,lp.coeFn_sub,Pi.add_apply,Pi.sub_apply,actualDiagonalTranslateLpCoe,hU B (fun h=>hB (h.trans hV))]
  have h0p:=h (Pi.single (0:Fin 2) 1) (by unfold W;intro x hx;simp [hx])
  have h0m:=h (-(Pi.single (0:Fin 2) 1)) (by unfold W;intro x hx;simp [hx])
  have h1p:=h (Pi.single (1:Fin 2) 1) (by unfold W;intro x hx;simp [hx])
  have h1m:=h (-(Pi.single (1:Fin 2) 1)) (by unfold W;intro x hx;simp [hx])
  rw [h0p,h0m,h1p,h1m]
  ring

theorem actualPalmWeakCylinderToShiftTest (n:ℕ)
    (f:ℕ→GlobalCloudL2) (source:GlobalCloudL2)
    (hWeak:∀V:Finset Site,∀u:GlobalCloudL2,(∀B,¬B⊆V→u B=0)→
      Tendsto (fun j=>inner ℂ u (f j)) atTop (𝓝 (-inner ℂ u source)))
    (hUniform:ActualPalmUniformTestBound n (fun j u=>inner ℂ (actualPalmTotalShiftLaplacian u) (f j)))
    (u:GlobalCloudL2) (hu:∀B,B.card≠n→u B=0):
    Tendsto (fun j=>inner ℂ (actualPalmTotalShiftLaplacian u) (f j)) atTop
      (𝓝 (-inner ℂ (actualPalmTotalShiftLaplacian u) source)):=by
  obtain ⟨C,hC,hU⟩:=hUniform
  let S:=actualPalmTotalShiftLaplacian
  let A:=fun T:Finset (Finset Site)=>actualHomogeneousTruncation u T
  have hA:Tendsto A atTop (𝓝 u):=lp.hasSum_single (by norm_num) u
  have hAh:∀T B,B.card≠n→A T B=0:=fun T=>actualHomogeneousTruncationDegree n u hu T
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ:=ε/(3*(C+8*‖source‖+1))
  have hδ:0<δ:=by unfold δ;positivity
  obtain ⟨T,hT⟩:= (Metric.tendsto_atTop.mp hA δ hδ)
  have hclose:‖u-A T‖<δ:=by rw [norm_sub_rev];exact (by simpa [dist_eq_norm] using hT T le_rfl)
  obtain ⟨W,hW⟩:=actualPalmTotalShiftLaplacianCylinderSupport (A T) (T.biUnion id) (actualHomogeneousTruncationCylinderSupport u T)
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp (hWeak W (S (A T)) hW) (ε/3) (by positivity)
  refine ⟨N,fun j hj=>?_⟩
  have hdiff:∀B,B.card≠n→(u-A T) B=0:=by
    intro B hB
    rw [lp.coeFn_sub,Pi.sub_apply,hu _ hB,hAh T B hB,sub_zero]
  have h1:‖inner ℂ (S u) (f j)-inner ℂ (S (A T)) (f j)‖≤C*‖u-A T‖:=by
    rw [←inner_sub_left,←map_sub]
    exact hU j (u-A T) hdiff
  have h2:‖inner ℂ (S (A T)) (f j)+inner ℂ (S (A T)) source‖<ε/3:=by
    simpa [dist_eq_norm,sub_neg_eq_add] using hN j hj
  have h3:‖inner ℂ (S u) source-inner ℂ (S (A T)) source‖≤8*‖u-A T‖*‖source‖:=by
    rw [←inner_sub_left,←map_sub]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (actualPalmTotalShiftLaplacianNorm _) (norm_nonneg _))
  rw [dist_eq_norm,sub_neg_eq_add]
  have he:inner ℂ (S u) (f j)+inner ℂ (S u) source=
    (inner ℂ (S u) (f j)-inner ℂ (S (A T)) (f j))+
    (inner ℂ (S (A T)) (f j)+inner ℂ (S (A T)) source)+
    (inner ℂ (S u) source-inner ℂ (S (A T)) source):=by ring
  rw [he]
  apply (norm_add_le _ _).trans_lt
  have hq:0<3*(C+8*‖source‖+1):=by positivity
  have hh:(C+8*‖source‖)*‖u-A T‖≤(C+8*‖source‖)*δ:=mul_le_mul_of_nonneg_left hclose.le (by positivity)
  have hδ':(C+8*‖source‖)*δ≤ε/3:=by
    unfold δ
    rw [←mul_div_assoc,div_le_iff₀ hq]
    nlinarith
  linarith [norm_add_le (inner ℂ (S u) (f j)-inner ℂ (S (A T)) (f j))
     (inner ℂ (S (A T)) (f j)+inner ℂ (S (A T)) source)]

#print axioms actualJointShiftCloudSubset
#print axioms actualPalmTotalShiftLaplacianCylinderSupport
#print axioms actualPalmWeakCylinderToShiftTest
end
end ASEPTwoPin
