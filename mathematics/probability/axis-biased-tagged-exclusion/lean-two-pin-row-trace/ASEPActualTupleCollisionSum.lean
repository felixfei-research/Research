import ASEPActualTupleSpectatorCount
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualTupleCollisionTerm (n:ℕ) (f:Finset Site→ℂ) (p:Site×Finset Site):ℝ≥0∞:=by
  classical exact if neighbor (0,0) p.1 then actualFiberPairTerm n f p.1 p.2 else 0

abbrev ActualTupleCollisionIndex (n:ℕ):={p:Site×Finset Site//neighbor (0,0) p.1∧p.2.card=n∧(0,0)∈p.2}

def tupleMarkedCollisionEquiv (n:ℕ):ActualTupleMarkedCloud n≃ActualTupleCollisionIndex n where
  toFun E:=⟨(E.val.val.1.2,E.val.val.2),by
    have h:=E.property;rw [E.val.property] at h;exact h⟩
  invFun p:=⟨⟨(((0,0),p.val.1),p.val.2),rfl⟩,p.property⟩
  left_inv E:=Subtype.ext (Subtype.ext (Prod.ext (Prod.ext E.val.property.symm rfl) rfl))
  right_inv p:=rfl

theorem tupleMarkedCollisionSum_exact (n:ℕ) (f:Finset Site→ℂ):
    (∑' E:ActualTupleMarkedCloud n,actualFiberPairTerm n f E.val.val.1.2 E.val.val.2)=
      ∑ v∈neighborSites (0,0),actualFiberPairSq n f v:=by
  classical
  let S:Set (Site×Finset Site):={p|neighbor (0,0) p.1∧p.2.card=n∧(0,0)∈p.2}
  have hS:Function.support (actualTupleCollisionTerm n f)⊆S:=by
    intro p hp
    by_contra h
    have h':¬(neighbor (0,0) p.1∧p.2.card=n∧(0,0)∈p.2):=h
    apply hp
    unfold actualTupleCollisionTerm actualFiberPairTerm
    split_ifs with h₁ h₂
    · exact False.elim (h' ⟨h₁,h₂.2.1,h₂.2.2.1⟩)
    · rfl
    · rfl
  have hsum:(∑' p:Site×Finset Site,actualTupleCollisionTerm n f p)=
      ∑' E:ActualTupleMarkedCloud n,actualFiberPairTerm n f E.val.val.1.2 E.val.val.2:=by
    rw [←tsum_subtype_eq_of_support_subset hS]
    change (∑' p:ActualTupleCollisionIndex n,actualTupleCollisionTerm n f p.val)=_
    rw [←(tupleMarkedCollisionEquiv n).tsum_eq (fun p:ActualTupleCollisionIndex n=>actualTupleCollisionTerm n f p.val)]
    apply tsum_congr;intro E
    unfold actualTupleCollisionTerm
    rw [if_pos (tupleMarkedCollisionEquiv n E).property.1]
    rfl
  rw [←hsum,ENNReal.tsum_prod (f:=fun v B=>actualTupleCollisionTerm n f (v,B))]
  have hterm:∀ v:Site,(∑' B,actualTupleCollisionTerm n f (v,B))=
      if neighbor (0,0) v then actualFiberPairSq n f v else 0:=by
    intro v;unfold actualTupleCollisionTerm
    by_cases h:neighbor (0,0) v <;> simp [h,actualFiberPairSq]
  simp_rw [hterm]
  rw [tsum_eq_sum (s:=neighborSites (0,0)) (fun v hv=>if_neg (fun h=>hv (neighbor_mem _ _ h)))]
  apply Finset.sum_congr rfl
  intro v hv
  have hn:neighbor (0,0) v:=by
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
    fin_cases i
    · change neighbor (0,0) (1,0);norm_num [neighbor]
    · change neighbor (0,0) (-1,0);norm_num [neighbor]
    · change neighbor (0,0) (0,1);norm_num [neighbor]
    · change neighbor (0,0) (0,-1);norm_num [neighbor]
  rw [if_pos hn]

theorem tupleMarkedCloudMass_split {n:ℕ} (f:Finset Site→ℂ) (E:ActualTupleMarkedCloud n):
    ENNReal.ofReal (tupleMarkedCloudRealMass f E)=
      fullMarkedMass n f E.val.val+actualFiberPairTerm n f E.val.val.1.2 E.val.val.2:=by
  classical
  let B:=E.val.val.2
  let y:=E.val.val.1.2
  have hn:neighbor (0,0) y:=by have hh:=E.property.1;rw [E.val.property] at hh;exact hh
  have hy0:y≠(0,0):=tupleAnchoredNeighbor_nonzero _ hn
  have hcard:B.card=n:=E.property.2.1
  have h0:(0,0)∈B:=E.property.2.2
  unfold tupleMarkedCloudRealMass fullMarkedMass actualFiberPairTerm markedNorm
  rw [E.val.property]
  change ENNReal.ofReal (if y∈B then ‖f B‖^2 else ‖f B-f (swapSet (0,0) y B)‖^2)=
    (if neighbor (0,0) y∧B.card=n then ENNReal.ofReal (‖f B-f (swapSet (0,0) y B)‖^2) else 0)+(if y≠(0,0)∧B.card=n∧(0,0)∈B∧y∈B then ENNReal.ofReal (‖f B‖^2) else 0)
  by_cases hy:y∈B
  · have hB:swapSet (0,0) y B=B:=swapSet_fixed_of_both _ _ _ (iff_of_true h0 hy)
    simp [hy,hB,hy0,hcard,h0,hn]
  · simp [hy,hy0,hn,hcard]

theorem actualTupleFiberEnergyBound (n:ℕ) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hc:∀ k,‖χ k‖=1):
    (∑' m:ActualTupleMove n,actualTupleMoveMass f m)≤
      2*(actualFiberEnergy n f+∑ v∈neighborSites (0,0),actualFiberPairSq n f v):=by
  apply (actualTupleEnergy_sourceBound n χ f hf hc).trans
  rw [tupleInjectiveSourceEnergy_exact]
  simp_rw [tupleMarkedCloudMass_split]
  rw [ENNReal.tsum_add,tupleMarkedCollisionSum_exact]
  apply mul_le_mul_left'
  apply add_le_add_right
  exact ENNReal.tsum_comp_le_tsum_of_injective (fun a b h=>Subtype.ext h) _

#print axioms tupleMarkedCollisionSum_exact
#print axioms actualTupleFiberEnergyBound
end
end ASEPTwoPin
