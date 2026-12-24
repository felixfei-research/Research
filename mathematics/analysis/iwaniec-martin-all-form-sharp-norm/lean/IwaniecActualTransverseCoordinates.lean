import IwaniecActualTransverseWedge

/-! Actual splitting of plane and transverse Euclidean coordinates,
including exact product Lebesgue measure and every allowed transverse degree. -/
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

def actualMixedPlane (m : ℕ) (x : Fin (2+m)→ℝ) : ℝ×ℝ :=
  (x (Fin.castAdd m 0),x (Fin.castAdd m 1))

def actualMixedTransverse (m : ℕ) (x : Fin (2+m)→ℝ) : Fin m→ℝ :=
  fun j=>x (Fin.natAdd 2 j)

theorem actual_mixed_plane_continuous (m : ℕ) : Continuous (actualMixedPlane m) :=
  (continuous_apply (Fin.castAdd m 0)).prodMk (continuous_apply (Fin.castAdd m 1))

theorem actual_mixed_transverse_continuous (m : ℕ) : Continuous (actualMixedTransverse m) :=
  continuous_pi fun j=>continuous_apply (Fin.natAdd 2 j)

def actualMixedMeasurableEquiv (m : ℕ) : (Fin (2+m)→ℝ) ≃ᵐ (ℝ×ℝ)×(Fin m→ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 2⊕Fin m=>ℝ) finSumFinEquiv.symm).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2⊕Fin m=>ℝ)).trans
      ((MeasurableEquiv.piFinTwo (fun _ : Fin 2=>ℝ)).prodCongr (MeasurableEquiv.refl (Fin m→ℝ))))

theorem actual_mixed_equiv_formula (m : ℕ) (x : Fin (2+m)→ℝ) :
    actualMixedMeasurableEquiv m x=(actualMixedPlane m x,actualMixedTransverse m x) := by
  simp [actualMixedMeasurableEquiv,actualMixedPlane,actualMixedTransverse,MeasurableEquiv.piCongrLeft,
    MeasurableEquiv.sumPiEquivProdPi,MeasurableEquiv.piFinTwo,MeasurableEquiv.prodCongr,Equiv.piCongrLeft_apply,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right]
  rfl

theorem actual_mixed_measurePreserving (m : ℕ) :
    MeasurePreserving (actualMixedMeasurableEquiv m) volume volume := by
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin 2⊕Fin m=>(volume:Measure ℝ)) finSumFinEquiv.symm
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin 2⊕Fin m=>(volume:Measure ℝ))
  have h3 := (measurePreserving_piFinTwo (fun _ : Fin 2=>(volume:Measure ℝ))).prod
    (MeasurePreserving.id (volume : Measure (Fin m→ℝ)))
  exact (h3.comp (h2.comp h1))

theorem actual_mixed_integral (m : ℕ) (f : (ℝ×ℝ)×(Fin m→ℝ)→ℝ) :
    (∫ x : Fin (2+m)→ℝ,f (actualMixedPlane m x,actualMixedTransverse m x))=
      ∫ z : (ℝ×ℝ)×(Fin m→ℝ),f z := by
  simp_rw [←actual_mixed_equiv_formula]
  exact (actual_mixed_measurePreserving m).integral_comp (actualMixedMeasurableEquiv m).measurableEmbedding f

def actualTransverseDegreeSet (m r : ℕ) (hr : r≤m) : Finset (Fin (2+m)) :=
  (Finset.univ : Finset (Fin r)).map
    ⟨fun j=>Fin.natAdd 2 (Fin.castLE hr j),fun a b he=>Fin.ext (by
      have h := congrArg Fin.val he
      change 2+a.val=2+b.val at h
      omega)⟩

theorem actual_transverse_degree_card (m r : ℕ) (hr : r≤m) :
    (actualTransverseDegreeSet m r hr).card=r := by
  simp [actualTransverseDegreeSet]

theorem actual_transverse_degree_gt (m r : ℕ) (hr : r≤m)
    (w : Fin (2+m)) (hw : w∈actualTransverseDegreeSet m r hr) :
    Fin.castAdd m (1:Fin 2)<w := by
  unfold actualTransverseDegreeSet at hw
  obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hw
  rw [←ha]
  change (1:ℕ)<2+a.val
  omega

theorem actual_transverse_degree_planes (m r : ℕ) (hr : r≤m) :
    let W := actualTransverseDegreeSet m r hr
    let i := Fin.castAdd m (0:Fin 2)
    let j := Fin.castAdd m (1:Fin 2)
    i<j ∧ (∀ w∈W,j<w) ∧ (insert i W).card=r+1 ∧
      (insert j W).card=r+1 ∧ (insert i (insert j W)).card=r+2 := by
  dsimp only
  let W := actualTransverseDegreeSet m r hr
  let i := Fin.castAdd m (0:Fin 2)
  let j := Fin.castAdd m (1:Fin 2)
  have hij : i<j := by change (0:ℕ)<1; decide
  have hW : ∀ w∈W,j<w := fun w hw=>actual_transverse_degree_gt m r hr w hw
  have hi : i∉W := fun h=>lt_irrefl i (hij.trans (hW i h))
  have hj : j∉W := fun h=>lt_irrefl j (hW j h)
  have hin : i∉insert j W := by simp [hij.ne,hi]
  have hCard : W.card=r := actual_transverse_degree_card m r hr
  exact ⟨hij,hW,by rw [Finset.card_insert_of_notMem hi,hCard],
    by rw [Finset.card_insert_of_notMem hj,hCard],
    by rw [Finset.card_insert_of_notMem hin,Finset.card_insert_of_notMem hj,hCard]⟩

#print axioms IwaniecMartin.actual_mixed_equiv_formula
#print axioms IwaniecMartin.actual_mixed_measurePreserving
#print axioms IwaniecMartin.actual_mixed_integral
#print axioms IwaniecMartin.actual_transverse_degree_card
#print axioms IwaniecMartin.actual_transverse_degree_gt
#print axioms IwaniecMartin.actual_transverse_degree_planes
end IwaniecMartin
