import ActualDysonCoefficients

open Set MeasureTheory
open scoped BigOperators

namespace WindingTwoCopy

noncomputable section

def splitTimeEquiv {p q k : ℕ} (e : Fin p⊕Fin q ≃ Fin k) :
    Times k ≃ᵐ (Times p×Times q) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin k=>ℝ) e).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p⊕Fin q=>ℝ))

theorem splitTime_fst {p q k : ℕ} (e : Fin p⊕Fin q ≃ Fin k)
    (t : Times k) (i : Fin p) :
    (splitTimeEquiv e t).1 i=t (e (Sum.inl i)) := by
  simp [splitTimeEquiv,MeasurableEquiv.coe_sumPiEquivProdPi,
    MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]
  rfl

theorem splitTime_snd {p q k : ℕ} (e : Fin p⊕Fin q ≃ Fin k)
    (t : Times k) (j : Fin q) :
    (splitTimeEquiv e t).2 j=t (e (Sum.inr j)) := by
  simp [splitTimeEquiv,MeasurableEquiv.coe_sumPiEquivProdPi,
    MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]
  rfl

theorem splitTime_measurePreserving {p q k : ℕ} (e : Fin p⊕Fin q ≃ Fin k) :
    MeasurePreserving (splitTimeEquiv e) volume volume := by
  have hA := volume_measurePreserving_piCongrLeft (fun _ : Fin k=>ℝ) e
  have hB := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin p⊕Fin q=>ℝ)
  exact hB.comp (hA.symm (MeasurableEquiv.piCongrLeft (fun _ : Fin k=>ℝ) e))

def blockLabel {p q k : ℕ} (e : Fin p⊕Fin q ≃ Fin k) : Word k :=
  fun i=>Sum.isLeft (e.symm i)

@[simp] theorem blockLabel_left {p q k : ℕ} (e : Fin p⊕Fin q ≃ Fin k) (i : Fin p) :
    blockLabel e (e (Sum.inl i))=true := by simp [blockLabel]

@[simp] theorem blockLabel_right {p q k : ℕ} (e : Fin p⊕Fin q ≃ Fin k) (i : Fin q) :
    blockLabel e (e (Sum.inr i))=false := by simp [blockLabel]

/-- Independent two-channel ordered simplices are precisely the labelled
cube with order retained separately on each channel. The product measure
is transported by a measurable coordinate equivalence. -/
theorem splitTime_domain {p q k : ℕ} (e : Fin p⊕Fin q ≃ Fin k)
    (heL : StrictMono (fun i : Fin p=>e (Sum.inl i)))
    (heR : StrictMono (fun j : Fin q=>e (Sum.inr j))) :
    (splitTimeEquiv e) ⁻¹' (orderedSimplex p ×ˢ orderedSimplex q) =
      orderedChannelAll (blockLabel e) := by
  ext t
  constructor
  · intro ht
    have h : (splitTimeEquiv e t).1 ∈ orderedSimplex p ∧
        (splitTimeEquiv e t).2 ∈ orderedSimplex q := ht
    have h1 : ∀ i : Fin p,0<t (e (Sum.inl i)) ∧ t (e (Sum.inl i))<1 := by
      intro i
      simpa [splitTime_fst] using h.1.1 i
    have h2 : ∀ j : Fin q,0<t (e (Sum.inr j)) ∧ t (e (Sum.inr j))<1 := by
      intro j
      simpa [splitTime_snd] using h.2.1 j
    refine ⟨?_,?_⟩
    · intro i
      generalize hindex : e.symm i = a
      have hei : e a=i := by rw [← hindex,e.apply_symm_apply]
      cases a with
      | inl x => rw [← hei]; exact h1 x
      | inr y => rw [← hei]; exact h2 y
    · intro i j hij hc
      have hi' : e (e.symm i)=i := e.apply_symm_apply i
      have hj' : e (e.symm j)=j := e.apply_symm_apply j
      generalize hindex : e.symm i=a at hi'
      generalize hindex' : e.symm j=b at hj'
      rw [blockLabel,blockLabel,hindex,hindex'] at hc
      rw [← hi',← hj'] at hij ⊢
      cases a with
      | inl x =>
        cases b with
        | inl y =>
          have hxy := heL.lt_iff_lt.mp hij
          have hm := h.1.2 hxy
          simpa [chronology,splitTime_fst] using hm
        | inr y => simp at hc
      | inr x =>
        cases b with
        | inl y => simp at hc
        | inr y =>
          have hxy := heR.lt_iff_lt.mp hij
          have hm := h.2.2 hxy
          simpa [chronology,splitTime_snd] using hm
  · intro ht
    have h : (∀ i,0<t i ∧ t i<1) ∧ channelOrdered (blockLabel e) t := ht
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro i
      simpa [splitTime_fst] using h.1 (e (Sum.inl i))
    · intro i j hij
      have hh := h.2 (e (Sum.inl i)) (e (Sum.inl j)) (heL hij) (by simp)
      simpa [chronology,splitTime_fst] using hh
    · intro j
      simpa [splitTime_snd] using h.1 (e (Sum.inr j))
    · intro i j hij
      have hh := h.2 (e (Sum.inr i)) (e (Sum.inr j)) (heR hij) (by simp)
      simpa [chronology,splitTime_snd] using hh

theorem actual_two_channel_product_integral {p q k : ℕ} (e : Fin p⊕Fin q ≃ Fin k)
    (heL : StrictMono (fun i : Fin p=>e (Sum.inl i)))
    (heR : StrictMono (fun j : Fin q=>e (Sum.inr j)))
    (F : Times p×Times q→ℝ) :
    (∫ t in orderedChannelAll (blockLabel e),F (splitTimeEquiv e t)) =
      ∫ z in orderedSimplex p ×ˢ orderedSimplex q,F z := by
  have h := (splitTime_measurePreserving e).setIntegral_preimage_emb
    (splitTimeEquiv e).measurableEmbedding F (orderedSimplex p ×ˢ orderedSimplex q)
  rwa [splitTime_domain e heL heR] at h

/-- The chronological waiting intervals are differences of the ordered
times with endpoints 0 and 1. -/
def boundaryTime {k : ℕ} (t : Times k) (i : ℕ) : ℝ :=
  if hi : i=0 then 0 else if hj : i≤k then t ⟨i-1,by omega⟩ else 1

def waiting {k : ℕ} (t : Times k) (i : Fin (k+1)) : ℝ :=
  boundaryTime t (i.val+1)-boundaryTime t i.val

@[simp] theorem boundary_zero {k : ℕ} (t : Times k) : boundaryTime t 0=0 := by
  simp [boundaryTime]

@[simp] theorem boundary_last {k : ℕ} (t : Times k) : boundaryTime t (k+1)=1 := by
  simp [boundaryTime]

theorem boundary_range {k : ℕ} {t : Times k} (ht : t∈orderedSimplex k) (i : ℕ) :
    0≤boundaryTime t i ∧ boundaryTime t i≤1 := by
  unfold boundaryTime
  split
  · norm_num
  · split
    · exact ⟨(ht.1 _).1.le,(ht.1 _).2.le⟩
    · norm_num

theorem boundary_monotone {k : ℕ} {t : Times k} (ht : t∈orderedSimplex k) :
    Monotone (boundaryTime t) := by
  intro i j hij
  by_cases hi : i=0
  · rw [hi,boundary_zero]
    exact (boundary_range ht j).1
  · by_cases hj : j≤k
    · have hj0 : j≠0 := by omega
      have hik : i≤k := hij.trans hj
      simp only [boundaryTime,hi,hj0,if_false,hik,hj,dif_pos,dif_neg]
      have hmono : Monotone t := ht.2.monotone
      apply hmono
      exact Nat.sub_le_sub_right hij 1
    · have hj0 : j≠0 := by omega
      have hb : boundaryTime t j=1 := by simp [boundaryTime,hj0,hj]
      rw [hb]
      exact (boundary_range ht i).2

theorem waiting_nonneg {k : ℕ} {t : Times k} (ht : t∈orderedSimplex k)
    (i : Fin (k+1)) : 0≤waiting t i :=
  sub_nonneg.mpr (boundary_monotone ht (Nat.le_succ _))

theorem fin_duration_telescope (f : ℕ→ℝ) (n : ℕ) :
    (∑ i : Fin n,(f (i.val+1)-f i.val))=f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc,Fin.val_last]
    rw [ih]
    ring

theorem waiting_total {k : ℕ} (t : Times k) :
    (∑ i : Fin (k+1),waiting t i)=1 := by
  unfold waiting
  rw [fin_duration_telescope,boundary_last,boundary_zero,sub_zero]

/-- The coefficient of the doubled Dyson trace on the actual chronological
waiting durations, not an arbitrary duration rule. -/
theorem actual_waiting_dyson_coefficient {lam : ℝ} (hlam : 0<lam)
    (m k : ℕ) (β U μ : ℝ) :
    (∫ t in orderedSimplex k,
      ∑ a : Marked k,(localKernelFixed m k lam β U μ (waiting t) (direction k a))^2) =
      (2*lam)^k*(∫ t in orderedSimplex k,
        ∑ w : Word k,∑ p : PairPath m k,pairWeight m k β U μ (waiting t) w p) :=
  common_channel_dyson_coefficient hlam m k β U μ waiting

end
end WindingTwoCopy
