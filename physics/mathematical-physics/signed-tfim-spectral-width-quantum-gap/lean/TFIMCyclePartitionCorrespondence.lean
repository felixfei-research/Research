import TFIMAffinePartitionHessian
import TFIMActualSpinCovariance
import Mathlib.Data.Fin.Tuple.Finset

namespace SignedTFIM
open scoped BigOperators Matrix Topology
open Filter Set

noncomputable def exactArcWeight (K : ℝ) :
    (L : List ℝ) → Bool → Bool → (Fin L.length → Bool) → ℝ
  | [], a, b, _ => bondMatrix K a b
  | v::L, a, b, s => isingStepWeight K v a (s (⟨0, Nat.zero_lt_succ _⟩)) *
      exactArcWeight K L (s (⟨0, Nat.zero_lt_succ _⟩)) b (fun j => s j.succ)

theorem segmentMatrix_exactArc (K : ℝ) (L : List ℝ) (a b : Bool) :
    segmentMatrix K L a b = ∑ s : Fin L.length → Bool, exactArcWeight K L a b s := by
  induction L generalizing a with
  | nil => simp [segmentMatrix, exactArcWeight]
  | cons v L ih =>
    rw [segmentMatrix_cons_entry]
    simp_rw [ih, Finset.mul_sum]
    let F := fun p : Bool × (Fin L.length → Bool) =>
      isingStepWeight K v a p.1 * exactArcWeight K L p.1 b p.2
    calc
      _ = ∑ p, F p := (Fintype.sum_prod_type F).symm
      _ = _ := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (L.length + 1) => Bool)) _ _ ?_
    intro p
    simp [F, exactArcWeight, Fin.consEquiv, Fin.cons_zero, Fin.cons_succ]

/-- The endpoint pair weight is the exact double sum of disjoint arc configurations. -/
theorem cycleJointWeight_exactArcs (K f₀ f₁ : ℝ) (L R : List ℝ) (a b : Bool) :
    cycleJointWeight K f₀ f₁ L R a b =
      ∑ s : Fin L.length → Bool, ∑ t : Fin R.length → Bool,
        Real.exp (f₀*spinValue a + f₁*spinValue b) *
          exactArcWeight K L a b s * exactArcWeight K R b a t := by
  unfold cycleJointWeight
  rw [segmentMatrix_exactArc, segmentMatrix_exactArc]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [Real.exp_add]
  ring

noncomputable def pairSpinMean (w : Bool → Bool → ℝ) (g : Bool → Bool → ℝ) : ℝ :=
  (∑ a : Bool, ∑ b : Bool, w a b*g a b)/(∑ a : Bool, ∑ b : Bool, w a b)

theorem pairSpinCov_eq_binary (w : Bool → Bool → ℝ) :
    pairSpinMean w (fun a b => spinValue a*spinValue b) -
      pairSpinMean w (fun a _ => spinValue a)*pairSpinMean w (fun _ b => spinValue b) =
      binaryPairCovariance w := by
  simp only [pairSpinMean, binaryPairCovariance, pairNormalizer, Fintype.sum_bool, spinValue,
    Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, neg_neg]
  rw [show w true true + w true false + (w false true + w false false) =
      w true true+w true false+w false true+w false false by ring]
  ring

noncomputable def cycleArcSum (K f₀ f₁ : ℝ) (L R : List ℝ) (g : Bool → Bool → ℝ) :=
  ∑ a : Bool, ∑ b : Bool, ∑ s : Fin L.length → Bool, ∑ t : Fin R.length → Bool,
    Real.exp (f₀*spinValue a+f₁*spinValue b) *
      exactArcWeight K L a b s * exactArcWeight K R b a t * g a b

theorem cycleArcSum_eq_pair (K f₀ f₁ : ℝ) (L R : List ℝ) (g : Bool → Bool → ℝ) :
    cycleArcSum K f₀ f₁ L R g =
      ∑ a : Bool, ∑ b : Bool, cycleJointWeight K f₀ f₁ L R a b * g a b := by
  unfold cycleArcSum
  simp_rw [cycleJointWeight_exactArcs, Finset.sum_mul]

theorem cycleExactArc_covariance (K f₀ f₁ : ℝ) (L R : List ℝ) :
    let S := cycleArcSum K f₀ f₁ L R
    S (fun a b => spinValue a*spinValue b)/S (fun _ _ => 1) -
      (S (fun a _ => spinValue a)/S (fun _ _ => 1)) *
      (S (fun _ b => spinValue b)/S (fun _ _ => 1)) =
      binaryPairCovariance (cycleJointWeight K f₀ f₁ L R) := by
  dsimp only
  simp_rw [cycleArcSum_eq_pair, mul_one]
  exact pairSpinCov_eq_binary _

def fullArcSpins {n : ℕ} (a b : Bool) (s : Fin n → Bool) : Fin (n+1+1) → Bool :=
  Fin.cons a (Fin.snoc s b)

theorem fullArcSpins_succ {n : ℕ} (a b : Bool) (s : Fin (n+1) → Bool)
    (k : Fin (n+2)) :
    fullArcSpins a b s k.succ = fullArcSpins (s 0) b (fun j => s j.succ) k := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [fullArcSpins, Fin.cons_succ, Fin.cons_zero]
    exact @Fin.snoc_castSucc (n+1) (fun _ => Bool) b s (0 : Fin (n+1))
  · simp only [fullArcSpins, Fin.cons_succ]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · have H : (Fin.last n).succ = Fin.last (n+1) := Fin.ext rfl
      rw [H, Fin.snoc_last, Fin.snoc_last]
    · have H : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      rw [H, Fin.snoc_castSucc, Fin.snoc_castSucc]

def exactArcEnergy (K : ℝ) (L : List ℝ) (a b : Bool) (s : Fin L.length → Bool) : ℝ :=
  (∑ k : Fin (L.length+1),
    K*spinValue (fullArcSpins a b s k.castSucc)*spinValue (fullArcSpins a b s k.succ)) +
  ∑ k : Fin L.length, L.get k * spinValue (s k)

theorem exactArcWeight_eq_exp (K : ℝ) (L : List ℝ) (a b : Bool) (s : Fin L.length → Bool) :
    exactArcWeight K L a b s = Real.exp (exactArcEnergy K L a b s) := by
  induction L generalizing a with
  | nil =>
    simp [exactArcWeight, exactArcEnergy, bondMatrix, fullArcSpins,
      Fin.snoc]
  | cons h L ih =>
    rw [exactArcWeight, ih, isingStepWeight, ← Real.exp_add]
    congr 1
    change _ = exactArcEnergy _ (h::L) _ _ _
    unfold exactArcEnergy
    simp only [List.length_cons] at *
    conv_rhs =>
      arg 1
      rw [Fin.sum_univ_succ]
    conv_rhs =>
      arg 2
      rw [Fin.sum_univ_succ]
    have hcast (j : Fin (L.length+1)) : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
    simp_rw [hcast, fullArcSpins_succ]
    simp only [fullArcSpins, Fin.cons_zero, List.get_eq_getElem, List.getElem_cons_zero,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_succ]
    have hzero : (0 : Fin (L.length+2)).castSucc = 0 := Fin.ext rfl
    rw [hzero, Fin.cons_zero]
    have hs0 : s ⟨0, Nat.zero_lt_succ _⟩ = s (0 : Fin (L.length+1)) := rfl
    rw [hs0]
    ring

def cycleCutIndex (n m : ℕ) (k : ZMod ((n+1)+(m+1))) :
    Fin (n+1) ⊕ Fin (m+1) ≃ ZMod ((n+1)+(m+1)) :=
  (finSumFinEquiv.trans (ZMod.finEquiv ((n+1)+(m+1))).toEquiv).trans (Equiv.addLeft k)

theorem cycleCutIndex_left (n m : ℕ) (k : ZMod ((n+1)+(m+1))) (j : Fin (n+1)) :
    cycleCutIndex n m k (Sum.inl j) = k + (j.val : ZMod ((n+1)+(m+1))) := by
  change k + ((ZMod.finEquiv ((n+1)+(m+1))) (Fin.castAdd (m+1) j)) = _
  congr 1
  apply (ZMod.val_injective ((n+1)+(m+1)))
  rw [ZMod.val_natCast_of_lt (by omega)]
  rfl

theorem cycleCutIndex_right (n m : ℕ) (k : ZMod ((n+1)+(m+1))) (j : Fin (m+1)) :
    cycleCutIndex n m k (Sum.inr j) = k + ((n+1+j.val : ℕ) : ZMod ((n+1)+(m+1))) := by
  change k + ((ZMod.finEquiv ((n+1)+(m+1))) (Fin.natAdd (n+1) j)) = _
  congr 1
  apply (ZMod.val_injective ((n+1)+(m+1)))
  rw [ZMod.val_natCast_of_lt (by omega)]
  rfl

def cutCycleSpins (n m : ℕ) (k : ZMod ((n+1)+(m+1))) :
    (ZMod ((n+1)+(m+1)) → Bool) ≃
      (Bool × (Fin n → Bool)) × (Bool × (Fin m → Bool)) :=
  (Equiv.arrowCongr (cycleCutIndex n m k).symm (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).symm
        (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).symm))

theorem cutCycleSpins_endpoints (n m : ℕ) (k : ZMod ((n+1)+(m+1)))
    (s : ZMod ((n+1)+(m+1)) → Bool) :
    (cutCycleSpins n m k s).1.1 = s k ∧ (cutCycleSpins n m k s).2.1 = s (k+(n+1:ℕ)) := by
  change s (cycleCutIndex n m k (Sum.inl (0 : Fin (n+1)))) = _ ∧
    s (cycleCutIndex n m k (Sum.inr (0 : Fin (m+1)))) = _
  simp [cycleCutIndex_left, cycleCutIndex_right]

theorem cutCycleSpins_interiors (n m : ℕ) (k : ZMod ((n+1)+(m+1)))
    (s : ZMod ((n+1)+(m+1)) → Bool) :
    (∀ j : Fin n, (cutCycleSpins n m k s).1.2 j = s (k+(j.val+1:ℕ))) ∧
    (∀ j : Fin m, (cutCycleSpins n m k s).2.2 j = s (k+(n+1+(j.val+1):ℕ))) := by
  constructor
  · intro j
    change s (cycleCutIndex n m k (Sum.inl j.succ)) = _
    rw [cycleCutIndex_left]
    rfl
  · intro j
    change s (cycleCutIndex n m k (Sum.inr j.succ)) = _
    rw [cycleCutIndex_right]
    rfl

theorem cutCycleSpins_leftFull (n m : ℕ) (k : ZMod ((n+1)+(m+1)))
    (s : ZMod ((n+1)+(m+1)) → Bool) (j : Fin (n+2)) :
    let w := cutCycleSpins n m k s
    fullArcSpins w.1.1 w.2.1 w.1.2 j = s (k+j.val) := by
  let w := cutCycleSpins n m k s
  have hend := cutCycleSpins_endpoints n m k s
  have hi := (cutCycleSpins_interiors n m k s).1
  change fullArcSpins w.1.1 w.2.1 w.1.2 j = _
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa [fullArcSpins, w] using hend.1
  · simp only [fullArcSpins, Fin.cons_succ]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [w] using hend.2
    · simpa [w] using hi j

theorem cutCycleSpins_rightFull (n m : ℕ) (k : ZMod ((n+1)+(m+1)))
    (s : ZMod ((n+1)+(m+1)) → Bool) (j : Fin (m+2)) :
    let w := cutCycleSpins n m k s
    fullArcSpins w.2.1 w.1.1 w.2.2 j = s (k+(n+1+j.val:ℕ)) := by
  let w := cutCycleSpins n m k s
  have hend := cutCycleSpins_endpoints n m k s
  have hi := (cutCycleSpins_interiors n m k s).2
  change fullArcSpins w.2.1 w.1.1 w.2.2 j = _
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa [fullArcSpins, w] using hend.2
  · simp only [fullArcSpins, Fin.cons_succ]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last]
      change w.1.1 = s (k + ((n+1)+(m+1):ℕ))
      rw [ZMod.natCast_self, add_zero]
      exact hend.1
    · simpa [w] using hi j

def vectorArcEnergy {n : ℕ} (K : ℝ) (f : Fin n → ℝ) (a b : Bool) (s : Fin n → Bool) : ℝ :=
  (∑ j : Fin (n+1), K*spinValue (fullArcSpins a b s j.castSucc) *
    spinValue (fullArcSpins a b s j.succ)) + ∑ j, f j * spinValue (s j)

def rawCycleEnergy {M : ℕ} [NeZero M] (K : ℝ) (f : ZMod M → ℝ) (s : ZMod M → Bool) : ℝ :=
  ∑ j, (K*spinValue (s j)*spinValue (s (j+1)) + f j * spinValue (s j))

theorem rawCycleEnergy_split (n m : ℕ) (k : ZMod ((n+1)+(m+1))) (K : ℝ)
    (f : ZMod ((n+1)+(m+1)) → ℝ) (s : ZMod ((n+1)+(m+1)) → Bool) :
    let w := cutCycleSpins n m k s
    rawCycleEnergy K f s =
      f k * spinValue w.1.1 + f (k+(n+1:ℕ)) * spinValue w.2.1 +
        vectorArcEnergy K (fun j : Fin n => f (k+(j.val+1:ℕ))) w.1.1 w.2.1 w.1.2 +
        vectorArcEnergy K (fun j : Fin m => f (k+(n+1+(j.val+1):ℕ))) w.2.1 w.1.1 w.2.2 := by
  let w := cutCycleSpins n m k s
  have hend := cutCycleSpins_endpoints n m k s
  have hi := cutCycleSpins_interiors n m k s
  let F := fun j : ZMod ((n+1)+(m+1)) => K*spinValue (s j)*spinValue (s (j+1)) + f j*spinValue (s j)
  have he := Fintype.sum_equiv (cycleCutIndex n m k) (fun j => F (cycleCutIndex n m k j)) F (fun _ => rfl)
  unfold rawCycleEnergy
  change (∑ j, F j) = _
  rw [← he, Fintype.sum_sum_type]
  simp only [cycleCutIndex_left, cycleCutIndex_right, F, Finset.sum_add_distrib]
  unfold vectorArcEnergy
  simp_rw [cutCycleSpins_leftFull, cutCycleSpins_rightFull]
  simp only [Fin.coe_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_assoc]
  have hl :
      (∑ j : Fin (n+1), f (k+(j.val:ℕ)) * spinValue (s (k+(j.val:ℕ)))) =
      f k * spinValue w.1.1 +
        ∑ j : Fin n, f (k+(j.val+1:ℕ))*spinValue (w.1.2 j) := by
    rw [Fin.sum_univ_succ]
    simp [w, hend.1, hi.1]
  have hr :
      (∑ j : Fin (m+1), f (k+(n+1+j.val:ℕ)) * spinValue (s (k+(n+1+j.val:ℕ)))) =
      f (k+(n+1:ℕ)) * spinValue w.2.1 +
        ∑ j : Fin m, f (k+(n+1+(j.val+1):ℕ))*spinValue (w.2.2 j) := by
    rw [Fin.sum_univ_succ]
    simp [w, hend.2, hi.2, add_assoc]
  push_cast at hl hr
  simp only [add_assoc] at hl hr
  rw [hl, hr]
  dsimp only [w]
  ring

theorem vectorArcEnergy_eq_list {n : ℕ} (L : List ℝ) (hL : L.length = n)
    (K : ℝ) (f : Fin n → ℝ) (hf : ∀ j, L.get (Fin.cast hL.symm j) = f j)
    (a b : Bool) (s : Fin n → Bool) :
    vectorArcEnergy K f a b s =
      exactArcEnergy K L a b (fun j => s (Fin.cast hL j)) := by
  subst n
  simp only [Fin.cast_refl, id_eq] at hf ⊢
  simp only [vectorArcEnergy, exactArcEnergy, ← hf]

theorem segmentMatrix_ofFn_expEnergy {n : ℕ} (K : ℝ) (f : Fin n → ℝ) (a b : Bool) :
    segmentMatrix K (List.ofFn f) a b =
      ∑ s : Fin n → Bool, Real.exp (vectorArcEnergy K f a b s) := by
  let L := List.ofFn f
  have hL : L.length = n := List.length_ofFn
  change segmentMatrix K L a b = _
  rw [segmentMatrix_exactArc]
  let e : (Fin L.length → Bool) ≃ (Fin n → Bool) :=
    Equiv.arrowCongr (finCongr hL) (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ (fun s => ?_)
  rw [exactArcWeight_eq_exp, vectorArcEnergy_eq_list L hL K f
    (fun j => by simp [L, List.get_eq_getElem]) a b (e s)]
  congr 1

theorem rawCycle_endpointObservable_sum (n m : ℕ) (k : ZMod ((n+1)+(m+1))) (K : ℝ)
    (f : ZMod ((n+1)+(m+1)) → ℝ) (g : Bool → Bool → ℝ) :
    (∑ s, Real.exp (rawCycleEnergy K f s) * g (s k) (s (k+(n+1:ℕ)))) =
      ∑ a : Bool, ∑ b : Bool, cycleJointWeight K (f k) (f (k+(n+1:ℕ)))
        (List.ofFn (fun j : Fin n => f (k+(j.val+1:ℕ))))
        (List.ofFn (fun j : Fin m => f (k+(n+1+(j.val+1):ℕ)))) a b * g a b := by
  classical
  let F := fun a b (s : Fin n → Bool) (t : Fin m → Bool) =>
    Real.exp (f k * spinValue a + f (k+(n+1:ℕ)) * spinValue b +
      vectorArcEnergy K (fun j : Fin n => f (k+(j.val+1:ℕ))) a b s +
      vectorArcEnergy K (fun j : Fin m => f (k+(n+1+(j.val+1):ℕ))) b a t) * g a b
  have h := Fintype.sum_equiv (cutCycleSpins n m k)
    (fun s => Real.exp (rawCycleEnergy K f s) * g (s k) (s (k+(n+1:ℕ))))
    (fun z => F z.1.1 z.2.1 z.1.2 z.2.2) (fun s => by
      have hE := rawCycleEnergy_split n m k K f s
      have hEnd := cutCycleSpins_endpoints n m k s
      unfold F
      dsimp only at hE ⊢
      rw [hE]
      rw [hEnd.1, hEnd.2])
  rw [h]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  unfold cycleJointWeight
  rw [segmentMatrix_ofFn_expEnergy, segmentMatrix_ofFn_expEnergy]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  unfold F
  simp only [Real.exp_add]
  ring

theorem rawCycle_endpointObservable_withLengths {M : ℕ} [NeZero M] (n m : ℕ)
    (hM : M = (n+1)+(m+1)) (k j : ZMod M) (hj : j = k+(n+1:ℕ))
    (K : ℝ) (f : ZMod M → ℝ) (g : Bool → Bool → ℝ) :
    (∑ s, Real.exp (rawCycleEnergy K f s) * g (s k) (s j)) =
      ∑ a : Bool, ∑ b : Bool, cycleJointWeight K (f k) (f j)
        (clockwiseInterior f k n) (clockwiseInterior f j m) a b * g a b := by
  subst j
  subst M
  unfold clockwiseInterior
  simp only [show ∀ j : Fin m, k + (n+1:ℕ) + ((j.val+1:ℕ) : ZMod ((n+1)+(m+1))) =
    k + (n+1+(j.val+1):ℕ) from fun j => by push_cast; ring]
  exact rawCycle_endpointObservable_sum n m k K f g

theorem rawCycle_endpointObservable_distinct {M : ℕ} [NeZero M] (k j : ZMod M) (hne : k ≠ j)
    (K : ℝ) (f : ZMod M → ℝ) (g : Bool → Bool → ℝ) :
    (∑ s, Real.exp (rawCycleEnergy K f s) * g (s k) (s j)) =
      ∑ a : Bool, ∑ b : Bool, cycleJointWeight K (f k) (f j)
        (clockwiseInterior f k ((j-k).val-1)) (clockwiseInterior f j ((k-j).val-1)) a b * g a b := by
  have hnon : j-k ≠ 0 := sub_ne_zero.mpr hne.symm
  have hd : 0 < (j-k).val := Nat.pos_of_ne_zero (fun h => hnon ((ZMod.val_eq_zero _).mp h))
  have hdM : (j-k).val < M := ZMod.val_lt _
  letI : NeZero (j-k) := ⟨hnon⟩
  have hneg : (k-j).val = M-(j-k).val := by
    rw [show k-j = -(j-k) by ring, ZMod.val_neg_of_ne_zero]
  refine rawCycle_endpointObservable_withLengths ((j-k).val-1) ((k-j).val-1)
    (by omega) k j ?_ K f g
  rw [Nat.sub_add_cancel hd, ZMod.natCast_zmod_val]
  ring

noncomputable def rawCycleMean {M : ℕ} [NeZero M]
    (K : ℝ) (f : ZMod M → ℝ) (g : (ZMod M → Bool) → ℝ) : ℝ :=
  (∑ s, Real.exp (rawCycleEnergy K f s)*g s)/(∑ s, Real.exp (rawCycleEnergy K f s))

noncomputable def rawCycleCovariance {M : ℕ} [NeZero M]
    (K : ℝ) (f : ZMod M → ℝ) (k j : ZMod M) : ℝ :=
  rawCycleMean K f (fun s => spinValue (s k)*spinValue (s j)) -
    rawCycleMean K f (fun s => spinValue (s k))*rawCycleMean K f (fun s => spinValue (s j))

theorem rawCycleCovariance_distinct {M : ℕ} [NeZero M] (K : ℝ) (f : ZMod M → ℝ)
    (k j : ZMod M) (hne : k ≠ j) :
    rawCycleCovariance K f k j = cycleSpinCovariance K f k j := by
  unfold rawCycleCovariance rawCycleMean cycleSpinCovariance
  rw [if_neg hne]
  have hZ := rawCycle_endpointObservable_distinct k j hne K f (fun _ _ => 1)
  simp only [mul_one] at hZ
  rw [hZ, rawCycle_endpointObservable_distinct k j hne K f (fun a b => spinValue a*spinValue b),
    rawCycle_endpointObservable_distinct k j hne K f (fun a _ => spinValue a),
    rawCycle_endpointObservable_distinct k j hne K f (fun _ b => spinValue b)]
  exact pairSpinCov_eq_binary _

theorem rawCycleMean_single {M : ℕ} [NeZero M] (hM : 1 < M) (K : ℝ)
    (f : ZMod M → ℝ) (k : ZMod M) (g : Bool → ℝ) :
    rawCycleMean K f (fun s => g (s k)) =
      (∑ a : Bool, cycleOneWeight K f k a*g a)/(∑ a : Bool, cycleOneWeight K f k a) := by
  letI : Fact (1 < M) := ⟨hM⟩
  let j := k+1
  have hne : k ≠ j := by
    intro hd
    have hzero : (1 : ZMod M) = 0 :=
      add_left_cancel (a := k) (by simpa [j] using hd.symm)
    have he := congrArg ZMod.val hzero
    simp [ZMod.val_one M] at he
  have hforward : (j-k).val-1 = 0 := by
    rw [show j-k=1 by dsimp [j]; ring, ZMod.val_one M]
  have hback : (k-j).val-1 = M-2 := by
    have hi : j-k ≠ 0 := sub_ne_zero.mpr hne.symm
    letI : NeZero (j-k) := ⟨hi⟩
    rw [show k-j= -(j-k) by ring, ZMod.val_neg_of_ne_zero]
    rw [show j-k=1 by dsimp [j]; ring, ZMod.val_one M]
    omega
  have happ : clockwiseInterior f k 0 ++ f j :: clockwiseInterior f j (M-2) =
      clockwiseInterior f k (M-1) := by
    unfold clockwiseInterior
    have hl : M-1 = (M-2)+1 := by omega
    conv_rhs => rw [hl, List.ofFn_succ]
    simp only [List.ofFn_zero, List.nil_append, Fin.val_zero, Nat.zero_add, Nat.cast_one]
    congr 1
    apply congrArg List.ofFn
    funext t
    congr 1
    dsimp [j]
    push_cast
    ring
  have hp (a : Bool) : (∑ b : Bool, cycleJointWeight K (f k) (f j)
      (clockwiseInterior f k ((j-k).val-1)) (clockwiseInterior f j ((k-j).val-1)) a b) =
      cycleOneWeight K f k a := by
    rw [cycleJointWeight_marginal, hforward, hback, happ]
    simp [cycleOneWeight,fieldMatrix,Matrix.diagonal_mul]
  unfold rawCycleMean
  have hnum := rawCycle_endpointObservable_distinct k j hne K f (fun a _ => g a)
  have hden := rawCycle_endpointObservable_distinct k j hne K f (fun _ _ => 1)
  simp only [mul_one] at hden
  rw [hnum, hden]
  simp_rw [← Finset.sum_mul, hp]

theorem rawCycleCovariance_exact {M : ℕ} [NeZero M] (hM : 1 < M) (K : ℝ)
    (f : ZMod M → ℝ) (k j : ZMod M) :
    rawCycleCovariance K f k j = cycleSpinCovariance K f k j := by
  by_cases he : k = j
  · subst j
    unfold rawCycleCovariance cycleSpinCovariance cycleVariance
    rw [if_pos rfl, rawCycleMean_single hM K f k (fun a => spinValue a*spinValue a),
      rawCycleMean_single hM K f k spinValue]
    have hpos (a : Bool) : 0 < cycleOneWeight K f k a :=
      mul_pos (Real.exp_pos _) (segmentMatrix_apply_pos _ _ _ _)
    have hneq : cycleOneWeight K f k true + cycleOneWeight K f k false ≠ 0 :=
      (add_pos (hpos true) (hpos false)).ne'
    simp only [Fintype.sum_bool, spinValue, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg,
      neg_neg]
    field_simp [hneq]
    ring
  · exact rawCycleCovariance_distinct K f k j he

theorem gaussianSiteWeight_eq_raw {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]
    (B h : N → ℝ) (δ : ℝ) (i : N) (x : EuclideanSpace ℝ (N × ZMod M)) (σ : ZMod M → Bool) :
    affineSpinWeight (gaussianSiteOffset B h δ i) (gaussianSiteFeature δ i) x σ =
      Real.exp (rawCycleEnergy (trotterTimeCoupling (B i * δ))
        (fun j => δ*h i+Real.sqrt δ*x (i,j)) σ) := by
  unfold affineSpinWeight gaussianSiteOffset gaussianSiteFeature rawCycleEnergy
  congr 1
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, conj_trivial]
  have hterm (j : N) (k : ZMod M) :
      x (j,k) * (WithLp.toLp 2 (fun a : N × ZMod M => if a.1 = i then Real.sqrt δ * spinValue (σ a.2) else 0) (j,k)) =
        if j = i then x (j,k) * (Real.sqrt δ * spinValue (σ k)) else 0 := by
    simp only [PiLp.toLp_apply]
    by_cases hj : j = i <;> simp [hj]
  simp_rw [hterm, Finset.sum_ite_irrel]
  simp only [Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem gaussianSiteMoment_eq_raw {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]
    (B h : N → ℝ) (δ : ℝ) (i : N) (x : EuclideanSpace ℝ (N × ZMod M)) (g : (ZMod M → Bool) → ℝ) :
    gaussianSiteMoment B h δ i x g =
      rawCycleMean (trotterTimeCoupling (B i * δ)) (fun j => δ*h i+Real.sqrt δ*x (i,j)) g := by
  unfold gaussianSiteMoment affineSpinMean affineSpinZ rawCycleMean
  simp_rw [gaussianSiteWeight_eq_raw]

theorem actualGaussianPotential_transferHessian {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (hM : 1 < M) (P : Matrix N N ℝ) (hP : Pᵀ = P)
    (B h : N → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (a b : N × ZMod M) (x : EuclideanSpace ℝ (N × ZMod M)) :
    dirD (EuclideanSpace.single b (1:ℝ))
      (dirD (EuclideanSpace.single a (1:ℝ)) (finiteTFIMGaussianPotential P B h δ)) x =
      ((sameTimeOperator P : Matrix (N × ZMod M) (N × ZMod M) ℝ) - blockCovariance δ
        (fun i => cycleSpinCovariance (trotterTimeCoupling (B i * δ))
          (fun j => δ*h i+Real.sqrt δ*x (i,j)))) a b := by
  rw [finiteTFIMGaussianPotential_mixedHessian _ _ _ _ hδ]
  have hPS (a b : N) : P b a = P a b :=
    congrFun (congrFun hP a) b
  have hsym : sameTimeOperator P b a = sameTimeOperator P a b := by
    unfold sameTimeOperator
    by_cases ht : a.2 = b.2 <;> simp [ht, eq_comm (a := b.2), hPS]
  rw [hsym]
  have hdouble : (sameTimeOperator P a b + sameTimeOperator P a b)/2 = sameTimeOperator P a b := by ring
  rw [hdouble]
  simp_rw [gaussianSiteMoment_eq_raw]
  change _ = sameTimeOperator P a b - blockCovariance δ _ a b
  unfold blockCovariance
  by_cases hab : a.1 = b.1
  · rw [if_pos hab, if_pos hab]
    rw [← rawCycleCovariance, rawCycleCovariance_exact hM]
  · rw [if_neg hab, if_neg hab]

noncomputable def finiteTFIMActualHessian {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (P : Matrix N N ℝ) (B h : N → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (N × ZMod M)) : Matrix (N × ZMod M) (N × ZMod M) ℝ :=
  fun a b => dirD (EuclideanSpace.single b (1:ℝ))
    (dirD (EuclideanSpace.single a (1:ℝ)) (finiteTFIMGaussianPotential P B h δ)) x

theorem actualTFIM_tiltedDifferentialHessian_rate {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (J : Matrix N N ℝ) (hJ : J.IsHermitian) (B h : N → ℝ)
    (hw : interactionWidth J hJ < leastField B)
    (γ : ℝ) (hγ : 0 ≤ γ) (hg : γ < sharpRate J hJ B) :
    ∃ ε > 0, ∃ c > 0, ∃ P : Matrix N N ℝ,
      let Q := J+(ε-interactionMin J hJ) • (1 : Matrix N N ℝ)
      Q.PosDef ∧ P*Q=1 ∧ Q*P=1 ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ (M : ℕ) [NeZero M], 1 < M →
        ∀ (x : EuclideanSpace ℝ (N × ZMod M)) (l : ZMod M) (z : (N × ZMod M) → ℝ),
        c*(∑ a, (z a)^2) ≤ quadratic (expTilted (fun a => cycleWeightLog l γ δ a.2)
          (finiteTFIMActualHessian P B h δ x)) z := by
  obtain ⟨ε,hε,c,hc,P,hQ,hPQ,hQP,hRate⟩ := actualTFIM_hessian_rate J hJ B hw γ hγ hg
  let Q := J+(ε-interactionMin J hJ) • (1 : Matrix N N ℝ)
  have hQT : Qᵀ = Q := by
    have hJT : Jᵀ = J := by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose] using hJ.eq
    simp [Q,hJT]
  have hPT : Pᵀ=P := by
    have hTP : Q*Pᵀ = 1 := by
      have hPQ0 : P*Q = 1 := hPQ
      rw [← hQT, ← Matrix.transpose_mul, hPQ0, Matrix.transpose_one]
    calc
      Pᵀ = (P*Q)*Pᵀ := by rw [hPQ, one_mul]
      _ = P*(Q*Pᵀ) := Matrix.mul_assoc _ _ _
      _ = P := by rw [hTP, mul_one]
  refine ⟨ε,hε,c,hc,P,hQ,hPQ,hQP,?_⟩
  filter_upwards [hRate, (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))] with δ hR hδ
  intro M _ hM x l z
  have H : finiteTFIMActualHessian P B h δ x =
      sameTimeOperator P - blockCovariance δ (fun i => cycleSpinCovariance
        (trotterTimeCoupling (B i * δ)) (fun j => δ*h i+Real.sqrt δ*x (i,j))) := by
    ext a b
    exact actualGaussianPotential_transferHessian hM P hPT B h δ (le_of_lt hδ) a b x
  rw [H]
  exact @hR M ‹NeZero M› (fun i j => δ*h i+Real.sqrt δ*x (i,j)) l z

#print axioms actualTFIM_tiltedDifferentialHessian_rate
#print axioms actualGaussianPotential_transferHessian
#print axioms rawCycleCovariance_exact
#print axioms rawCycle_endpointObservable_distinct
#print axioms rawCycle_endpointObservable_sum
#print axioms segmentMatrix_ofFn_expEnergy
#print axioms rawCycleEnergy_split
#print axioms cutCycleSpins_rightFull
#print axioms cutCycleSpins_endpoints
#print axioms exactArcWeight_eq_exp
#print axioms cycleExactArc_covariance
#print axioms segmentMatrix_exactArc
#print axioms cycleJointWeight_exactArcs
end SignedTFIM
