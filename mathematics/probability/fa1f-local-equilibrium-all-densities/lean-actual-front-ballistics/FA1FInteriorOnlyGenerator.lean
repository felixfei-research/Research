import FA1FFiniteUniformTilt
open scoped BigOperators
noncomputable section
namespace FA1FFront

def interiorGenerator (m : ℕ) (q : ℝ) (f : State→ℝ) (x : State) : ℝ :=
  ∑ i ∈ Finset.range m,
    if legal x i then q*(f (legalRefresh x i true)-f x)+(1-q)*(f (legalRefresh x i false)-f x)
    else 0

lemma interiorGenerator_prefix (m : ℕ) (q : ℝ) (f : State→ℝ) (h : prefixObservable m f) :
    prefixObservable (m+1) (interiorGenerator m q f) := by
  intro x y hxy
  have Hf : f x=f y := h x y (fun i hi=>hxy i (by omega))
  have Hl (i : ℕ) (hi : i<m) : legal x i=legal y i := by
    unfold legal
    rw [hxy (i-1) (by omega),hxy (i+1) (by omega)]
  have Hr (i : ℕ) (hi : i<m) (b : Bool) :
      f (legalRefresh x i b)=f (legalRefresh y i b) := by
    apply h
    intro k hk
    simp only [legalRefresh,Hl i hi,hxy k (by omega : k<m+1)]
  apply Finset.sum_congr rfl
  intro i hi
  let hi' := Finset.mem_range.mp hi
  rw [Hl i hi', Hr i hi' true, Hr i hi' false,Hf]

lemma interiorGenerator_support_stable (m N : ℕ) (hm : m≤N) (q : ℝ)
    (f : State→ℝ) (hf : prefixObservable m f) (x : State) :
    interiorGenerator N q f x=interiorGenerator m q f x := by
  unfold interiorGenerator
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hm)
  intro i hi hx
  have hn : m ≤ i := Nat.le_of_not_gt (fun H => hx (Finset.mem_range.mpr H))
  have E (b : Bool) : f (legalRefresh x i b) = f x := by
    apply hf
    intro j hj
    have H : j≠i := by omega
    simp [legalRefresh,H]
  simp only [E,sub_self,mul_zero,add_zero,ite_self]

lemma interiorGenerator_bound (m : ℕ) (q : ℝ) (f : State→ℝ) {C : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hC : 0≤C) (hf : ∀ x, |f x|≤C) (x : State) :
    |interiorGenerator m q f x| ≤ 2*C*(m+1:ℝ) := by
  have hm : 0≤1-q := sub_nonneg.mpr hQ
  have H (y : State) : |f y-f x|≤2*C :=
    (abs_sub _ _).trans ((add_le_add (hf y) (hf x)).trans_eq (by ring))
  let z (i : ℕ) := if legal x i then
    q*(f (legalRefresh x i true)-f x)+(1-q)*(f (legalRefresh x i false)-f x) else 0
  have B (i : ℕ) : |z i| ≤ 2*C := by
    unfold z
    split
    · have K1 := mul_le_mul_of_nonneg_left (H (legalRefresh x i true)) hq
      have K2 := mul_le_mul_of_nonneg_left (H (legalRefresh x i false)) hm
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg hq,abs_of_nonneg hm]
      exact (add_le_add K1 K2).trans_eq (by ring)
    · simpa using mul_nonneg zero_le_two hC
  change |∑ i ∈ Finset.range m,z i| ≤ _
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range m, 2*C := Finset.sum_le_sum fun i _=>B i
    _ = (m:ℝ)*(2*C) := by simp
    _ ≤ _ := by nlinarith only [hC]

def interiorMatrixGenerator (N : ℕ) (q : ℝ) (f : FiniteState N→ℝ) (u : FiniteState N) : ℝ :=
  interiorGenerator N q (f ∘ restrictState N) (extendState N u)

lemma interiorMatrixGenerator_consistent (m N : ℕ) (hm : m<N) (q : ℝ) (f : State→ℝ)
    (hf : prefixObservable m f) (x : State) :
    interiorMatrixGenerator N q (f ∘ extendState N) (restrictState N x)=interiorGenerator m q f x := by
  have HE : (f ∘ extendState N) ∘ restrictState N = f := by
    funext x
    exact hf _ _ (fun i hi=>extend_restrict_eq x (hi.trans hm))
  unfold interiorMatrixGenerator
  rw [HE,interiorGenerator_support_stable m N hm.le q f hf]
  exact interiorGenerator_prefix m q f hf _ _ (fun i hi=>extend_restrict_eq x (hi.trans_le hm))

#print axioms interiorMatrixGenerator_consistent
end FA1FFront
