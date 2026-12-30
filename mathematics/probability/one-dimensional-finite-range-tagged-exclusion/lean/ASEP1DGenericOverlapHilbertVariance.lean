import ASEP1DLabGeneratingBlockActualDual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1600000
theorem finsetOverlapHilbert_variance {α H:Type*} [DecidableEq α] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V:Finset α) (r:α→α→Prop) (hsym:∀x y,r x y↔r y x) (M:ℕ) (hM:∀x∈V,(V.filter (r x)).card≤M)
    (X:α→H) (K:ℝ) (hK:0≤K) (hX:∀x∈V,‖X x‖^2≤K)
    (h0:∀x∈V,∀y∈V,¬r x y→inner ℝ (X x) (X y)=0) (w:α→ℝ):
    ‖∑x∈V,w x • X x‖^2≤K*(M:ℝ)*∑x∈V,w x^2:=by
  let W:=fun x=>V.filter (r x)
  let A:=fun x y=>w x*w y*inner ℝ (X x) (X y)
  have hCov(x y:α)(hx:x∈V)(hy:y∈V):|inner ℝ (X x) (X y)|≤K:=by
    apply (abs_real_inner_le_norm _ _).trans
    nlinarith [hX x hx,hX y hy,sq_nonneg (‖X x‖-‖X y‖)]
  have hterm(x y:α)(hx:x∈V)(hy:y∈V):A x y≤(if r x y then K*((w x)^2+(w y)^2)/2 else 0):=by
    split_ifs with h
    · calc
        _≤|A x y|:=le_abs_self _
        _=|w x*w y| *|inner ℝ (X x) (X y)|:=abs_mul _ _
        _≤|w x*w y| *K:=mul_le_mul_of_nonneg_left (hCov x y hx hy) (abs_nonneg _)
        _≤K*((w x)^2+(w y)^2)/2:=by
          rw [abs_mul]
          nlinarith [mul_nonneg hK (sq_nonneg (|w x|-|w y|)),sq_abs (w x),sq_abs (w y)]
    · unfold A
      rw [h0 x hx y hy h,mul_zero]
  have hEq:‖∑x∈V,w x • X x‖^2=∑x∈V,∑y∈V,A x y:=by
    rw [←real_inner_self_eq_norm_sq,sum_inner]
    simp_rw [inner_sum,real_inner_smul_left,real_inner_smul_right,A]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    ring
  rw [hEq]
  apply (Finset.sum_le_sum (fun x hx=>Finset.sum_le_sum (fun y hy=>hterm x y hx hy))).trans
  have hsum(x:α):(∑y∈V,if r x y then K*((w x)^2+(w y)^2)/2 else 0)=(K/2)*(∑y∈W x,((w x)^2+(w y)^2)):=by
    rw [←Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    ring
  rw [Finset.sum_congr rfl (fun x _=>hsum x),←Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib]
  have H1:(∑x∈V,∑y∈W x,w x^2)≤(M:ℝ)*∑x∈V,w x^2:=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM x hx) (sq_nonneg _)
  have hw:∀x∈V,W x⊆V:=fun x hx=>Finset.filter_subset _ _
  have hm:∀z∈V,(V.filter (fun x=>z∈W x)).card≤M:=by
    intro z hz
    have E:V.filter (fun x=>z∈W x)=W z:=by
      ext x
      simp only [W,Finset.mem_filter]
      constructor
      · rintro ⟨hx,_,h⟩;exact ⟨hx,(hsym x z).mp h⟩
      · rintro ⟨hx,h⟩;exact ⟨hx,hz,(hsym z x).mp h⟩
    rw [E];exact hM z hz
  have H2:=finsetOverlap_sum_bound V V W hw M hm (fun x=>w x^2) (fun x=>sq_nonneg _)
  calc
    _≤(K/2)*((M:ℝ)*∑x∈V,w x^2+(M:ℝ)*∑x∈V,w x^2):=mul_le_mul_of_nonneg_left (add_le_add H1 H2) (by positivity)
    _=_:=by ring
#print axioms finsetOverlapHilbert_variance
end
end ASEP1D
