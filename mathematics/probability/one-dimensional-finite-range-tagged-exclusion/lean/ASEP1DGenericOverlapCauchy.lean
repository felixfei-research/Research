import ASEP1DLabBlockCenteredDual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem finsetOverlap_sum_bound {α β:Type*} [DecidableEq α] [DecidableEq β] (V:Finset α) (U:Finset β)
    (W:α→Finset β) (hW:∀x∈V,W x⊆U) (M:ℕ) (hM:∀z∈U,(V.filter (fun x=>z∈W x)).card≤M)
    (D:β→ℝ) (hD:∀z,0≤D z):
    (∑x∈V,∑z∈W x,D z)≤(M:ℝ)*∑z∈U,D z:=by
  have h(x:α)(hx:x∈V):(∑z∈W x,D z)=∑z∈U,if z∈W x then D z else 0:=by
    rw [←Finset.sum_subset (hW x hx) (fun z hz hnot=>if_neg hnot)]
    exact Finset.sum_congr rfl (fun z hz=>by simp [hz])
  rw [Finset.sum_congr rfl h,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  have H:(∑x∈V,if z∈W x then D z else 0)=((V.filter (fun x=>z∈W x)).card:ℝ)*D z:=by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [H]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM z hz) (hD z)

theorem finsetOverlap_cauchy {α β:Type*} [DecidableEq α] [DecidableEq β] (V:Finset α) (U:Finset β)
    (W:α→Finset β) (hW:∀x∈V,W x⊆U) (L M:ℕ) (hL:∀x∈V,(W x).card≤L) (hM:∀z∈U,(V.filter (fun x=>z∈W x)).card≤M)
    (w:α→ℝ) (d:β→ℝ):
    (∑x∈V,|w x| *(∑z∈W x,d z))^2≤(L:ℝ)*(M:ℝ)*(∑x∈V,w x^2)*(∑z∈U,d z^2):=by
  have H:=Finset.sum_mul_sq_le_sq_mul_sq V (fun x=>|w x|) (fun x=>∑z∈W x,d z)
  simp_rw [sq_abs] at H
  have h(x:α)(hx:x∈V):(∑z∈W x,d z)^2≤(L:ℝ)*∑z∈W x,d z^2:=by
    have hh:=Finset.sum_mul_sq_le_sq_mul_sq (W x) (fun _=>1) d
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hL x hx) (Finset.sum_nonneg fun _ _=>sq_nonneg _))
  have H2:(∑x∈V,(∑z∈W x,d z)^2)≤(L:ℝ)*((M:ℝ)*∑z∈U,d z^2):=by
    calc
      _≤∑x∈V,(L:ℝ)*∑z∈W x,d z^2:=Finset.sum_le_sum h
      _=(L:ℝ)*∑x∈V,∑z∈W x,d z^2:=by rw [Finset.mul_sum]
      _≤_:=mul_le_mul_of_nonneg_left (finsetOverlap_sum_bound V U W hW M hM (fun z=>d z^2) (fun z=>sq_nonneg _)) (by positivity)
  apply H.trans
  calc
    _≤(∑x∈V,w x^2)*((L:ℝ)*((M:ℝ)*∑z∈U,d z^2)):=mul_le_mul_of_nonneg_left H2 (Finset.sum_nonneg fun _ _=>sq_nonneg _)
    _=_:=by ring
#print axioms finsetOverlap_sum_bound
#print axioms finsetOverlap_cauchy
end
end ASEP1D
