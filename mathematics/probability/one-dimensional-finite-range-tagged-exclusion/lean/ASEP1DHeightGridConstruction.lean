import ASEP1DHeightOffCharacteristicMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
def heightRealGrid (m:ℤ) (d:ℝ):Finset ℝ:=(Finset.Icc (-m) m).image (fun k:ℤ=>(k:ℝ)*d)
theorem heightRealGrid_cover (m:ℤ) (hm:0≤m) (d:ℝ) (hd:0<d) (x:ℝ) (hx:|x|≤(m:ℝ)*d):
    ∃u∈heightRealGrid m d,|x-u|≤d:=by
  let k:ℤ:=⌊x/d⌋
  have h1:-(m:ℝ)≤x/d:=(le_div_iff₀ hd).mpr (by linarith [(abs_le.mp hx).1])
  have h2:x/d≤(m:ℝ):=(div_le_iff₀ hd).mpr (abs_le.mp hx).2
  have hk: -m≤k∧k≤m:=by
    constructor
    · exact Int.le_floor.mpr (by simpa using h1)
    · exact (Int.floor_mono h2).trans_eq (by simp)
  refine ⟨(k:ℝ)*d,Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr hk,rfl⟩,?_⟩
  have h0:(k:ℝ)≤x/d:=Int.floor_le _
  have h3:x/d<(k:ℝ)+1:=Int.lt_floor_add_one _
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hd).mp h0))]
  have HH: x<((k:ℝ)+1)*d :=(div_lt_iff₀ hd).mp h3
  linarith
theorem heightRealGrid_card (m:ℤ) (hm:0≤m) (d:ℝ):
    (heightRealGrid m d).card≤(2*m+1).toNat:=by
  unfold heightRealGrid
  apply Finset.card_image_le.trans
  rw [Int.card_Icc]
  omega
theorem heightRealGrid_bound (m:ℤ) (hm:0≤m) (d:ℝ) (hd:0≤d) (u:ℝ) (hu:u∈heightRealGrid m d):
    |u|≤(m:ℝ)*d:=by
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hu
  have h:=Finset.mem_Icc.mp hk
  have h1:-(m:ℝ)≤k:=by exact_mod_cast h.1
  have h2:(k:ℝ)≤m:=by exact_mod_cast h.2
  rw [abs_mul,abs_of_nonneg hd]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨h1,h2⟩) hd
theorem heightAffineClipBox_coordinateBound (N:ℕ) (y c:ℝ) (T:NNReal) (B:ℝ)
    (hy:|y|≤B) (hc:|c| * (T:ℝ)≤B) (k:ℤ) (hk:k∈heightAffineClipBox N y c T):
    |(k:ℝ)|≤2*B+N+1:=by
  have ht:|y+c*T|≤2*B:=(abs_add_le _ _).trans (by rw [abs_mul,abs_of_nonneg (NNReal.coe_nonneg _)];linarith)
  have hB:0≤B:=(abs_nonneg _).trans hy
  have hmin:-(2*B)≤min y (y+c*T):=le_min (by linarith [(abs_le.mp hy).1]) (abs_le.mp ht).1
  have hmax:max y (y+c*T)≤2*B:=max_le (by linarith [(abs_le.mp hy).2]) (abs_le.mp ht).2
  have H:=Finset.mem_Icc.mp hk
  have H0:((⌊min y (y+c*T)⌋:ℤ):ℝ)≤k:=by exact_mod_cast H.1
  have H1:(k:ℝ)≤((⌊max y (y+c*T)⌋:ℤ):ℝ)+N:=by exact_mod_cast H.2
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (min y (y+c*T)),Nat.cast_nonneg (α:=ℝ) N],by linarith [Int.floor_le (max y (y+c*T))]⟩
#print axioms heightRealGrid_cover
#print axioms heightRealGrid_card
#print axioms heightAffineClipBox_coordinateBound
end
end ASEP1D
