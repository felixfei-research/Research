import ASEP1DHeightBoxDriftSupport
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
def heightAffineClip (y c:ℝ) (T t:NNReal):ℝ:=y+c*(min T t:NNReal)
theorem heightAffineClip_eq (y c:ℝ) (T t:NNReal) (ht:t≤T):
    heightAffineClip y c T t=y+c*t:=by simp [heightAffineClip,min_eq_right ht]
theorem heightAffineClip_lipschitz (y c:ℝ) (T s t:NNReal):
    |heightAffineClip y c T s-heightAffineClip y c T t|≤|c| * |(s:ℝ)-(t:ℝ)|:=by
  unfold heightAffineClip
  rw [show y+c*(min T s:NNReal)-(y+c*(min T t:NNReal))=c*((min T s:NNReal)-(min T t:NNReal):ℝ) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  push_cast
  have H:LipschitzWith 1 (fun x:ℝ=>min (T:ℝ) x):=by
    simpa using (LipschitzWith.const (T:ℝ)).min LipschitzWith.id
  simpa [Real.dist_eq] using H.dist_le_mul (s:ℝ) (t:ℝ)
theorem heightAffineClip_support (y c:ℝ) (T:NNReal):
    ∀t:NNReal,Finset.Icc ⌊heightAffineClip y c T t⌋ (⌊heightAffineClip y c T t⌋+(0:ℤ))⊆
      Finset.Icc ⌊min y (y+c*T)⌋ ⌊max y (y+c*T)⌋ :=by
  intro t k hk
  have h0:0≤((min T t:NNReal):ℝ):=NNReal.coe_nonneg _
  have h1:((min T t:NNReal):ℝ)≤T:=NNReal.coe_le_coe.mpr (min_le_left _ _)
  have hy1:min y (y+c*T)≤heightAffineClip y c T t:=by
    unfold heightAffineClip
    rcases le_total 0 c with h|h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have hy2:heightAffineClip y c T t≤max y (y+c*T):=by
    unfold heightAffineClip
    rcases le_total 0 c with h|h
    · exact (show y+c*((min T t:NNReal):ℝ)≤y+c*T by nlinarith).trans (le_max_right _ _)
    · exact (show y+c*((min T t:NNReal):ℝ)≤y by nlinarith).trans (le_max_left _ _)
  have hh:=Finset.mem_Icc.mp hk
  exact Finset.mem_Icc.mpr ⟨(Int.floor_mono hy1).trans hh.1,(show k≤⌊heightAffineClip y c T t⌋ by simpa using hh.2).trans (Int.floor_mono hy2)⟩
def heightAffineClipBox (N:ℕ) (y c:ℝ) (T:NNReal):Finset ℤ:=
  Finset.Icc ⌊min y (y+c*T)⌋ (⌊max y (y+c*T)⌋+(N:ℤ))
theorem heightAffineClipBox_support (N:ℕ) (y c:ℝ) (T t:NNReal):
    Finset.Icc ⌊heightAffineClip y c T t⌋ (⌊heightAffineClip y c T t⌋+(N:ℤ))⊆heightAffineClipBox N y c T:=by
  have h:=heightAffineClip_support y c T t (show ⌊heightAffineClip y c T t⌋∈Finset.Icc _ _ by simp)
  have hh:=Finset.mem_Icc.mp h
  intro k hk
  have H:=Finset.mem_Icc.mp hk
  exact Finset.mem_Icc.mpr ⟨hh.1.trans H.1,by omega⟩
#print axioms heightAffineClip_lipschitz
#print axioms heightAffineClipBox_support
end
end ASEP1D
