import SteklovRadialCoordinates

noncomputable section
open Set Metric
open scoped NNReal Pointwise Topology
namespace SharpSteklov

theorem steklov_scale_cart (r x y : ℝ) :
    r • planeCart x y = planeCart (r*x) (r*y) := by
  apply (WithLp.equiv 2 (Fin 2→ℝ)).injective
  funext i
  fin_cases i <;> rfl

theorem steklov_square_dir_zero (t : ℝ) : steklovSquareDir 0 t = planeCart 1 t := by
  simp [steklovSquareDir]
theorem steklov_square_dir_one (t : ℝ) : steklovSquareDir 1 t = planeCart (-1) t := by
  simp only [steklovSquareDir,show (1:Fin 4)≠0 by decide,if_false,if_true]
theorem steklov_square_dir_two (t : ℝ) : steklovSquareDir 2 t = planeCart t 1 := by
  simp only [steklovSquareDir,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,if_false,if_true]
theorem steklov_square_dir_three (t : ℝ) : steklovSquareDir 3 t = planeCart t (-1) := by
  simp only [steklovSquareDir,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide,if_false]

theorem steklov_square_dir_cover {z : Plane} (hz : z≠0) :
    ∃ (i : Fin 4) (t r : ℝ), t∈Icc (-1:ℝ) 1 ∧ 0<r ∧ z=r • steklovSquareDir i t := by
  let x:=euclideanX z
  let y:=euclideanY z
  have hre : z=planeCart x y := (planeCart_reconstruct z).symm
  have hn : x≠0∨y≠0 := by
    by_contra! H
    apply hz
    rw [hre,H.1,H.2]
    apply (WithLp.equiv 2 (Fin 2→ℝ)).injective
    funext i
    fin_cases i <;> rfl
  have hI {a b : ℝ} (hb : 0<b) (h : |a|≤b) : a/b∈Icc (-1:ℝ) 1 :=
    abs_le.mp (by rw [abs_div,abs_of_pos hb,div_le_iff₀ hb,one_mul]; exact h)
  by_cases h : |y|≤|x|
  · have hx : x≠0 := by
      intro hx
      rw [hx,abs_zero] at h
      have hy : y=0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg y))
      exact hn.elim (fun k=>k hx) (fun k=>k hy)
    by_cases hx' : 0<x
    · refine ⟨0,y/x,x,hI hx' (by simpa [abs_of_pos hx'] using h),hx',?_⟩
      rw [hre,steklov_square_dir_zero,steklov_scale_cart,mul_one]
      congr 1
      field_simp
    · have hxn : 0< -x := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hx') hx)
      refine ⟨1,y/(-x),-x,hI hxn (by simpa [abs_of_neg (neg_pos.mp hxn)] using h),hxn,?_⟩
      rw [hre,steklov_square_dir_one,steklov_scale_cart]
      congr 1 <;> field_simp <;> ring
  · have hy : y≠0 := by
      intro hy
      rw [hy,abs_zero] at h
      exact h (abs_nonneg x)
    have hxy : |x|≤|y| := (lt_of_not_ge h).le
    by_cases hy' : 0<y
    · refine ⟨2,x/y,y,hI hy' (by simpa [abs_of_pos hy'] using hxy),hy',?_⟩
      rw [hre,steklov_square_dir_two,steklov_scale_cart,mul_one]
      congr 1
      field_simp
    · have hyn : 0< -y := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hy') hy)
      refine ⟨3,x/(-y),-y,hI hyn (by simpa [abs_of_neg (neg_pos.mp hyn)] using hxy),hyn,?_⟩
      rw [hre,steklov_square_dir_three,steklov_scale_cart]
      congr 1 <;> field_simp <;> ring

theorem steklov_frontier_chart_cover (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) :
    frontier K.carrier=⋃ i : Fin 4,steklovRadialChart K c i '' Icc (-1:ℝ) 1 := by
  ext z
  constructor
  · intro hz
    have hg := (steklov_gauge_frontier K.convex hc (z:=z-c)).2 (by simpa [add_comm] using hz)
    have hn : z-c≠0 := by
      intro H
      rw [H,steklovGauge,gauge_zero] at hg
      norm_num at hg
    obtain ⟨i,t,r,ht,hr,he⟩ := steklov_square_dir_cover hn
    have hp := steklov_gauge_pos K.compact hc (steklov_squareDir_nonzero i t)
    rw [he,steklovGauge,gauge_smul_of_nonneg hr.le,smul_eq_mul] at hg
    have hr' : r=steklovRadialRadius K c i t := by
      unfold steklovRadialRadius steklovGauge
      simpa only [one_div] using (eq_div_iff hp.ne').2 hg
    exact mem_iUnion.mpr ⟨i,⟨t,ht,by rw [steklovRadialChart,←hr',←he]; abel⟩⟩
  · intro h
    obtain ⟨i,t,ht,rfl⟩:=mem_iUnion.mp h
    exact steklov_radial_chart_mem K hc i t

#print axioms steklov_square_dir_cover
#print axioms steklov_frontier_chart_cover
end SharpSteklov
