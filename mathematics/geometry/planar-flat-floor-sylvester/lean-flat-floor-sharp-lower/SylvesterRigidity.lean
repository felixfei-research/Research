import SylvesterMainLower

open Set MeasureTheory intervalIntegral
noncomputable section
namespace SylvesterTriangle
namespace NormalBody
variable (K : NormalBody)

theorem equality_single_width {z : ℝ} (hz : z ∈ Ioo 0 K.height)
    (he : 2*K.baseline z = z*K.width z) :
    K.width z = Real.sqrt (capArea K.extendedWidth K.height z) := by
  let A := capArea K.extendedWidth K.height
  let W := K.extendedWidth
  let r (t : ℝ) := W t/Real.sqrt (A t)
  have hap (t : ℝ) (ht : t ∈ Icc 0 z) : 0 < A t :=
    K.cap_positive ⟨ht.1,ht.2.trans_lt hz.2⟩
  have hs (t : ℝ) (ht : t ∈ Icc 0 z) : Real.sqrt (A t) ≠ 0 := (Real.sqrt_pos.2 (hap t ht)).ne'
  have hA : Continuous A :=
    (show Differentiable ℝ A from fun x =>
      (tail_derivative K.extendedWidth_continuous _ x).differentiableAt).continuous
  have hf : ContinuousOn r (Icc 0 z) := K.extendedWidth_continuous.continuousOn.div
    (Real.continuous_sqrt.comp hA).continuousOn hs
  have hl (t : ℝ) (ht : t ∈ Icc 0 z) : r t ≤ r z :=
    capRatio_increases K.extendedWidth_continuous
      (K.width_concave.congr fun t ht => (K.extendedWidth_eq ht).symm)
      (fun t ht => by dsimp [W]; rw [K.extendedWidth_eq ht]; exact K.width_nonneg t ht)
      ht.1 ht.2 hz.2.le (hap t ht) (hap z ⟨hz.1.le,le_rfl⟩)
  have hd (t : ℝ) (ht : t ∈ uIcc 0 z) :
      HasDerivAt (fun x => (-2:ℝ)*Real.sqrt (A x)) (r t) t := by
    rw [uIcc_of_le hz.1.le] at ht
    convert (((tail_derivative K.extendedWidth_continuous K.height t).sqrt (hap t ht).ne').const_mul (-2)) using 1
    dsimp [r,W,A] at *
    field_simp [hs t ht]
  have hi := integral_eq_sub_of_hasDerivAt hd (hf.intervalIntegrable_of_Icc hz.1.le)
  have hA0 : A 0=1 := K.total_width_integral
  rw [hA0,Real.sqrt_one] at hi
  have eqConst : (∫ x in 0..z, r x) = ∫ _ in 0..z, r z := by
    rw [hi,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    have hpos := Real.sqrt_pos.2 (hap z ⟨hz.1.le,le_rfl⟩)
    dsimp only [r,W]
    rw [K.extendedWidth_eq ⟨hz.1.le,hz.2.le⟩]
    apply (mul_right_inj' hpos.ne').mp
    have e : (z*(K.width z/Real.sqrt (A z)))*Real.sqrt (A z)=z*K.width z := by field_simp
    rw [mul_comm (Real.sqrt (A z)) (z*(K.width z/Real.sqrt (A z))),e]
    change 2*(Real.sqrt (A z)*(1-Real.sqrt (A z))) = _ at he
    linarith
  have hh : r 0 = r z := by
    apply le_antisymm (hl 0 ⟨le_rfl,hz.1.le⟩)
    by_contra! h
    exact (ne_of_lt (integral_lt_integral_of_continuousOn_of_le_of_exists_lt hz.1 hf
      continuousOn_const (fun x hx => hl x (Ioc_subset_Icc_self hx)) ⟨0,⟨le_rfl,hz.1.le⟩,h⟩)) eqConst
  have hr0 : r 0=1 := by
    dsimp only [r,W]
    rw [hA0, Real.sqrt_one,div_one,K.extendedWidth_eq ⟨le_rfl,K.height_pos.le⟩,K.width_zero]
  rw [hr0] at hh
  dsimp only [r,W] at hh
  rw [K.extendedWidth_eq ⟨hz.1.le,hz.2.le⟩] at hh
  have hpos := Real.sqrt_pos.2 (hap z ⟨hz.1.le,le_rfl⟩)
  simpa using (div_eq_iff hpos.ne').mp hh.symm

theorem equality_all_width {K : NormalBody}
    (he : ∀ z ∈ Ioo 0 K.height, 2*K.baseline z = z*K.width z) :
    K.height = 2 ∧ ∀ z ∈ Icc 0 K.height, K.width z = 1-z/2 := by
  let A := capArea K.extendedWidth K.height
  let S (x : ℝ) := Real.sqrt (A x)
  have hC : Continuous S := Real.continuous_sqrt.comp
    (show Differentiable ℝ A from fun x => (tail_derivative K.extendedWidth_continuous _ x).differentiableAt).continuous
  have hd (x : ℝ) (hx : x ∈ Ioo 0 K.height) : HasDerivAt S (-(1/2:ℝ)) x := by
    have hp := K.cap_positive ⟨hx.1.le,hx.2⟩
    have ht := (tail_derivative K.extendedWidth_continuous K.height x).sqrt hp.ne'
    have hw := K.equality_single_width hx (he x hx)
    have he : -(K.extendedWidth x)/(2*S x) = -(1/2:ℝ) := by
      rw [K.extendedWidth_eq ⟨hx.1.le,hx.2.le⟩,hw]
      have hpos : 0 < S x := Real.sqrt_pos.2 hp
      change -S x/(2*S x) = _
      field_simp
    exact he ▸ ht
  have h0 : S 0=1 := by dsimp [S,A]; rw [K.total_width_integral,Real.sqrt_one]
  have hH : S K.height=0 := by simp [S,A,capArea]
  have hlin (x : ℝ) (hx : x ∈ Icc 0 K.height) : S x = 1-x/2 := by
    have hD (u : ℝ) (hu : u ∈ Ioo 0 x) : HasDerivAt S (-(1/2:ℝ)) u :=
      hd u ⟨hu.1,hu.2.trans_le hx.2⟩
    have h := integral_eq_sub_of_hasDerivAt_of_le hx.1 hC.continuousOn hD
      (show IntervalIntegrable (fun _ => -(1/2:ℝ)) volume 0 x from continuous_const.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,h0] at h
    linarith
  have h2 := hlin K.height ⟨K.height_pos.le,le_rfl⟩
  rw [hH] at h2
  refine ⟨by linarith, ?_⟩
  have Heq : EqOn K.extendedWidth S (Icc 0 K.height) := by
    have hn : EqOn K.extendedWidth S (Ioo 0 K.height) := by
      intro x hx
      rw [K.extendedWidth_eq ⟨hx.1.le,hx.2.le⟩]
      exact K.equality_single_width hx (he x hx)
    rw [← closure_Ioo K.height_pos.ne]
    exact hn.closure K.extendedWidth_continuous hC
  intro z hz
  rw [← K.extendedWidth_eq hz]
  exact (Heq hz).trans (hlin z hz)

def isTriangle (K : NormalBody) : Prop :=
  ∃ x : ℝ, K.carrier = convexHull ℝ ({(0,0),(1,0),(x,K.height)} : Set Plane)

theorem linear_width_triangle (K : NormalBody) (hH : K.height=2)
    (hw : ∀ z ∈ Icc 0 K.height, K.width z = 1-z/2) : K.isTriangle := by
  have hh := hw K.height ⟨K.height_pos.le,le_rfl⟩
  have hr : K.right K.height = K.left K.height := by dsimp [width] at hh; linarith
  let a := K.left K.height / K.height
  have he : a*K.height=K.left K.height := div_mul_cancel₀ _ K.height_pos.ne'
  refine ⟨a*K.height,?_⟩
  rw [← middle_eq_hull a K.height K.height_pos]
  apply Subset.antisymm ?_ ?_
  · intro p hp
    have hy := K.heightBounds hp
    have hEnds := K.slice_chords K.height_pos le_rfl hy
    have hww := hw p.2 hy
    have hL : K.left p.2 = a*p.2 := by
      have hl := hEnds.1
      have hh : p.2 / K.height * K.left K.height = a*p.2 := by dsimp [a]; ring
      rw [hh] at hl
      have ht : 1+(p.2/K.height)*(K.right K.height-1) = 1+(a-1/K.height)*p.2 := by
        rw [hr]; dsimp [a]; ring
      have hi := hEnds.2
      rw [ht] at hi
      dsimp [width] at hww
      rw [hH] at hi
      linarith
    have hRt : K.right p.2 = 1+(a-1/K.height)*p.2 := by
      dsimp [width] at hww
      rw [hL] at hww
      rw [hH]
      linarith
    have hp' : p.1 ∈ K.slice p.2 := hp
    rw [(K.endpoints hy).2.2,hL,hRt] at hp'
    refine ⟨⟨hy,sub_nonneg.mpr hp'.1⟩,?_⟩
    change p.1-(a-1/K.height)*p.2 ≤ 1
    linarith [hp'.2]
  · rw [middle_eq_hull a K.height K.height_pos]
    refine convexHull_min ?_ K.convex
    intro p hp
    rcases (show p=(0,0) ∨ p=(1,0) ∨ p=(a*K.height,K.height) by
      simpa only [mem_insert_iff,mem_singleton_iff] using hp) with rfl|rfl|rfl
    · exact (K.floor 0).mpr ⟨le_rfl,zero_le_one⟩
    · exact (K.floor 1).mpr ⟨zero_le_one,le_rfl⟩
    · rw [he]; exact (K.endpoints ⟨K.height_pos.le,le_rfl⟩).1

theorem nontriangle_exists_strict (K : NormalBody) (h : ¬ K.isTriangle) :
    ∃ z ∈ Ioo 0 K.height, 2*K.baseline z < z*K.width z := by
  by_contra! hc
  have he (z : ℝ) (hz : z ∈ Ioo 0 K.height) : 2*K.baseline z = z*K.width z :=
    le_antisymm (by have hq := K.actual_equal_mass_bound ⟨hz.1.le,hz.2⟩; dsimp [baseline]; nlinarith) (hc z hz)
  obtain ⟨hH,hw⟩ := equality_all_width he
  exact h (linear_width_triangle K hH hw)

end NormalBody
end SylvesterTriangle
