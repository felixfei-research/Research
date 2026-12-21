import SteklovCellTrialPush

/-!
Lipschitz regularity of the actual inverse triangular chart on a bounded
patch, with explicit nonvanishing of its width. Product-distance bounds
are used only to obtain Lipschitz regularity, never to define arclength.
-/
noncomputable section
open MeasureTheory Set Metric
open scoped NNReal

namespace SharpSteklov

private theorem lipschitzOn_mul_bound
    {E : Type*} [PseudoMetricSpace E] {D : Set E} {f g : E → ℝ} {Kf Kg A B : ℝ≥0}
    (hf : LipschitzOnWith Kf f D) (hg : LipschitzOnWith Kg g D)
    (hA : ∀ x ∈ D, |f x| ≤ (A : ℝ)) (hB : ∀ x ∈ D, |g x| ≤ (B : ℝ)) :
    LipschitzOnWith (Kf*B + A*Kg) (fun x => f x*g x) D := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hf' : |f x - f y| ≤ (Kf : ℝ)*dist x y := by
    simpa only [Real.dist_eq] using hf.dist_le_mul x hx y hy
  have hg' : |g x - g y| ≤ (Kg : ℝ)*dist x y := by
    simpa only [Real.dist_eq] using hg.dist_le_mul x hx y hy
  rw [Real.dist_eq, show f x*g x-f y*g y =
    (f x-f y)*g x+f y*(g x-g y) by ring]
  calc
    _ ≤ |(f x-f y)*g x|+|f y*(g x-g y)| := abs_add_le _ _
    _ = |f x-f y| * |g x| + |f y| * |g x-g y| := by rw [abs_mul,abs_mul]
    _ ≤ ((Kf : ℝ)*dist x y)*(B : ℝ)+(A : ℝ)*((Kg : ℝ)*dist x y) :=
      add_le_add (mul_le_mul hf' (hB x hx) (abs_nonneg _) (mul_nonneg Kf.2 dist_nonneg))
        (mul_le_mul (hA y hy) hg' (abs_nonneg _) A.2)
    _ = _ := by push_cast; ring

private theorem lipschitzOn_inv_of_pos_lower
    {E : Type*} [PseudoMetricSpace E] {D : Set E} {a : E → ℝ} {K ε : ℝ≥0}
    (hε : 0 < (ε : ℝ)) (ha : LipschitzOnWith K a D)
    (hLower : ∀ x ∈ D, (ε : ℝ) ≤ a x) :
    LipschitzOnWith (K/ε^2) (fun z => (a z)⁻¹) D := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hp := hε.trans_le (hLower x hx)
  have hq := hε.trans_le (hLower y hy)
  have hh : |a y-a x| ≤ (K : ℝ)*dist x y := by
    simpa only [Real.dist_eq,dist_comm y x] using ha.dist_le_mul y hy x hx
  have he : (a x)⁻¹-(a y)⁻¹ = (a y-a x)/(a x*a y) := by
    field_simp [hp.ne',hq.ne'] <;> ring
  have hd : (ε : ℝ)^2 ≤ a x*a y := by
    simpa only [pow_two] using mul_le_mul (hLower x hx) (hLower y hy) hε.le hp.le
  rw [Real.dist_eq,he,abs_div,abs_of_pos (mul_pos hp hq)]
  calc
    _ ≤ |a y-a x|/(ε : ℝ)^2 := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hε) hd
    _ ≤ ((K : ℝ)*dist x y)/(ε : ℝ)^2 := div_le_div_of_nonneg_right hh (sq_nonneg _)
    _ = _ := by push_cast; ring

theorem lipschitzOn_affineVerticalCoordinate {I V : Set ℝ} {a c : ℝ → ℝ}
    {Ka Kc ε C Z : ℝ≥0} (hε : 0 < (ε : ℝ))
    (ha : LipschitzOnWith Ka a I) (hc : LipschitzOnWith Kc c I)
    (haLower : ∀ x ∈ I, (ε : ℝ) ≤ a x)
    (hcBound : ∀ x ∈ I, |c x| ≤ (C : ℝ)) (hV : ∀ z ∈ V, |z| ≤ (Z : ℝ)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun z : ℝ × ℝ => (z.2-c z.1)/a z.1) (I ×ˢ V) ∧
      (∀ z ∈ I ×ˢ V, |(z.2-c z.1)/a z.1| ≤ ((Z+C)/ε : ℝ≥0)) := by
  let A (z : ℝ × ℝ) := a z.1
  let N (z : ℝ × ℝ) := z.2-c z.1
  have ha' : LipschitzOnWith Ka A (I ×ˢ V) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    have h := ha.dist_le_mul z.1 hz.1 w.1 hw.1
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) Ka.2)
  have hn : LipschitzOnWith (1+Kc) N (I ×ˢ V) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    have hc' : |c z.1-c w.1| ≤ (Kc : ℝ)*dist z w := by
      have e : |c z.1-c w.1| ≤ (Kc : ℝ)*dist z.1 w.1 := by
        simpa only [Real.dist_eq] using hc.dist_le_mul z.1 hz.1 w.1 hw.1
      exact e.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) Kc.2)
    have hy : |z.2-w.2| ≤ dist z w := by
      simpa only [← Real.dist_eq] using (le_max_right (dist z.1 w.1) (dist z.2 w.2))
    rw [Real.dist_eq,show N z-N w=(z.2-w.2)+(-(c z.1-c w.1)) by dsimp [N]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    nlinarith only [hy,hc']
  have hN : ∀ z ∈ I ×ˢ V, |N z| ≤ ((Z+C : ℝ≥0) : ℝ) := by
    intro z hz
    change |z.2-c z.1| ≤ _
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    simpa only [abs_neg,NNReal.coe_add] using add_le_add (hV z.2 hz.2) (hcBound z.1 hz.1)
  have hi := lipschitzOn_inv_of_pos_lower hε ha' (fun z hz => haLower z.1 hz.1)
  have hInv : ∀ z ∈ I ×ˢ V, |(A z)⁻¹| ≤ ((ε⁻¹ : ℝ≥0) : ℝ) := by
    intro z hz
    have hp := hε.trans_le (haLower z.1 hz.1)
    rw [abs_of_pos (inv_pos.mpr hp),NNReal.coe_inv,← one_div,← one_div]
    exact div_le_div_of_nonneg_left zero_le_one hε (haLower z.1 hz.1)
  have H := lipschitzOn_mul_bound hn hi hN hInv
  refine ⟨(1+Kc)*ε⁻¹ + (Z+C)*(Ka/ε^2),?_,?_⟩
  · simpa only [N,A,div_eq_mul_inv] using H
  · intro z hz
    change |N z / A z| ≤ _
    rw [div_eq_mul_inv,abs_mul]
    calc
      _ ≤ ((Z+C : ℝ≥0) : ℝ) * ((ε⁻¹ : ℝ≥0) : ℝ) :=
        mul_le_mul (hN z hz) (hInv z hz) (abs_nonneg _) (Z+C).2
      _ = _ := by simp only [div_eq_mul_inv,NNReal.coe_mul,NNReal.coe_inv]

/-- The actual physically transported test, glued by zero, is Lipschitz on
the bounding slab.  The input uniform Lipschitz constant is for the given
smooth flat test on the compact chart box, not for its cut extension. -/
theorem lipschitzOn_physicalCellPush {l r : ℝ} {V : Set ℝ} {a c : ℝ → ℝ}
    {Ka Kc Ku ε C Z : ℝ≥0} (hlr : l ≤ r) (hε : 0 < (ε : ℝ)) (u : PlanarTest)
    (ha : LipschitzOnWith Ka a (Icc l r)) (hc : LipschitzOnWith Kc c (Icc l r))
    (haLower : ∀ x ∈ Icc l r, (ε : ℝ) ≤ a x)
    (hcBound : ∀ x ∈ Icc l r, |c x| ≤ (C : ℝ)) (hV : ∀ z ∈ V, |z| ≤ (Z : ℝ))
    (hU : LipschitzOnWith Ku (fun z : ℝ × ℝ => u z.1 z.2)
      (Icc l r ×ˢ Icc (-(((Z+C)/ε : ℝ≥0) : ℝ)) (((Z+C)/ε : ℝ≥0) : ℝ)))
    (hEnd : ∀ y : ℝ, u l y = 0 ∧ u r y = 0) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun z : ℝ × ℝ => physicalCellPush l r a c u z.1 z.2)
      (Set.univ ×ˢ V) := by
  obtain ⟨K,hy,hY⟩ := lipschitzOn_affineVerticalCoordinate hε ha hc haLower hcBound hV
  have hx : LipschitzOnWith 1 (fun z : ℝ × ℝ => z.1) (Icc l r ×ˢ V) := by
    apply LipschitzOnWith.mk_one
    intro x _ y _
    exact le_max_left _ _
  have hm : MapsTo (fun z : ℝ × ℝ => (z.1,(z.2-c z.1)/a z.1)) (Icc l r ×ˢ V)
      (Icc l r ×ˢ Icc (-(((Z+C)/ε : ℝ≥0) : ℝ)) (((Z+C)/ε : ℝ≥0) : ℝ)) :=
    fun z hz => ⟨hz.1,(abs_le.mp (hY z hz))⟩
  have hp : LipschitzOnWith (Ku*max 1 K) (fun z : ℝ × ℝ => affineVerticalTest a c u z.1 z.2)
      (Icc l r ×ˢ V) :=
    hU.comp (hx.prodMk hy) hm
  exact ⟨_, lipschitzOn_cutExtend hlr (Ku*max 1 K) V (affineVerticalTest a c u) hp
    (fun z _ => affineVerticalTest_end_helper a c u hEnd z)⟩

#print axioms lipschitzOn_affineVerticalCoordinate
#print axioms lipschitzOn_physicalCellPush

end SharpSteklov
