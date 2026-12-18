import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open Set Filter
open scoped Topology
namespace CoulombGap
noncomputable section
def kernel (s : ℝ) := 1/s^2
def jump (a b y₀ : ℝ) := kernel (a+y₀)-kernel (b+y₀)

theorem kernel_antitone {s t : ℝ} (hs : 0<s) (hst : s≤t) : kernel t ≤ kernel s := by
  unfold kernel
  apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hs)
  nlinarith [mul_nonneg (sub_nonneg.mpr hst) (show 0≤t+s by linarith)]

theorem jump_pos {a b y₀ : ℝ} (ha : 0<a+y₀) (hab : a<b) : 0<jump a b y₀ := by
  unfold jump kernel
  apply sub_pos.mpr
  apply div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos ha)
  nlinarith [mul_pos (show 0<b-a by linarith) (show 0<(b+y₀)+(a+y₀) by linarith)]

theorem kernel_cont {s : ℝ} (h : s≠0) : ContinuousAt kernel s := by
  exact continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 h)

/-- A one-sided derivative estimate, using the norm MVT after subtracting an upper
linear slope on interior subintervals, and continuity at the left endpoint. -/
theorem interior_slope (f f' : ℝ → ℝ) (a y L H : ℝ) (hay : a<y)
    (hc : ContinuousOn f (Icc a y))
    (hd : ∀ t ∈ Ioo a y, HasDerivAt f (f' t) t)
    (hdend : HasDerivAt f (f' y) y)
    (hband : ∀ t ∈ Ioo a y, L ≤ f' t ∧ f' t ≤ H) :
    L*(y-a) ≤ f y-f a := by
  have hi : ∀ s ∈ Ioo a y, f s-L*s ≤ f y-L*y := by
    intro s hs
    let g := fun x => f x-H*x
    have hg (t : ℝ) (ht : t ∈ Icc s y) :
        HasDerivWithinAt g (f' t-H) (Icc s y) t := by
      have hdt : HasDerivAt f (f' t) t := by
        rcases lt_or_eq_of_le ht.2 with h|rfl
        · exact hd t ⟨lt_of_lt_of_le hs.1 ht.1,h⟩
        · exact hdend
      simpa [g,Pi.sub_def] using
        (hdt.sub ((hasDerivAt_id t).const_mul H)).hasDerivWithinAt (s := Icc s y)
    have hb (t : ℝ) (ht : t ∈ Ico s y) : ‖f' t-H‖ ≤ H-L := by
      have hh := hband t ⟨lt_of_lt_of_le hs.1 ht.1,ht.2⟩
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hh.2)]
      linarith [hh.1]
    have hnorm := norm_image_sub_le_of_norm_deriv_le_segment' hg hb y
      (show y ∈ Icc s y from ⟨hs.2.le,le_rfl⟩)
    rw [Real.norm_eq_abs] at hnorm
    have hlow := (abs_le.mp hnorm).1
    dsimp [g] at hlow
    linarith
  have hmem : a ∈ closure (Ioo a y) := by
    rw [closure_Ioo hay.ne]
    exact ⟨le_rfl,hay.le⟩
  letI : (𝓝[Ioo a y] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have hf := (hc a ⟨le_rfl,hay.le⟩).mono (Ioo_subset_Icc_self)
  have hlim : Tendsto (fun s => f s-L*s) (𝓝[Ioo a y] a) (𝓝 (f a-L*a)) :=
    hf.tendsto.sub ((continuous_const.mul continuous_id).continuousAt.continuousWithinAt.tendsto)
  have hle := le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin hi)
  linarith

theorem wrong_label_right (U : ℝ → ℝ → ℝ) (T : ℝ → ℝ) (a b y₀ D η : ℝ)
    (ha : 0<a+y₀) (hab : a<b) (hD : 0<D) (hη : 0<η)
    (hT : Tendsto T (𝓝[>] y₀) (𝓝 a))
    (hzero : ∀ x, b≤x → 0≤U x y₀)
    (hcont : ∀ x, b≤x → ContinuousOn (U x) (Icc y₀ (y₀+D)))
    (hder : ∀ x, b≤x → ∀ y ∈ Ioo y₀ (y₀+D),
      HasDerivAt (U x) (-kernel (x+y)+kernel (y+T y)) y) :
    ∃ δ>0, ∀ x, b≤x → ∀ v, 0<v → v<δ →
      (jump a b y₀-η)*v ≤ U x (y₀+v) := by
  have hb : 0<b+y₀ := by linarith
  have hy : Tendsto (fun y : ℝ => y) (𝓝[>] y₀) (𝓝 y₀) :=
    continuous_id.continuousAt.continuousWithinAt.tendsto
  have hK1 : Tendsto (fun y => kernel (y+T y)) (𝓝[>] y₀) (𝓝 (kernel (y₀+a))) :=
    (kernel_cont (by linarith : y₀+a ≠ 0)).tendsto.comp (hy.add hT)
  have hK2 : Tendsto (fun y => kernel (b+y)) (𝓝[>] y₀) (𝓝 (kernel (b+y₀))) :=
    (kernel_cont (ne_of_gt hb)).tendsto.comp (tendsto_const_nhds.add hy)
  have hlow : ∀ᶠ y in 𝓝[>] y₀, jump a b y₀-η < kernel (y+T y)-kernel (b+y) := by
    apply (hK1.sub hK2).eventually
    apply Ioi_mem_nhds
    unfold jump
    rw [add_comm y₀ a]
    linarith
  have hup : ∀ᶠ y in 𝓝[>] y₀, kernel (y+T y) < kernel (a+y₀)+η := by
    exact hK1.eventually (p := fun z => z < kernel (a+y₀)+η)
      (Iio_mem_nhds (by rw [add_comm y₀ a]; linarith))
  obtain ⟨d,hd,hcol⟩ := Metric.mem_nhdsWithin_iff.mp (hlow.and hup)
  refine ⟨min d D,lt_min hd hD,?_⟩
  intro x hx v hv hv'
  let Y := y₀+v
  have hY : y₀<Y := by dsimp [Y]; linarith
  have hYD : Y<y₀+D := by have := lt_of_lt_of_le hv' (min_le_right d D); dsimp [Y]; linarith
  have hband (t : ℝ) (ht : t∈Ioo y₀ Y) :
      jump a b y₀-η ≤ -kernel (x+t)+kernel (t+T t) ∧
      -kernel (x+t)+kernel (t+T t) ≤ kernel (a+y₀)+η := by
    have hm : t ∈ Metric.ball y₀ d ∩ Ioi y₀ := by
      refine ⟨?_,ht.1⟩
      rw [Metric.mem_ball, Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
      have := lt_of_lt_of_le hv' (min_le_left d D)
      have hh := ht.2
      dsimp [Y] at hh
      linarith
    have hcol' := hcol hm
    have hpos : 0<b+t := by linarith [ht.1]
    have hmono := kernel_antitone hpos (show b+t≤x+t by linarith)
    have hnon : 0≤kernel (x+t) := div_nonneg (by norm_num) (sq_nonneg _)
    constructor
    · linarith only [hcol'.1,hmono]
    · linarith only [hcol'.2,hnon]
  have hf := interior_slope (U x) (fun y => -kernel (x+y)+kernel (y+T y))
    y₀ Y (jump a b y₀-η) (kernel (a+y₀)+η) hY
    ((hcont x hx).mono (Icc_subset_Icc le_rfl hYD.le))
    (fun t ht => hder x hx t ⟨ht.1,lt_trans ht.2 hYD⟩) (hder x hx Y ⟨hY,hYD⟩) hband
  dsimp [Y] at hf
  rw [add_sub_cancel_left] at hf
  exact le_trans hf (sub_le_self _ (hzero x hx))
theorem wrong_label_left (U : ℝ → ℝ → ℝ) (T : ℝ → ℝ) (ℓ a b y₀ D η : ℝ)
    (hℓ : 0<ℓ+y₀) (hℓa : ℓ≤a) (hab : a<b) (hD : 0<D) (hη : 0<η)
    (hT : Tendsto (fun v => T (y₀-v)) (𝓝[>] (0:ℝ)) (𝓝 b))
    (hzero : ∀ x ∈ Icc ℓ a, 0≤U x y₀)
    (hcont : ∀ x ∈ Icc ℓ a, ContinuousOn (U x) (Icc (y₀-D) y₀))
    (hder : ∀ x ∈ Icc ℓ a, ∀ y ∈ Ioo (y₀-D) y₀,
      HasDerivAt (U x) (-kernel (x+y)+kernel (y+T y)) y) :
    ∃ δ>0, ∀ x ∈ Icc ℓ a, ∀ v, 0<v → v<δ →
      (jump a b y₀-η)*v ≤ U x (y₀-v) := by
  have ha : 0<a+y₀ := by linarith
  have hb : 0<y₀+b := by linarith
  have hy : Tendsto (fun v : ℝ => v) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    continuous_id.continuousAt.continuousWithinAt.tendsto
  have hY : Tendsto (fun v => y₀-v) (𝓝[>] (0:ℝ)) (𝓝 y₀) := by
    have hz : Tendsto (fun _ : ℝ => y₀) (𝓝[>] (0:ℝ)) (𝓝 y₀) := tendsto_const_nhds
    simpa only [sub_zero] using hz.sub hy
  have hK1 : Tendsto (fun v => kernel (a+(y₀-v))) (𝓝[>] (0:ℝ)) (𝓝 (kernel (a+y₀))) :=
    (kernel_cont (ne_of_gt ha)).tendsto.comp (tendsto_const_nhds.add hY)
  have hK2 : Tendsto (fun v => kernel ((y₀-v)+T (y₀-v))) (𝓝[>] (0:ℝ)) (𝓝 (kernel (y₀+b))) :=
    (kernel_cont (ne_of_gt hb)).tendsto.comp (hY.add hT)
  have hlow : ∀ᶠ v in 𝓝[>] (0:ℝ),
      jump a b y₀-η < kernel (a+(y₀-v))-kernel ((y₀-v)+T (y₀-v)) := by
    apply (hK1.sub hK2).eventually
    apply Ioi_mem_nhds
    unfold jump
    rw [add_comm y₀ b]
    linarith
  obtain ⟨d,hd,hcol⟩ := Metric.mem_nhdsWithin_iff.mp hlow
  refine ⟨min (min d D) ((ℓ+y₀)/2),lt_min (lt_min hd hD) (by linarith),?_⟩
  intro x hx v hv hv'
  have hvd : v<d := lt_of_lt_of_le (lt_of_lt_of_le hv' (min_le_left _ _)) (min_le_left _ _)
  have hvD : v<D := lt_of_lt_of_le (lt_of_lt_of_le hv' (min_le_left _ _)) (min_le_right _ _)
  have hvl : v<(ℓ+y₀)/2 := lt_of_lt_of_le hv' (min_le_right _ _)
  let f := fun t => U x (y₀-t)
  let f' := fun t => kernel (x+(y₀-t))-kernel ((y₀-t)+T (y₀-t))
  have hco : ContinuousOn f (Icc 0 v) := by
    apply (hcont x hx).comp (continuous_const.sub continuous_id).continuousOn
    intro t ht
    change y₀-t ∈ Icc (y₀-D) y₀
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hdf (t : ℝ) (ht : 0<t) (htv : t≤v) : HasDerivAt f (f' t) t := by
    have hd' := hder x hx (y₀-t) ⟨by linarith,by linarith⟩
    have hd₀ : HasDerivAt (fun s : ℝ => y₀-s) (-1) t := by
      simpa using (hasDerivAt_const t y₀).sub (hasDerivAt_id t)
    convert hd'.comp t hd₀ using 1
    unfold f'
    ring
  have hband (t : ℝ) (ht : t∈Ioo 0 v) :
      jump a b y₀-η ≤ f' t ∧ f' t ≤ kernel ((ℓ+y₀)/2) := by
    have hm : t ∈ Metric.ball (0:ℝ) d ∩ Ioi 0 := by
      refine ⟨?_,ht.1⟩
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
      linarith [ht.2]
    have hlo : jump a b y₀-η < kernel (a+(y₀-t))-kernel ((y₀-t)+T (y₀-t)) := hcol hm
    have hin : (ℓ+y₀)/2 ≤ x+(y₀-t) := by linarith [hx.1,ht.2]
    have hpos : 0<x+(y₀-t) := by linarith
    have hlow' := kernel_antitone hpos (show x+(y₀-t)≤a+(y₀-t) by linarith [hx.2])
    have hup' := kernel_antitone (show 0<(ℓ+y₀)/2 by linarith) hin
    have hn : 0≤kernel ((y₀-t)+T (y₀-t)) := div_nonneg (by norm_num) (sq_nonneg _)
    dsimp [f']
    constructor <;> linarith
  have hg := interior_slope f f' 0 v (jump a b y₀-η) (kernel ((ℓ+y₀)/2))
    hv hco (fun t ht => hdf t ht.1 ht.2.le) (hdf v hv le_rfl) hband
  simp only [sub_zero,f] at hg
  exact le_trans hg (sub_le_self _ (hzero x hx))
#print axioms wrong_label_left

#print axioms wrong_label_right
end
end CoulombGap
