import RobinLocalizedCore
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1100000
theorem concave_bounded_interval_trim {f : ℝ→ℝ} {a b C δ : ℝ}
    (hab : a<b) (hδ : 0<δ) (hC : 0≤C)
    (hf : ConcaveOn ℝ (Icc a b) f)
    (hB : ∀ t∈Icc a b,0≤f t ∧ f t≤C) :
    LipschitzOnWith (C/δ).toNNReal f (Icc (a+δ) (b-δ)) := by
  let L:=b-a
  have hL:0<L:=sub_pos.mpr hab
  let g (x:ℝ):=f (a+L*x)
  have hX (x:ℝ) (hx:x∈Icc (0:ℝ) 1) : a+L*x∈Icc a b:=by constructor <;> nlinarith [mul_nonneg hL.le hx.1,mul_nonneg hL.le (sub_nonneg.mpr hx.2)]
  have hg : ConcaveOn ℝ (Icc (0:ℝ) 1) g := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy s t hs ht hst
    have H:=hf.2 (hX x hx) (hX y hy) hs ht hst
    simp only [smul_eq_mul] at H ⊢
    unfold g
    have he : a+L*(s*x+t*y)=s*(a+L*x)+t*(a+L*y):=by nlinarith [congrArg (fun z=>a*z) hst]
    rwa [he]
  have H:=nonnegative_concave_lipschitz_trim hg hC (fun x hx=>hB _ (hX x hx)) (div_pos hδ hL)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hXY (t:ℝ) (ht:t∈Icc (a+δ) (b-δ)): (t-a)/L∈Icc (δ/L) (1-δ/L):=by
    constructor
    · exact (div_le_div_iff_of_pos_right hL).mpr (by linarith [ht.1])
    · rw [show 1-δ/L=(L-δ)/L by field_simp [hL.ne']]
      exact (div_le_div_iff_of_pos_right hL).mpr (by dsimp [L];linarith [ht.2])
  have HH:=H.dist_le_mul _ (hXY x hx) _ (hXY y hy)
  rw [Real.coe_toNNReal _ (div_nonneg hC (div_pos hδ hL).le),Real.dist_eq,Real.dist_eq] at HH
  have hG (t:ℝ):g ((t-a)/L)=f t:=by unfold g;congr 1;field_simp [hL.ne'];ring
  rw [hG,hG,←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hL] at HH
  rw [Real.coe_toNNReal _ (div_nonneg hC hδ.le),Real.dist_eq,Real.dist_eq]
  convert HH using 1
  field_simp [hL.ne',hδ.ne']
theorem convex_bounded_interval_trim {f : ℝ→ℝ} {a b C δ : ℝ}
    (hab : a<b) (hδ : 0<δ) (hC : 0≤C)
    (hf : ConvexOn ℝ (Icc a b) f)
    (hB : ∀ t∈Icc a b,0≤f t ∧ f t≤C) :
    LipschitzOnWith (C/δ).toNNReal f (Icc (a+δ) (b-δ)) := by
  let g (x:ℝ):=C-f x
  have hg : ConcaveOn ℝ (Icc a b) g := by
    refine ⟨hf.1,?_⟩
    intro x hx y hy s t hs ht hst
    have H:=hf.2 hx hy hs ht hst
    simp only [smul_eq_mul] at H ⊢
    unfold g
    nlinarith [congrArg (fun z=>C*z) hst]
  have H:=concave_bounded_interval_trim hab hδ hC hg (fun t ht=>⟨sub_nonneg.mpr (hB t ht).2,by linarith [(hB t ht).1]⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have HH:=H.dist_le_mul x hx y hy
  rw [Real.dist_eq,Real.dist_eq] at HH ⊢
  unfold g at HH
  rw [show C-f x-(C-f y)=f y-f x by ring,abs_sub_comm] at HH
  exact HH
#print axioms concave_bounded_interval_trim
#print axioms convex_bounded_interval_trim
end RobinFull
