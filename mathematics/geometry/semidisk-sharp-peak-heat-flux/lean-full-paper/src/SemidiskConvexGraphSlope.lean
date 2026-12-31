import SemidiskActualFlatLimit
import SteklovActualDiameterNormalization
import SteklovGraphLengthBounds
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov
open scoped NNReal Topology
namespace SemidiskPhysical

theorem ordered_concave_secants {f:ℝ→ℝ} {S:Set ℝ}
    (hf:ConcaveOn ℝ S f) {a b x y:ℝ}
    (ha:a∈S) (hy:y∈S) (hab:a<b) (hbx:b≤x) (hxy:x<y) :
    collarSecant f x y≤collarSecant f a b := by
  rcases hbx.eq_or_lt with h|h
  · subst x
    exact hf.slope_anti_adjacent ha hy hab hxy
  · have hx:x∈S:=hf.1.ordConnected.out ha hy ⟨(hab.trans h).le,hxy.le⟩
    exact (hf.slope_anti_adjacent (hf.1.ordConnected.out ha hy ⟨hab.le,(h.trans hxy).le⟩)
      hy h hxy).trans (hf.slope_anti_adjacent ha hx hab h)

theorem concave_deriv_uniform_secants {f:ℝ→ℝ} (hf:ConcaveOn ℝ (Icc (0:ℝ) 1) f)
    {t m:ℝ} (ht:t∈Ioo (0:ℝ) 1) (hd:HasDerivAt f m t) {η:ℝ} (hη:0<η) :
    ∃ δ>0, Icc (t-δ) (t+δ)⊆Ioo (0:ℝ) 1 ∧
      ∀ x∈Icc (t-δ) (t+δ),∀ y∈Icc (t-δ) (t+δ),x<y →
        |collarSecant f x y-m|≤η := by
  obtain ⟨d,hd0,hApprox⟩:=Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hd) (η/8) (by positivity)
  let h:=min d (min t (1-t))/2
  have hh:0<h:=div_pos (lt_min hd0 (lt_min ht.1 (sub_pos.mpr ht.2))) (by norm_num)
  have hhd:h<d:=by dsimp [h];linarith [min_le_left d (min t (1-t))]
  have hht:h<t:=by dsimp [h];linarith [(min_le_right d (min t (1-t))).trans (min_le_left t (1-t)),ht.1]
  have hh1:h<1-t:=by dsimp [h];linarith [(min_le_right d (min t (1-t))).trans (min_le_right t (1-t)),ht.2]
  have hE (u:ℝ) (hu:u≠t) (hU:|u-t|<d) : |f u-f t-m*(u-t)|≤(η/8)*|u-t| := by
    have H:=hApprox (show u∈({t}:Set ℝ)ᶜ from by simpa using hu) (by simpa [Real.dist_eq] using hU)
    rw [Real.dist_eq,slope_def_field] at H
    have He : (f u-f t)/(u-t)-m=(f u-f t-m*(u-t))/(u-t) := by field_simp [sub_ne_zero.mpr hu]
    rw [He,abs_div] at H
    exact (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hu))).mp H |>.le
  let δ:=h/4
  have hδ:0<δ:=by dsimp [δ];positivity
  have hleft : |collarSecant f (t-h) (t-h/2)-m|≤η := by
    have H1:=hE (t-h) (by linarith) (by rw [show t-h-t= -h by ring,abs_neg,abs_of_pos hh];exact hhd)
    have H2:=hE (t-h/2) (by linarith) (by rw [show t-h/2-t= -(h/2) by ring,abs_neg,abs_of_pos (by positivity : 0<h/2)];linarith)
    rw [show t-h-t= -h by ring,abs_neg,abs_of_pos hh] at H1
    rw [show t-h/2-t= -(h/2) by ring,abs_neg,abs_of_pos (by positivity : 0<h/2)] at H2
    unfold collarSecant
    rw [show t-h/2-(t-h)=h/2 by ring]
    have E:(f (t-h/2)-f (t-h))/(h/2)-m=(f (t-h/2)-f (t-h)-m*(h/2))/(h/2):=by field_simp [hh.ne']
    rw [E,abs_div,abs_of_pos (by positivity : 0<h/2)]
    apply (div_le_iff₀ (by positivity : 0<h/2)).2
    have H:=abs_sub_le (f (t-h/2)-f t-m*(-(h/2))) 0 (f (t-h)-f t-m*(-h))
    simp only [sub_zero,zero_sub,abs_neg] at H
    have he:f (t-h/2)-f (t-h)-m*(h/2)=
      (f (t-h/2)-f t-m*(-(h/2)))-(f (t-h)-f t-m*(-h)):=by ring
    rw [he]
    exact H.trans (by nlinarith only [H1,H2,mul_nonneg hη.le hh.le])
  have hright : |collarSecant f (t+h/2) (t+h)-m|≤η := by
    have H1:=hE (t+h) (by linarith) (by rw [show t+h-t=h by ring,abs_of_pos hh];exact hhd)
    have H2:=hE (t+h/2) (by linarith) (by rw [show t+h/2-t=h/2 by ring,abs_of_pos (by positivity : 0<h/2)];linarith)
    rw [show t+h-t=h by ring,abs_of_pos hh] at H1
    rw [show t+h/2-t=h/2 by ring,abs_of_pos (by positivity : 0<h/2)] at H2
    unfold collarSecant
    rw [show t+h-(t+h/2)=h/2 by ring]
    have E:(f (t+h)-f (t+h/2))/(h/2)-m=(f (t+h)-f (t+h/2)-m*(h/2))/(h/2):=by field_simp [hh.ne']
    rw [E,abs_div,abs_of_pos (by positivity : 0<h/2)]
    apply (div_le_iff₀ (by positivity : 0<h/2)).2
    have H:=abs_sub_le (f (t+h)-f t-m*h) 0 (f (t+h/2)-f t-m*(h/2))
    simp only [sub_zero,zero_sub,abs_neg] at H
    have he:f (t+h)-f (t+h/2)-m*(h/2)=
      (f (t+h)-f t-m*h)-(f (t+h/2)-f t-m*(h/2)):=by ring
    rw [he]
    exact H.trans (by nlinarith only [H1,H2,mul_nonneg hη.le hh.le])
  have hsub:Icc (t-δ) (t+δ)⊆Ioo (0:ℝ) 1:=by
    intro x hx
    dsimp [δ] at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine ⟨δ,hδ,hsub,fun x hx y hy hxy=>?_⟩
  have hy':y∈Icc (0:ℝ) 1:=Ioo_subset_Icc_self (hsub hy)
  have hx':x∈Icc (0:ℝ) 1:=Ioo_subset_Icc_self (hsub hx)
  have hL:=ordered_concave_secants hf (a:=t-h) (b:=t-h/2) (x:=x) (y:=y)
    (by constructor <;> linarith [ht.1,ht.2]) hy' (by linarith) (by dsimp [δ] at hx;linarith [hx.1]) hxy
  have hR:=ordered_concave_secants hf (a:=x) (b:=y) (x:=t+h/2) (y:=t+h)
    hx' (by constructor <;> linarith [ht.1,ht.2]) hxy (by dsimp [δ] at hy;linarith [hy.2]) (by linarith)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hright).1],by linarith [(abs_le.mp hleft).2]⟩

#print axioms ordered_concave_secants
#print axioms concave_deriv_uniform_secants
end SemidiskPhysical
