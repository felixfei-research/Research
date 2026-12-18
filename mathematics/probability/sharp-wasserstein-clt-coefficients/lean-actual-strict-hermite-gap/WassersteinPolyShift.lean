import WassersteinPerturbConvergence

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap

theorem polynomial_shift_Lp (T : ℕ→Plane→Plane) (hm : ∀ n, Measurable (T n))
    (B R : ℝ) (hB : 0≤B) (hR : 0≤R) {p : ℝ≥0∞} (hp : 1≤p) (hpt : p≠∞)
    (hΔ : ∀ᶠ n in atTop, ∀ z : Plane,
      |(T n z).1-z.1|≤B*scale (n+1) ∧ |(T n z).2-z.2|≤B*scale (n+1))
    (hFix : ∀ᶠ n in atTop, ∀ z : Plane, (|z.1| > R ∨ |z.2| > R) → T n z=z) :
    Tendsto (fun n => eLpNorm (polynomialVelocity ∘ T n - polynomialVelocity) p gaussian2)
      atTop (𝓝 0) := by
  let X (n : ℕ) (z : Plane) := hermiteDisplacement (T n z).1-hermiteDisplacement z.1
  let Y (n : ℕ) (z : Plane) := hermiteDisplacement (T n z).2-hermiteDisplacement z.2
  let C := hermiteA*B*(2*R+B)
  have hC : 0≤C := mul_nonneg (mul_nonneg hermiteA_nn hB) (by linarith)
  have Hm : Measurable hermiteDisplacement := by unfold hermiteDisplacement; fun_prop
  have Xm (n : ℕ) : Measurable (X n) := (Hm.comp (measurable_fst.comp (hm n))).sub (Hm.comp measurable_fst)
  have Ym (n : ℕ) : Measurable (Y n) := (Hm.comp (measurable_snd.comp (hm n))).sub (Hm.comp measurable_snd)
  have HB : ∀ᶠ n in atTop, ∀ z, |X n z|≤C*scale (n+1) ∧ |Y n z|≤C*scale (n+1) := by
    filter_upwards [hΔ,hFix] with n hΔ' hFix' z
    by_cases H : |z.1| > R ∨ |z.2| > R
    · exact ⟨by simp [X,hFix' z H,mul_nonneg hC (scale_nn _)],
        by simp [Y,hFix' z H,mul_nonneg hC (scale_nn _)]⟩
    push_neg at H
    have hscale := scale_le_one (n+1) (by omega)
    have ha := hermiteA_nn
    have aux {u w : ℝ} (hu : |u|≤R) (hw : |w-u|≤B*scale (n+1)) :
        |hermiteDisplacement w-hermiteDisplacement u| ≤ C*scale (n+1) := by
      have hs : |w-u|≤B := hw.trans (mul_le_of_le_one_right hB hscale)
      have hs' : |w+u|≤2*R+B := by
        rw [show w+u = (w-u)+(u+u) by ring]
        exact (abs_add_le _ _).trans (by linarith [abs_add_le u u])
      rw [show hermiteDisplacement w-hermiteDisplacement u = hermiteA*((w-u)*(w+u)) by
        unfold hermiteDisplacement; ring,abs_mul,abs_mul,abs_of_nonneg ha]
      calc
        _ ≤ hermiteA * ((B*scale (n+1))*(2*R+B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hw hs' (abs_nonneg _) (mul_nonneg hB (scale_nn _))) ha
        _ = _ := by dsimp [C]; ring
    exact ⟨aux H.1 (hΔ' z).1,aux H.2 (hΔ' z).2⟩
  have hN : Tendsto (fun n => C*scale (n+1)) atTop (𝓝 0) := by
    simpa using (scale_tendsto_zero.comp (tendsto_add_atTop_nat 1)).const_mul C
  have arg (F : ℕ→Plane→ℝ) (hm : ∀ n, Measurable (F n)) (H : ∀ᶠ n in atTop, ∀ z, |F n z|≤C*scale (n+1)) :
      Tendsto (fun n => eLpNorm (F n) p gaussian2) atTop (𝓝 0) := by
    refine eLpNorm_zero_of_eventually_bounded _ (lt_of_lt_of_le zero_lt_one hp).ne' hpt _ C hC
      (.of_forall hm) (H.mono fun n H z => (H z).trans (mul_le_of_le_one_right hC (scale_le_one _ (by omega)))) ?_
    intro z
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => abs_nonneg _) (H.mono fun n H => H z) hN)
  have hx := arg X Xm (HB.mono fun n H z => (H z).1)
  have hy := arg Y Ym (HB.mono fun n H z => (H z).2)
  have Hxy := hx.add hy
  rw [zero_add] at Hxy
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Hxy
    (.of_forall fun _ => zero_le _) (.of_forall fun n => ?_)
  have he : polynomialVelocity ∘ T n - polynomialVelocity = fun z => E2mk (X n z) (Y n z) := by
    funext z
    apply WithLp.ofLp_injective
    rfl
  rw [he]
  exact E2_pair_eLpNorm_le p hp (Xm n).aestronglyMeasurable (Ym n).aestronglyMeasurable

end HermiteGap
