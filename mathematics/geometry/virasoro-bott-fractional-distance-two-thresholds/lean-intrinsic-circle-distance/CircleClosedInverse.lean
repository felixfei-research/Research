import CircleClosedFamily

open Real Set Function
open scoped ContDiff
noncomputable section
namespace VirasoroCircleLift

theorem actual_circle_closed_leg_diffeo_lifts
    {f g : ℝ → Circle → Circle} {U V W Z : ℝ × ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (hZ : ContDiff ℝ ∞ Z)
    (hUF : ∀ t ∈ Icc 0 T, ∀ x, U (t,x) = sphereRe f (t,x))
    (hVF : ∀ t ∈ Icc 0 T, ∀ x, V (t,x) = sphereIm f (t,x))
    (hWG : ∀ t ∈ Icc 0 T, ∀ x, W (t,x) = sphereRe g (t,x))
    (hZG : ∀ t ∈ Icc 0 T, ∀ x, Z (t,x) = sphereIm g (t,x))
    (hl : ∀ t ∈ Icc 0 T, LeftInverse (g t) (f t))
    (hr : ∀ t ∈ Icc 0 T, RightInverse (g t) (f t))
    (hp : ∀ t ∈ Icc 0 T, ∀ x, 0 < extSpeed U V (t,x)) :
    ∃ a b : ℝ × ℝ → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
    ∀ t ∈ Icc 0 T,
      LeftInverse (fun x => b (t,x)) (fun x => a (t,x)) ∧
      RightInverse (fun x => b (t,x)) (fun x => a (t,x)) ∧
      (∀ x, a (t,x+turn)=a (t,x)+turn) ∧
      (∀ x, Circle.exp (a (t,x))=f t (Circle.exp x)) ∧
      (∀ x, Circle.exp (b (t,x))=g t (Circle.exp x)) ∧
      ∀ x, 0 < spacePartial a (t,x) := by
  obtain ⟨a,ha,haF,haD⟩ := actual_circle_closed_leg_angle_extension hT hU hV hUF hVF
  obtain ⟨b₀,hb,hbF,_⟩ := actual_circle_closed_leg_angle_extension hT hW hZ hWG hZG
  let c : ℝ → ℝ := fun t => a (t,b₀ (t,0))
  let b : ℝ × ℝ → ℝ := fun q => b₀ q-c q.1
  have hc : ContDiff ℝ ∞ c :=
    ha.comp (contDiff_id.prodMk (hb.comp (contDiff_id.prodMk contDiff_const)))
  refine ⟨a,b,ha,hb.sub (hc.comp contDiff_fst),?_⟩
  intro t ht
  have hM : StrictMono (fun x => a (t,x)) :=
    strictMono_of_deriv_pos (fun x => (haD t x).deriv.symm ▸ hp t ht x)
  have hdeg : ∀ x, a (t,x+turn)=a (t,x)+turn :=
    fun x => lift_degree_one (hl t ht).injective
      (ha.continuous.comp (continuous_const.prodMk continuous_id)) hM (haF t ht) x
  have hL (x : ℝ) : Circle.exp (a (t,b₀ (t,x))) = Circle.exp x := by
    rw [haF t ht,hbF t ht,hr t ht]
  have hca : Continuous (fun x => a (t,b₀ (t,x))) :=
    ha.continuous.comp (continuous_const.prodMk (hb.continuous.comp (continuous_const.prodMk continuous_id)))
  obtain ⟨k,hk⟩ := unique_angle_up_to_deck hca continuous_id hL 0
  have hcEq : c t = (k:ℝ)*turn := by simpa [c] using hk 0
  have hR (x : ℝ) : a (t,b (t,x)) = x := by
    have H := translate_lift_zsmul (a := fun y => a (t,y)) hdeg (-k) (b₀ (t,x))
    push_cast at H
    change a (t,b₀ (t,x)-c t) = x
    rw [hcEq,sub_eq_add_neg,← neg_mul]
    exact H.trans (by have HH : a (t,b₀ (t,x)) = x+(k:ℝ)*turn := hk x; rw [HH]; ring)
  refine ⟨fun x => hM.injective (hR (a (t,x))),hR,hdeg,haF t ht,?_,?_⟩
  · intro x
    apply (hl t ht).injective
    rw [← haF t ht,hR x,hr t ht]
  · intro x
    rw [← (spacePartial_hasDerivAt ha t x).deriv,(haD t x).deriv]
    exact hp t ht x

#print axioms actual_circle_closed_leg_diffeo_lifts
end VirasoroCircleLift
