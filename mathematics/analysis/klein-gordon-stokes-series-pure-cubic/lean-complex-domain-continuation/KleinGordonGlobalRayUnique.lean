import KleinGordonRayUniqueness

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem actual_rayState_step_unique (c : ℕ→ℂ) (p : ℂ) (hp : p.im≠0)
    (a b : ℝ) (ha : 0<a) (hab : a≤b) (hb2 : b≤2*a)
    (g f1 f2 : ℝ→Wiener) (hg : RayState c p a g) (hf1 : RayState c p b f1) (hf2 : RayState c p b f2)
    (he1 : AgreeThrough f1 g a) (he2 : AgreeThrough f2 g a)
    (L : ℝ) (hL : 1≤L) (hc : ∀ n,‖c n‖≤L^(n+1))
    (C : ℝ) (hC : 0≤C) (hK : ∀ w:ℝ,|w|≤b-a→‖rayDerivativeKernel c g w‖≤C*|w|)
    (hsmall : C*(b-a)^2*rayBound p a<1) : f1=f2 := by
  have hreg := rayHistory_continuous_away_endpoints g a hg.causal hg.continuous
  have hhist : rayHistory g a=g := by
    funext s
    by_cases hs : s≤a
    · exact (rayHistory_agree g a s hs).symm
    · rw [rayHistory,indicator_of_notMem (show s∉Iic a from hs),hg.cutoff s (lt_of_not_ge hs)]
  rw [hhist] at hreg
  obtain ⟨G,hG,huniq⟩ := actual_history_volterra_step_of_kernel_bound g hg.bounded hg.causal a b ha hab hreg p hp c L hL hc C hC hK hsmall
  obtain ⟨G1,hfG1,hG1⟩ := actual_rayState_to_volterra c p hp a b ha hab hb2 g f1 hg hf1 he1 L hL hc
  obtain ⟨G2,hfG2,hG2⟩ := actual_rayState_to_volterra c p hp a b ha hab hb2 g f2 hg hf2 he2 L hL hc
  have h1 : G1=G := huniq G1 hG1
  have h2 : G2=G := huniq G2 hG2
  funext t
  by_cases ht : t≤a
  · rw [he1 t ht,he2 t ht]
  · by_cases htb : t≤b
    · have hm : t∈Icc a b := ⟨le_of_not_ge ht,htb⟩
      rw [show f1 t=rayInverseCLM p t a ha hm.1 hp (G1 ⟨t,hm⟩) from hfG1 ⟨t,hm⟩,
          show f2 t=rayInverseCLM p t a ha hm.1 hp (G2 ⟨t,hm⟩) from hfG2 ⟨t,hm⟩,h1,h2]
    · rw [hf1.cutoff t (lt_of_not_ge htb),hf2.cutoff t (lt_of_not_ge htb)]

/-- Global uniqueness of continuations on a fixed nonreal ray after a common
positive germ segment. The fixed step is controlled by the original history,
not by bounds on unknown later solutions. -/
theorem actual_global_ray_unique (c : ℕ→ℂ) (p : ℂ) (hp : p.im≠0) (a0 : ℝ) (ha0 : 0<a0)
    (f1 f2 : ℝ→Wiener) (hc1 : Causal f1) (hc2 : Causal f2) (ho1 : RayOdd f1) (ho2 : RayOdd f2)
    (hcont1 : ContinuousOn f1 (Ici 0)) (hcont2 : ContinuousOn f2 (Ici 0))
    (he1 : ∀ t : ℝ,0≤t→∀ n:ℤ,((p*(t:ℂ))^2-((n:ℂ)^2-1))*f1 t n=rayNonlinear c f1 t n)
    (he2 : ∀ t : ℝ,0≤t→∀ n:ℤ,((p*(t:ℂ))^2-((n:ℂ)^2-1))*f2 t n=rayNonlinear c f2 t n)
    (he : AgreeThrough f1 f2 a0)
    (L : ℝ) (hL : 1≤L) (hc : ∀ n,‖c n‖≤L^(n+1)) : f1=f2 := by
  have hs1 : ∀ b : ℝ,0≤b→RayState c p b (rayHistory f1 b) := by
    intro b hb
    exact rayState_cutoff c p b hb f1 hc1 ho1 (hcont1.mono Icc_subset_Ici_self) (fun t ht=>he1 t ht.1)
  have hs2 : ∀ b : ℝ,0≤b→RayState c p b (rayHistory f2 b) := by
    intro b hb
    exact rayState_cutoff c p b hb f2 hc2 ho2 (hcont2.mono Icc_subset_Ici_self) (fun t ht=>he2 t ht.1)
  let g0 := rayHistory f1 a0
  have hg0 := hs1 a0 ha0.le
  obtain ⟨_,B,hB,hgB⟩ := hg0.bounded
  let Q := max L B
  have hQ : 1≤Q := hL.trans (le_max_left _ _)
  have hBQ : B≤Q := le_max_right _ _
  have hLQ : L≤Q := le_max_left _ _
  have hcQ : ∀ n,‖c n‖≤Q^(n+1) := fun n=>(hc n).trans (pow_le_pow_left₀ (by linarith) hLQ _)
  let C := ∑' n,rayEnvelope Q n
  have hC : 0≤C := tsum_nonneg (rayEnvelope_nonnegative Q hQ)
  let J := C*rayBound p a0
  have hR : 0≤rayBound p a0 := by unfold rayBound;positivity
  have hJ : 0≤J := mul_nonneg hC hR
  let δ := min a0 (min 1 (1/(1+J)))
  have hδ : 0<δ := by dsimp [δ];positivity
  have hδa : δ≤a0 := min_le_left _ _
  have hδ1 : δ≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδJ : δ≤1/(1+J) := (min_le_right _ _).trans (min_le_right _ _)
  let r : ℕ→ℝ := fun n=>a0+(n:ℝ)*δ
  have hr : ∀ n,a0≤r n := by intro n;dsimp [r];exact le_add_of_nonneg_right (by positivity)
  have hrs : ∀ n,r (n+1)=r n+δ := by intro n;dsimp [r];push_cast;ring
  have hAll : ∀ n,AgreeThrough f1 f2 (r n) := by
    intro n
    induction n with
    | zero => simpa [r] using he
    | succ n ih =>
      rw [hrs]
      let a := r n
      let b := a+δ
      have ha : 0<a := ha0.trans_le (hr n)
      have hab : a≤b := by dsimp [b];linarith
      have hb2 : b≤2*a := by dsimp [b];linarith [hδa,hr n]
      let g := rayHistory f1 a
      have hg : RayState c p a g := hs1 a ha.le
      have hgSeed : AgreeThrough g g0 a0 := by
        intro t ht
        exact (rayHistory_agree f1 a t (ht.trans (hr n))).symm.trans (rayHistory_agree f1 a0 t ht)
      have hK : ∀ w:ℝ,|w|≤b-a→‖rayDerivativeKernel c g w‖≤C*|w| := by
        intro w hw
        by_cases hneg : w<0
        · rw [rayDerivativeKernel_causal c g hg.causal _ hneg,norm_zero]
          positivity
        · have hw0 := le_of_not_gt hneg
          rw [abs_of_nonneg hw0] at hw ⊢
          have hwa : w≤a0 := by dsimp [b] at hw;linarith
          have hwQ : w≤Q := by dsimp [b] at hw;linarith
          rw [rayKernel_agreeThrough c g g0 a0 hg.causal hg0.causal hgSeed w hwa]
          exact (actual_ray_kernel_linear_bound g0 hg0.bounded hg0.causal c Q hQ (fun t _=>(hgB t).trans hBQ) hcQ w ⟨hw0,hwQ⟩).trans_eq (mul_comm _ _)
      have hsmall : C*(b-a)^2*rayBound p a<1 := by
        rw [show b-a=δ by dsimp [b];ring]
        calc
          _ ≤ C*δ^2*rayBound p a0 := mul_le_mul_of_nonneg_left (rayBound_antitone p a0 a ha0 (hr n)) (by positivity)
          _ = J*δ^2 := by dsimp [J];ring
          _ ≤ J*δ := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]) hJ
          _ ≤ J*(1/(1+J)) := mul_le_mul_of_nonneg_left hδJ hJ
          _ < 1 := by rw [←mul_div_assoc,mul_one];exact (div_lt_one (by linarith : 0<1+J)).2 (by linarith)
      have ha1 : AgreeThrough (rayHistory f1 b) g a := by
        intro t ht
        exact (rayHistory_agree f1 b t (ht.trans hab)).symm.trans (rayHistory_agree f1 a t ht)
      have ha2 : AgreeThrough (rayHistory f2 b) g a := by
        intro t ht
        exact (rayHistory_agree f2 b t (ht.trans hab)).symm.trans ((ih t ht).symm.trans (rayHistory_agree f1 a t ht))
      have hEq := actual_rayState_step_unique c p hp a b ha hab hb2 g (rayHistory f1 b) (rayHistory f2 b) hg (hs1 b (ha.le.trans hab)) (hs2 b (ha.le.trans hab)) ha1 ha2 L hL hc C hC hK hsmall
      intro t ht
      exact (rayHistory_agree f1 b t ht).trans ((congrFun hEq t).trans (rayHistory_agree f2 b t ht).symm)
  funext t
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-a0)/δ)
  have hx := (div_lt_iff₀ hδ).1 hn
  exact hAll n t (by dsimp [r];linarith)

end KGActual
#print axioms KGActual.actual_rayState_step_unique
#print axioms KGActual.actual_global_ray_unique
