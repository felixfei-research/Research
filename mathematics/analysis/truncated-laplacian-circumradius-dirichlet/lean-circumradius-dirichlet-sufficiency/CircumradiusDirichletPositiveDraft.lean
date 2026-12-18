import CircumradiusDirichletStabilityDraft
import CircumradiusDirichletCompactDraft

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem center_value_uniformly_positive {Ω : Set E} (hΩ : IsOpen Ω)
    {c : E} (hc : c∈Ω) (R : ℝ) (hR : 0≤R) (hB : ∀ x∈Ω,‖x-c‖≤R)
    (D : ℕ→Set E) (U : ℕ→E→ℝ)
    (hDΩ : ∀ n,D n⊆Ω)
    (hAll : ∀ K : Set E, IsCompact K → K⊆Ω → ∀ᶠ n in atTop,K⊆D n)
    (hMax : ∀ n,∃ x∈D n,U n x=1) (hU : ∀ n x,0≤U n x)
    (hC : ∀ n,ConcaveOn ℝ (D n) (U n)) :
    ∃ m : ℝ, 0<m ∧ ∀ᶠ n in atTop,m≤U n c := by
  obtain ⟨r0,hr0,hr0Sub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hc)
  let r := r0/2
  have hr : 0<r := half_pos hr0
  let a := r/(R+1)
  have ha : 0<a := div_pos hr (by linarith)
  let m := a/(1+a)
  have hm : 0<m := div_pos ha (by linarith)
  have hm1 : 0<1-m := by
    dsimp [m]
    have h := (div_lt_one (by linarith : 0<1+a)).mpr (show a<1+a by linarith)
    linarith
  refine ⟨m,hm,?_⟩
  have hrΩ : closedBall c r⊆Ω := (closedBall_subset_ball (by dsimp [r]; linarith)).trans hr0Sub
  filter_upwards [hAll (closedBall c r) (isCompact_closedBall c r) hrΩ] with n hn
  obtain ⟨z,hz,hz1⟩ := hMax n
  let y := c-a • (z-c)
  have hyB : y∈closedBall c r := by
    rw [mem_closedBall,dist_eq_norm]
    change ‖(c-a • (z-c))-c‖≤r
    rw [show c-a • (z-c)-c=-(a • (z-c)) by abel,norm_neg,norm_smul,Real.norm_of_nonneg ha.le]
    have h := mul_le_mul_of_nonneg_left (hB z (hDΩ n hz)) ha.le
    exact h.trans (by dsimp [a]; rw [div_mul_eq_mul_div]; exact (div_le_iff₀ (by linarith)).mpr (by linarith))
  have hy : y∈D n := hn hyB
  have heq : m • z+(1-m) • y=c := by
    unfold y
    have he : m-(1-m)*a=0 := by unfold m; field_simp; ring
    calc
      _ = (m+(1-m)) • c + (m-(1-m)*a) • (z-c) := by module
      _ = _ := by rw [he,zero_smul,add_zero,add_sub_cancel,one_smul]
  have hh := (hC n).2 hz hy hm.le hm1.le (show m+(1-m)=1 by ring)
  rw [heq,hz1,smul_eq_mul,mul_one,smul_eq_mul] at hh
  linarith [mul_nonneg hm1.le (hU n y)]

theorem concavity_survives_exhaustion {ι : Type*} (L : Filter ι) [L.NeBot]
    (Ω : Set E) (hΩ : Convex ℝ Ω) (D : ι→Set E) (U : ι→E→ℝ) (u : E→ℝ)
    (hC : ∀ i,ConcaveOn ℝ (D i) (U i))
    (hlim : ∀ x∈Ω,Tendsto (fun i=>U i x) L (𝓝 (u x)))
    (hD : ∀ x∈Ω,∀ᶠ i in L,x∈D i) :
    ConcaveOn ℝ Ω u := by
  refine ⟨hΩ,?_⟩
  intro x hx y hy a b ha hb hab
  have hz := hΩ hx hy ha hb hab
  have hl := ((hlim x hx).const_mul a).add ((hlim y hy).const_mul b)
  apply le_of_tendsto_of_tendsto hl (hlim _ hz)
  filter_upwards [hD x hx,hD y hy] with i hi hj
  exact (hC i).2 hi hj ha hb hab

set_option maxHeartbeats 1100000 in
theorem positive_at_all_interior_of_positive_at_one {Ω : Set E} (hΩ : IsOpen Ω)
    (u : E→ℝ) (hC : ConcaveOn ℝ Ω u) (hU : ∀ x∈Ω,0≤u x)
    {c : E} (hc : c∈Ω) (hUc : 0<u c) : ∀ x∈Ω,0<u x := by
  intro x hx
  by_cases hxe : x=c
  · simpa [hxe] using hUc
  obtain ⟨r,hr,hrSub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
  let a := r/(2*‖x-c‖)
  have ha : 0<a := div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hxe)))
  let m := a/(1+a)
  have hm : 0<m := div_pos ha (by linarith)
  have hm1 : 0<1-m := sub_pos.mpr ((div_lt_one (by linarith : 0<1+a)).mpr (by linarith))
  let y := x+a • (x-c)
  have hyB : y∈ball x r := by
    rw [mem_ball,dist_eq_norm]
    change ‖x+a • (x-c)-x‖<r
    rw [show x+a • (x-c)-x=a • (x-c) by abel,norm_smul,Real.norm_of_nonneg ha.le]
    have hh : a*‖x-c‖=r/2 := by
      unfold a
      field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxe)]
    rw [hh]
    linarith
  have hy := hrSub hyB
  have heq : m • c+(1-m) • y=x := by
    unfold y
    have he : (1-m)*a-m=0 := by unfold m; field_simp; ring
    calc
      _ = (m+(1-m)) • x + ((1-m)*a-m) • (x-c) := by module
      _ = _ := by rw [he,zero_smul,add_zero,add_sub_cancel,one_smul]
  have hh := hC.2 hc hy hm.le hm1.le (show m+(1-m)=1 by ring)
  rw [heq,smul_eq_mul,smul_eq_mul] at hh
  exact (add_pos_of_pos_of_nonneg (mul_pos hm hUc) (mul_nonneg hm1.le (hU y hy))).trans_le hh

#print axioms center_value_uniformly_positive
#print axioms positive_at_all_interior_of_positive_at_one
end
end Circumradius
