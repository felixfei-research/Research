import NativeFockR94

/-! Uniform global Lipschitz on positive bounded radii: use exact
radius-independence outside both physical cut balls, so no bound on
the physical argument is imposed. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit

def longScaledAt (r:ℝ)(z:PhysSpace):ℝ:=r⁻¹^2*fixedRadialLong (r⁻¹•z)

theorem globally_lipschitz_long_scaled_on_radius_range (δ M:ℝ)(hδ:0<δ)(hM:δ≤M):
    ∃ B L:ℝ,0≤B ∧ 0≤L ∧
      (∀ r : ℝ, δ ≤ r → r ≤ M → ∀ z : PhysSpace, |longScaledAt r z|≤B) ∧
      ∀ r s : ℝ, δ ≤ r → δ ≤ s → r ≤ M → s ≤ M → ∀ z w : PhysSpace,
        |longScaledAt r z-longScaledAt s w|≤L*(|r-s|+‖z-w‖) := by
  have hM0:0≤M:=hδ.le.trans hM
  obtain ⟨B1,L1,hB1,hL1,hb1,hl1⟩:=actual_bounded_long_profile_lipschitz δ M M hδ hM0 hM0
  obtain ⟨B2,L2,hB2,hL2,hb2,hl2⟩:=fixed_long_unit_lipschitz
  let B:=δ⁻¹^2*B2
  let L:=max L1 (δ⁻¹^3*L2)
  have hL:0≤L:=hL1.trans (le_max_left _ _)
  have hD:0≤δ⁻¹:=inv_nonneg.mpr hδ.le
  refine ⟨B,L,by positivity,hL,?_,?_⟩
  · intro r hr hrM z
    have hr0:0<r:=hδ.trans_le hr
    unfold longScaledAt B
    rw [abs_mul,abs_of_nonneg (sq_nonneg r⁻¹)]
    exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hr0.le) (inv_anti₀ hδ hr) 2) (hb2 _) (abs_nonneg _) (sq_nonneg _)
  · intro r s hr hs hrM hsM z w
    have hr0:0<r:=hδ.trans_le hr
    have hs0:0<s:=hδ.trans_le hs
    have hRad:|longScaledAt r z-longScaledAt s z|≤L*|r-s|:=by
      by_cases hz:‖z‖≤M
      · have H:=hl1 r s hr hs hrM hsM z z hz hz
        simp only [sub_self,norm_zero,add_zero] at H
        exact H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      · have hrz:r≤‖z‖:=hrM.trans (le_of_lt (lt_of_not_ge hz))
        have hsz:s≤‖z‖:=hsM.trans (le_of_lt (lt_of_not_ge hz))
        have H:=actual_long_field_difference_exterior r s hr0 hs0 0 z (by simpa using hrz) (by simpa using hsz)
        have H' : longScaledAt r z=longScaledAt s z := by simpa [longScaledAt,scaledShortProfile] using H
        rw [H',sub_self,abs_zero]
        positivity
    have hMove:|longScaledAt s z-longScaledAt s w|≤L*‖z-w‖:=by
      unfold longScaledAt
      rw [←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg s⁻¹)]
      have H:=hl2 (s⁻¹•z) (s⁻¹•w)
      rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs0.le)] at H
      have H1:=mul_le_mul_of_nonneg_left H (sq_nonneg s⁻¹)
      have H2:=pow_le_pow_left₀ (inv_nonneg.mpr hs0.le) (inv_anti₀ hδ hs) 3
      have H3:=mul_le_mul_of_nonneg_right H2 (show 0≤L2*‖z-w‖ by positivity)
      have H4:=mul_le_mul_of_nonneg_right (le_max_right L1 (δ⁻¹^3*L2)) (norm_nonneg (z-w))
      nlinarith only [H1,H3,H4]
    refine (abs_sub_le _ (longScaledAt s z) _).trans ?_
    linarith only [hRad,hMove]

variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

def clippedRadius (δ c0 α:ℝ)(i:ι)(X:ι→PhysSpace):ℝ :=
  max δ (physicalRadius c0 α i X)

theorem clipped_radius_bounds (δ c0 α:ℝ)(hδ:0<δ)(hmax:δ≤globalRadius c0 α)(hc0:0<c0)(hα:0<α)
    (i:ι)(X:ι→PhysSpace): δ≤clippedRadius δ c0 α i X ∧ clippedRadius δ c0 α i X≤globalRadius c0 α :=
  ⟨le_max_left _ _, max_le hmax (physical_radius_bounded c0 α hc0 hα i X).2⟩

theorem clipped_radius_lipschitz (δ c0 α:ℝ)(i:ι)(X Y:ι→PhysSpace):
    |clippedRadius δ c0 α i X-clippedRadius δ c0 α i Y|≤‖X-Y‖/2 := by
  have h:=abs_max_sub_max_le_max δ (physicalRadius c0 α i X) δ (physicalRadius c0 α i Y)
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg (physicalRadius c0 α i X-physicalRadius c0 α i Y))] at h
  exact h.trans (physical_radius_lipschitz c0 α i X Y)

def clippedLongSum (δ c0 α:ℝ)(X:ι→PhysSpace)(y:PhysSpace):ℝ :=
  ∑ j, longScaledAt (clippedRadius δ c0 α j X) (y-X j)

theorem clipped_long_sum_bounded_lipschitz (δ c0 α:ℝ)(hδ:0<δ)(hmax:δ≤globalRadius c0 α)(hc0:0<c0)(hα:0<α):
    ∃ B L:ℝ,0≤B ∧ 0≤L ∧ (∀ (X:ι→PhysSpace)(y:PhysSpace),|clippedLongSum δ c0 α X y|≤B) ∧
      ∀ (X Y:ι→PhysSpace)(y w:PhysSpace),
        |clippedLongSum δ c0 α X y-clippedLongSum δ c0 α Y w|≤L*(‖X-Y‖+‖y-w‖) := by
  obtain ⟨B,L,hB,hL,hb,hl⟩:=globally_lipschitz_long_scaled_on_radius_range δ (globalRadius c0 α) hδ hmax
  let N:ℝ:=Fintype.card ι
  have hN:0≤N:=by unfold N;positivity
  refine ⟨N*B,2*N*L,by positivity,by positivity,?_,?_⟩
  · intro X y
    unfold clippedLongSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ _j:ι,B:=Finset.sum_le_sum (fun j _=>hb _ (clipped_radius_bounds δ c0 α hδ hmax hc0 hα j X).1 (clipped_radius_bounds δ c0 α hδ hmax hc0 hα j X).2 _)
      _=N*B:=by simp [N,nsmul_eq_mul]
  · intro X Y y w
    unfold clippedLongSum
    rw [←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have H(j:ι):|longScaledAt (clippedRadius δ c0 α j X) (y-X j)-longScaledAt (clippedRadius δ c0 α j Y) (w-Y j)|≤
        2*L*(‖X-Y‖+‖y-w‖):=by
      have hx:=clipped_radius_bounds δ c0 α hδ hmax hc0 hα j X
      have hy:=clipped_radius_bounds δ c0 α hδ hmax hc0 hα j Y
      have H1:=hl _ _ hx.1 hy.1 hx.2 hy.2 (y-X j) (w-Y j)
      have H2:=clipped_radius_lipschitz δ c0 α j X Y
      have H3:‖y-X j-(w-Y j)‖≤‖y-w‖+‖X-Y‖:=by
        rw [show y-X j-(w-Y j)=y-w-(X j-Y j) by abel]
        exact (norm_sub_le _ _).trans (add_le_add_left (by simpa [dist_eq_norm] using dist_le_pi_dist X Y j) _)
      have H4:=mul_le_mul_of_nonneg_left (add_le_add H2 H3) hL
      nlinarith only [H1,H4,mul_nonneg hL (norm_nonneg (X-Y)),mul_nonneg hL (norm_nonneg (y-w))]
    calc
      _≤∑ _j:ι,2*L*(‖X-Y‖+‖y-w‖):=Finset.sum_le_sum fun j _=>H j
      _=2*N*L*(‖X-Y‖+‖y-w‖):=by simp [N,nsmul_eq_mul];ring

end NeutralFrohlichFock
