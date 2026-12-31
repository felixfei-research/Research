import OseenActualInteriorDifferenceWeak
open MeasureTheory Filter Set Metric Function
noncomputable section
namespace OseenStability
open OseenRecovery
theorem compressedExterior (T γ l0 l r r0 N s:ℝ) (hs:0<s) (x:V) (hx:1≤s*radius x):
    compressedField T γ l0 l r r0 N s x=radialCartesian x := by
  unfold compressedField
  rw [cartExteriorRadial T γ l0 l r r0 N (s • x) (by rwa [radiusScale s x hs]),radialScale s x hs]

theorem compressedExteriorGrad (T γ l0 l r r0 N s:ℝ) (hs:0<s) (x:V) (hx:1<s*radius x):
    compressedGradient T γ l0 l r r0 N s x=radialGradient x := by
  have hcont:Continuous (fun y:V=>s*radius y):=continuous_const.mul OseenRecovery.radius_continuous
  have he:compressedField T γ l0 l r r0 N s=ᶠ[nhds x]radialCartesian := by
    filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds hx)] with y hy
    exact compressedExterior T γ l0 l r r0 N s hs y hy.le
  unfold compressedGradient radialGradient
  rw [he.fderiv_eq]

theorem outsideCompressedRadius (s:ℝ) (hs:0<s) (x:V) (hx:x∉innerK (s⁻¹^2)):1<s*radius x := by
  change ¬r2 x≤s⁻¹^2 at hx
  have hr:radius x^2=r2 x:=OseenRecovery.radiusSq x
  have hn:0≤radius x:=Real.sqrt_nonneg _
  have hinv:0<s⁻¹:=inv_pos.mpr hs
  have h: s⁻¹<radius x := by
    by_contra! hh
    exact hx (by rw [←hr];exact pow_le_pow_left₀ hn hh 2)
  have hh:=mul_lt_mul_of_pos_left h hs
  rwa [mul_inv_cancel₀ hs.ne'] at hh

theorem compressed_actual_zero_trace (T γ l0 l r r0 N s:ℝ)
    (hs:1<s) (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N):
    ordinaryH10 (differenceField (compressedField T γ l0 l r r0 N s) radialCartesian)
      (differenceJet (compressedGradient T γ l0 l r r0 N s) radialGradient) := by
  have hs0:0<s:=by linarith
  have hsi:s⁻¹<1:=inv_lt_one_of_one_lt₀ hs
  have hsi0:0<s⁻¹:=inv_pos.mpr hs0
  have ha':s⁻¹^2<1:=by nlinarith only [hsi,hsi0,mul_pos hsi0 (sub_pos.mpr hsi)]
  apply interior_difference_H10 (s⁻¹^2) (sq_nonneg _) ha' _ _ _ _
    (compressedH1 T γ l0 l r r0 N s hs0 hT hγ hp0 h1 h2 h3 hp1 hN) actualRadialH1
  · intro i
    exact (cartComponentMeasurable T γ l0 l r r0 N hT hγ h1 h2 h3 i).comp (by fun_prop)
  · intro i; unfold radialCartesian
    exact (measurable_pi_apply i).div OseenRecovery.radius_continuous.measurable
  · intro i j; exact gradientEntryMeasurable _ i j
  · intro i j;exact gradientEntryMeasurable _ i j
  · intro x hx
    exact compressedExterior T γ l0 l r r0 N s hs0 x (outsideCompressedRadius s hs0 x hx).le
  · intro x hx
    exact compressedExteriorGrad T γ l0 l r r0 N s hs0 x (outsideCompressedRadius s hs0 x hx)

#print axioms compressed_actual_zero_trace
end OseenStability
