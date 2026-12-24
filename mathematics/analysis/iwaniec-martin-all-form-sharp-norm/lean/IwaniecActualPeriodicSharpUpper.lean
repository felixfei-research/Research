import IwaniecActualTorusMellinBound

/-! Complete deduction of the paper's periodic upper L^p estimate from
the original section-2 contact and angle pairings and exact zero-mean
div–curl pairing. All scalar power integrals are actual Bochner integrals. -/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace IwaniecMartin
variable {E Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Q]

theorem allowed_actual_contact (R : ℝ) (X Z : E) (hCap : ‖Z‖ ≤ R)
    (hContact : ‖Z‖<R → Z=X) : candidate R X Z := by
  rcases eq_or_lt_of_le hCap with he|hl
  · exact Or.inl he
  · have hz := hContact hl
    exact Or.inr ⟨hz, hz ▸ hCap⟩

theorem actual_zero_mean_envelope (μ : Measure Q) [IsProbabilityMeasure μ]
    (R : ℝ) (hR : 0<R) (X Y : Q→E)
    (hm : (∫ q,X q+Y q ∂μ)=0)
    (hs : Integrable (fun q=> ‖X q+Y q‖) μ)
    (hL : Integrable (fun q=>L R (X q) (Y q)) μ)
    (Z : Q→E)
    (hCap : ∀ᵐ q ∂μ,‖Z q‖≤R)
    (hContact : ∀ᵐ q ∂μ,‖Z q‖<R→Z q=X q)
    (hAngle : 0≤∫ q,⟪Z q,X q-Z q⟫ ∂μ)
    (hDC : (∫ q,⟪Z q,Y q⟫ ∂μ)=0)
    (hZY : Integrable (fun q=>⟪Z q,Y q⟫) μ)
    (hZXZ : Integrable (fun q=>⟪Z q,X q-Z q⟫) μ) :
    0≤∫ q,L R (X q) (Y q) ∂μ := by
  have hCand : ∀ᵐ q ∂μ,candidate R (X q) (Z q) := by
    filter_upwards [hCap,hContact] with q hc hd
    exact allowed_actual_contact R (X q) (Z q) hc hd
  have hU : u (0:E) (0:E)≤R := by simp [u,s,t,hR.le]
  have hD : D (0:E) (0:E)=0 := by simp [D]
  have h := literal_divcurl_envelope μ R hR.le X Y 0 0 (by simpa using hm) hs hL
    (fun _=>⟨Z,hCand,hAngle,by rwa [hD],hZY,hZXZ⟩)
  rwa [L,if_pos hU,hD] at h

theorem actual_torus_lp_root (μ : Measure Q) (p : ℝ) (hp : 2<p) (X Y : Q→E)
    (hpow : (∫ q,(s (X q) (Y q))^p ∂μ) ≤
      (p-1)^p*(∫ q,(t (X q) (Y q))^p ∂μ)) :
    (∫ q,‖X q+Y q‖^p ∂μ)^(1/p) ≤
      (p-1)*(∫ q,‖X q-Y q‖^p ∂μ)^(1/p) := by
  have hS : 0≤∫ q,(s (X q) (Y q))^p ∂μ :=
    integral_nonneg (fun q=>Real.rpow_nonneg (norm_nonneg _) _)
  have hT : 0≤∫ q,(t (X q) (Y q))^p ∂μ :=
    integral_nonneg (fun q=>Real.rpow_nonneg (norm_nonneg _) _)
  have hb : 0≤p-1 := by linarith
  have h := Real.rpow_le_rpow hS hpow (by positivity : 0≤1/p)
  rw [Real.mul_rpow (Real.rpow_nonneg hb _) hT,←Real.rpow_mul hb,show p*(1/p)=1 by field_simp,Real.rpow_one] at h
  exact h

theorem literal_periodic_upper_bound_from_contact (μ : Measure Q) [IsProbabilityMeasure μ]
    (p M : ℝ) (hp : 2<p) (hM : 0≤M) (X Y : Q→E)
    (hMean : (∫ q,X q+Y q ∂μ)=0)
    (hCap : ∀ q,u (X q) (Y q)≤M)
    (hNorm : Integrable (fun q=>‖X q+Y q‖) μ)
    (hD : Integrable (fun q=>D (X q) (Y q)) μ) (hD0 : (∫ q,D (X q) (Y q) ∂μ)=0)
    (hL : ∀ R,0<R→Integrable (fun q=>L R (X q) (Y q)) μ)
    (hMeas : AEStronglyMeasurable (fun z : ℝ×Q=>mellinKernel p z.1 (X z.2) (Y z.2))
      ((volume.restrict (Ioc 0 M)).prod μ))
    (hS : Integrable (fun q=>(s (X q) (Y q))^p) μ)
    (hT : Integrable (fun q=>(t (X q) (Y q))^p) μ)
    (hB : Integrable (fun q=>((p-1)*t (X q) (Y q)-s (X q) (Y q))*
      (s (X q) (Y q)+t (X q) (Y q))^(p-1)) μ)
    (projection : ∀ R,0<R→∃ Z : Q→E,
      (∀ᵐ q ∂μ,‖Z q‖≤R) ∧ (∀ᵐ q ∂μ,‖Z q‖<R→Z q=X q) ∧
      (0≤∫ q,⟪Z q,X q-Z q⟫ ∂μ) ∧ ((∫ q,⟪Z q,Y q⟫ ∂μ)=0) ∧
      Integrable (fun q=>⟪Z q,Y q⟫) μ ∧ Integrable (fun q=>⟪Z q,X q-Z q⟫) μ) :
    (∫ q,‖X q+Y q‖^p ∂μ)^(1/p) ≤
      (p-1)*(∫ q,‖X q-Y q‖^p ∂μ)^(1/p) := by
  have hEnv (R : ℝ) (hR : 0<R) : 0≤∫ q,L R (X q) (Y q) ∂μ := by
    obtain ⟨Z,hCapZ,hC,hA,hDZ,hI,hJ⟩ := projection R hR
    exact actual_zero_mean_envelope μ R hR X Y hMean hNorm (hL R hR) Z hCapZ hC hA hDZ hI hJ
  have hBurk := literal_mellin_burkholder_integral μ p M hp hM X Y hCap hD hD0 hL hEnv hMeas
  have hpow := literal_torus_power_inequality μ p hp X Y hBurk hS hT hB
  exact actual_torus_lp_root μ p hp X Y hpow

#print axioms IwaniecMartin.allowed_actual_contact
#print axioms IwaniecMartin.actual_zero_mean_envelope
#print axioms IwaniecMartin.actual_torus_lp_root
#print axioms IwaniecMartin.literal_periodic_upper_bound_from_contact
end IwaniecMartin
