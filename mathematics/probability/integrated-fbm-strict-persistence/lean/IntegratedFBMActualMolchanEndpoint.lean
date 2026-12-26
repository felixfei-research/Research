import IntegratedFBMActualSpectralComparison
namespace IntegratedFBM
noncomputable section
open Filter
open scoped Topology

def HasUnitWallRate (Q:ℝ→ℝ→ℝ→ℝ) (α H θ:ℝ):Prop :=
  Tendsto (fun T=> -Real.log (Q α H T)/Real.log T) atTop (𝓝 θ)

/-- Named external classical Molchan identity for the actual fractionally
integrated fBM family with κ=α+H−1, and true density normalization c(α,H).
No comparison between different parameters is an input. -/
structure MolchanRateInput (P:(ℝ→ℝ)→ℝ→ℝ) (Q:ℝ→ℝ→ℝ→ℝ)
    (c:ℝ→ℝ→ℝ) : Prop where
  coefficient_pos : ∀ α H,0<H→H<1→0<α+H-1→0<c α H
  rate_identity : ∀ α H θ,0<H→H<1→0<α+H-1→
    HasStationaryRate P (actualLampertiDensity H (α+H-1) (c α H)) θ →
    HasUnitWallRate Q α H θ

theorem actual_fractional_integration_strict_monotonicity_relative
    {P:(ℝ→ℝ)→ℝ→ℝ} {Q:ℝ→ℝ→ℝ→ℝ} {c:ℝ→ℝ→ℝ}
    (G:GaussianPersistenceInput P) (St:ActualStirlingTails) (M:MolchanRateInput P Q c)
    {H α₁ α₂:ℝ} (hH:0<H) (hH':H<1) (hα:1-H<α₁) (hstrict:α₁<α₂) :
    ∃ θ₁ θ₂:ℝ, 0<θ₂ ∧ θ₂<θ₁ ∧
      HasUnitWallRate Q α₁ H θ₁ ∧ HasUnitWallRate Q α₂ H θ₂ := by
  have hk₁:0<α₁+H-1:=by linarith
  have hk₂:0<α₂+H-1:=by linarith
  have hk:α₁+H-1<α₂+H-1:=by linarith
  obtain ⟨θ₁,θ₂,s,hθ₂,_,hstrict',_,R₁,R₂⟩ :=
    actual_strict_lamperti_rates_relative_ffm G St hH hH' hH hH' (Or.inl rfl)
      hk₁ hk (M.coefficient_pos α₁ H hH hH' hk₁) (M.coefficient_pos α₂ H hH hH' hk₂)
  exact ⟨θ₁,θ₂,hθ₂,hstrict',M.rate_identity α₁ H θ₁ hH hH' hk₁ R₁,
    M.rate_identity α₂ H θ₂ hH hH' hk₂ R₂⟩

theorem actual_integrated_complementary_strict_wall_relative
    {P:(ℝ→ℝ)→ℝ→ℝ} {Q:ℝ→ℝ→ℝ→ℝ} {c:ℝ→ℝ→ℝ}
    (G:GaussianPersistenceInput P) (St:ActualStirlingTails) (M:MolchanRateInput P Q c)
    {H:ℝ} (hH:0<H) (hH':H<1/2) :
    ∃ θ₁ θ₂:ℝ, 0<θ₂ ∧ θ₂<θ₁ ∧
      HasUnitWallRate Q 2 H θ₁ ∧ HasUnitWallRate Q 2 (1-H) θ₂ := by
  have h₁:H<1:=by linarith
  have h₂:0<1-H:=by linarith
  have h₂':1-H<1:=by linarith
  have hk₁:0<(2:ℝ)+H-1:=by linarith
  have hk₂:0<(2:ℝ)+(1-H)-1:=by linarith
  have hk:(2:ℝ)+H-1<2+(1-H)-1:=by linarith
  obtain ⟨θ₁,θ₂,s,hθ₂,_,hs,_,R₁,R₂⟩ :=
    actual_strict_lamperti_rates_relative_ffm G St hH h₁ h₂ h₂' (Or.inr rfl)
      hk₁ hk (M.coefficient_pos 2 H hH h₁ hk₁) (M.coefficient_pos 2 (1-H) h₂ h₂' hk₂)
  exact ⟨θ₁,θ₂,hθ₂,hs,M.rate_identity 2 H θ₁ hH h₁ hk₁ R₁,
    M.rate_identity 2 (1-H) θ₂ h₂ h₂' hk₂ R₂⟩

/-- The actual conjectured symmetric exponent formula cannot coexist
with the certified strict rate comparison at any H in (0,1/2). -/
theorem actual_disproof_symmetric_molchan_khokhlov_relative
    {P:(ℝ→ℝ)→ℝ→ℝ} {Q:ℝ→ℝ→ℝ→ℝ} {c:ℝ→ℝ→ℝ}
    (G:GaussianPersistenceInput P) (St:ActualStirlingTails) (M:MolchanRateInput P Q c)
    {H:ℝ} (hH:0<H) (hH':H<1/2) :
    ¬ (HasUnitWallRate Q 2 H (H*(1-H)) ∧ HasUnitWallRate Q 2 (1-H) ((1-H)*(1-(1-H)))) := by
  obtain ⟨θ₁,θ₂,_,h,R₁,R₂⟩:=actual_integrated_complementary_strict_wall_relative G St M hH hH'
  rintro ⟨A,B⟩
  have E₁:=tendsto_nhds_unique R₁ A
  have E₂:=tendsto_nhds_unique R₂ B
  have E:H*(1-H)=(1-H)*(1-(1-H)):=by ring
  linarith

end
end IntegratedFBM
#print axioms IntegratedFBM.actual_fractional_integration_strict_monotonicity_relative
#print axioms IntegratedFBM.actual_integrated_complementary_strict_wall_relative
#print axioms IntegratedFBM.actual_disproof_symmetric_molchan_khokhlov_relative
