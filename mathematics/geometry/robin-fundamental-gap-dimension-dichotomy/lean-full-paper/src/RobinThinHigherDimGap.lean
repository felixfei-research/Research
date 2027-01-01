import RobinThinScaledGapActual
import RobinThinSmoothPhysicalRegular
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open RobinThin RobinSmoothing
set_option maxHeartbeats 1000000
theorem thin_smooth_higher_dim_gap (k : ℕ) {D β : ℝ} (hD : 0<D) (hβ : 0<β) :
    ∃ A c : ℝ,0<A ∧ 0<c ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ hε : 0<ε, ∃ n : ℕ,
      let K:=thinSmoothScale k D ε hD hε n
      diam K.region.carrier=D ∧
      (∃ F : Point (k+3)→ℝ,K.region.carrier={z | F z<1} ∧ ContDiff ℝ ⊤ F ∧
        StrictConvex ℝ {z | F z≤1} ∧ (∀ z,F z=1→fderiv ℝ F z≠0)) ∧
      0≤robinEigenvalue K β 1-robinEigenvalue K β 0 ∧
      robinEigenvalue K β 1-robinEigenvalue K β 0≤A*Real.exp (-c/Real.sqrt ε) := by
  obtain ⟨A,c,hA,hc,H⟩:=thin_scaled_gap_actual k hD hβ
  refine ⟨A+1,c,by linarith,hc,?_⟩
  filter_upwards [H] with ε h
  obtain ⟨hε,hl,hu⟩:=h
  let K:=thinRawScale k D ε hD hε
  let M:=Real.exp (-c/Real.sqrt ε)
  have hM : 0<M:=Real.exp_pos _
  have Hlim:=
    (thin_smooth_scaled_spectrum k hD hε hβ.le 1).sub (thin_smooth_scaled_spectrum k hD hε hβ.le 0)
  have hlt : robinEigenvalue K β 1-robinEigenvalue K β 0 < (A+1)*M := by
    change robinEigenvalue K β 1-robinEigenvalue K β 0≤A*M at hu
    linarith
  obtain ⟨n,hn⟩:=(Hlim.eventually_lt_const hlt).exists
  refine ⟨hε,n,thin_smooth_scale_actual_diam k hD hε n,⟨_,thin_smooth_physical_regular k hD hε n⟩,?_,hn.le⟩
  exact sub_nonneg.mpr (robin_first_le_second _ hβ.le)
theorem higher_dim_smooth_gap_inf_zero (k : ℕ) {D β δ : ℝ} (hD : 0<D) (hβ : 0<β) (hδ : 0<δ) :
    ∃ K : CenteredRegion (k+3),diam K.region.carrier=D ∧
      (∃ F : Point (k+3)→ℝ,K.region.carrier={z | F z<1} ∧ ContDiff ℝ ⊤ F ∧
        StrictConvex ℝ {z | F z≤1} ∧ (∀ z,F z=1→fderiv ℝ F z≠0)) ∧
      0≤robinEigenvalue K β 1-robinEigenvalue K β 0 ∧
      robinEigenvalue K β 1-robinEigenvalue K β 0<δ := by
  obtain ⟨A,c,hA,hc,H⟩:=thin_smooth_higher_dim_gap k hD hβ
  have Z : Tendsto (fun ε : ℝ=>A*Real.exp (-c/Real.sqrt ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (exp_inverse_sqrt_small hc).const_mul A
  obtain ⟨ε,hε⟩:= (H.and (Z.eventually_lt_const hδ)).exists
  obtain ⟨⟨he,n,hd,hr,hg,hu⟩,h⟩:=hε
  exact ⟨_,hd,hr,hg,hu.trans_lt h⟩
#print axioms thin_smooth_higher_dim_gap
#print axioms higher_dim_smooth_gap_inf_zero
end RobinFull
