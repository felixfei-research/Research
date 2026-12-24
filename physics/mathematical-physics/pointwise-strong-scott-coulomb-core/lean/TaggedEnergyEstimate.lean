import RepulsionLimit

open Set Filter MeasureTheory
open scoped BigOperators Topology InnerProductSpace

namespace ScottTagged

noncomputable section

variable {ι : Type*} [Fintype ι]

def repulsionLap (s τ : ℝ) (c : ι→Point) (x : Point) : ℝ :=
  ∑ j, ∑ i, ddPotential s τ (c j) x i

theorem repulsionLap_nonpos {s τ : ℝ} (hs : 0≤s) (hτ : 0<τ)
    (c : ι→Point) (x : Point) :
    repulsionLap s τ c x≤0 :=
  Finset.sum_nonpos (fun j _=>smoothed_superharmonic hs hτ (c j) x)

theorem repulsion_nonneg {s τ : ℝ} (hs : 0≤s) (hτ : 0<τ)
    (c : ι→Point) (x : Point) : 0≤repulsion s τ c x := by
  unfold repulsion potential
  exact Finset.sum_nonneg fun j _=>div_nonneg hs (radius_pos hτ (c j) x).le

/-- The two terms of the physical smoothed integration-by-parts
identity are individually nonnegative, for an arbitrary number of centers. -/
theorem smoothed_pairing_integral_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {s τ : ℝ} (hs : 0≤s) (hτ : 0<τ)
    (x : Ω→Point) (c : Ω→ι→Point) (g grad : Ω→ℝ)
    (hg : ∀ ω,0≤g ω) (hgrad : ∀ ω,0≤grad ω)
    (hi1 : Integrable (fun ω=>repulsion s τ (c ω) (x ω)*grad ω) μ)
    (hi2 : Integrable (fun ω=>repulsionLap s τ (c ω) (x ω)*g ω) μ) :
    0≤(∫ ω,repulsion s τ (c ω) (x ω)*grad ω ∂μ)-
      (1/2)*(∫ ω,repulsionLap s τ (c ω) (x ω)*g ω ∂μ) := by
  have h1 : 0≤∫ ω,repulsion s τ (c ω) (x ω)*grad ω ∂μ :=
    integral_nonneg fun ω=>mul_nonneg (repulsion_nonneg hs hτ _ _) (hgrad ω)
  have h2 : (∫ ω,repulsionLap s τ (c ω) (x ω)*g ω ∂μ)≤0 :=
    integral_nonpos fun ω=>mul_nonpos_of_nonpos_of_nonneg (repulsionLap_nonpos hs hτ _ _) (hg ω)
  linarith only [h1,h2]

/-- Caccioppoli absorption in the sZ-bounded case. The term from source
Hardy is 2*C*T*sqrt(M), and A and W are only used by positivity. -/
theorem caccioppoli_absorb {M T K C A W V : ℝ}
    (hM : 0≤M) (hT : 0≤T) (hK : 0≤K) (hC : 0≤C)
    (hA : 0≤A) (hW : 0≤W)
    (henergy : T^2+A+W≤K*M+V)
    (hHardy : V≤2*C*T*Real.sqrt M) :
    T^2≤(2*K+4*C^2)*M := by
  have h := sq_nonneg (T-2*C*Real.sqrt M)
  have hroot := Real.sq_sqrt hM
  have hp : 4*C^2*(Real.sqrt M)^2=4*C^2*M := by rw [hroot]
  nlinarith only [henergy,hHardy,h,hp,hA,hW]

theorem caccioppoli_bounded {M T K C A W V : ℝ}
    (hA : 0≤A) (hW : 0≤W)
    (henergy : T^2+A+W≤K*M+V) (hbounded : V≤C*M) :
    T^2≤(K+C)*M := by nlinarith only [henergy,hbounded,hA,hW]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Transfer the exact integrated L² difference convergence to a norm
convergence in the physical Hilbert space once its norm identification
is supplied. -/
theorem norm_convergence_from_square (F : ℕ→H) (u : H)
    (h : Tendsto (fun n=>‖F n-u‖^2) atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 u) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h (ε^2) (sq_pos_of_pos hε)
  refine ⟨N,fun n hn=>?_⟩
  have hsq := hN n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)] at hsq
  rw [dist_eq_norm]
  by_contra! hbad
  have hh := pow_le_pow_left₀ hε.le hbad 2
  exact (not_le_of_gt hsq) hh

/-- A nonnegative real pairing of the smoothed vector with the fixed
tag Laplacian survives the strong L² limit. -/
theorem pairing_nonneg_of_strong_limit (F : ℕ→H) (u T : H)
    (h : Tendsto F atTop (𝓝 u)) (hpos : ∀ n,0≤⟪F n,T⟫_ℝ) :
    0≤⟪u,T⟫_ℝ := by
  have hc : Continuous (fun z : H => ⟪z,T⟫_ℝ) := by fun_prop
  have hh := hc.continuousAt.tendsto.comp h
  exact ge_of_tendsto hh (Eventually.of_forall hpos)

/-- Actual Hilbert norm estimate obtained by testing the tagged equation
against T=−Δ_x G. Only the nonnegative A and W pairings are used. -/
theorem tagged_laplacian_estimate (T AG WG F : H)
    (heq : T+AG+WG=F) (hA : 0≤⟪AG,T⟫_ℝ) (hW : 0≤⟪WG,T⟫_ℝ) :
    ‖T‖≤‖F‖ := by
  have hi := congrArg (fun z : H=>⟪z,T⟫_ℝ) heq
  change ⟪T+AG+WG,T⟫_ℝ = ⟪F,T⟫_ℝ at hi
  rw [inner_add_left,inner_add_left,real_inner_self_eq_norm_sq] at hi
  have hcs : ⟪F,T⟫_ℝ≤‖F‖*‖T‖ := real_inner_le_norm _ _
  by_contra! hbad
  have hp := mul_pos (sub_pos.mpr hbad) (show 0<‖T‖ by linarith [norm_nonneg F])
  nlinarith only [hi,hA,hW,hcs,hp]

end
end ScottTagged
