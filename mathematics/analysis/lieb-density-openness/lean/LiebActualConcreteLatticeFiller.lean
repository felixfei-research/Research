import LiebActualFillerLatticeTailSupport

/-! Lemma 3's countable localized determinant vector now uses the
concrete smooth partition rather than hypothetical spatial tails or
a supplied partition gradient bound. The per-cell determinant's H¹
map and exact kinetic estimate are still explicit interfaces. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal ENat
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_scaled_lattice_eta_le_one {d : ℕ} (h : ℝ) (x : Position d) (z : Fin d→ℤ) :
    scaledLatticeEta h z x≤1 := by
  have hN := (actual_scaled_lattice_partition h x).1 z
  have hS := actual_lattice_partition_finite_mass h x {z}
  simp only [Finset.sum_singleton] at hS
  exact (sq_le_sq₀ hN zero_le_one).mp (by simpa only [one_pow] using hS)

theorem actual_scaled_lattice_cell_integrability
    {d : ℕ} (μ : Measure (Position d)) (h : ℝ) (hh : 0<h) (z : Fin d→ℤ)
    (w : Position d→ℝ) (dw : Position d→(Position d→L[ℝ]ℝ))
    (hwM : AEStronglyMeasurable w μ) (hdwM : AEStronglyMeasurable dw μ)
    (hw : Integrable (fun x=>(w x)^2) μ) (hdw : Integrable (fun x=>‖dw x‖^2) μ) :
    Integrable (fun x=>(scaledLatticeEta h z x*w x)^2) μ ∧
      Integrable (fun x=>‖scaledLatticeEta h z x • dw x+w x • fderiv ℝ (scaledLatticeEta h z) x‖^2) μ := by
  have hSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (scaledLatticeEta h z) :=
    ((actual_smooth_lattice_partition (scaledLatticeCoordinates h (0:Position d))).1 z).comp
      (scaledLatticeCoordinates h).contDiff
  have hηM : AEStronglyMeasurable (scaledLatticeEta h z) μ := hSmooth.continuous.aestronglyMeasurable
  have hDM : AEStronglyMeasurable (fderiv ℝ (scaledLatticeEta h z)) μ :=
    (hSmooth.continuous_fderiv (by norm_num)).aestronglyMeasurable
  obtain ⟨K,hK,hBound⟩ := actual_scaled_lattice_gradient_bound d
  have hD (x : Position d) : ‖fderiv ℝ (scaledLatticeEta h z) x‖^2≤K*h⁻¹^2 := by
    simpa only [Finset.sum_singleton] using hBound h hh x {z}
  have hM (x : Position d) : (scaledLatticeEta h z x*w x)^2≤(w x)^2 := by
    rw [mul_pow]
    have he : (scaledLatticeEta h z x)^2≤1 := by
      simpa only [one_pow] using (sq_le_sq₀ ((actual_scaled_lattice_partition h x).1 z) zero_le_one).mpr
        (actual_scaled_lattice_eta_le_one h x z)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (sq_nonneg (w x))
  refine ⟨?_,?_⟩
  · apply hw.mono' ((hηM.mul hwM).pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hM x
  · have hMeas : AEStronglyMeasurable (fun x=>scaledLatticeEta h z x • dw x+
        w x • fderiv ℝ (scaledLatticeEta h z) x) μ := (hηM.smul hdwM).add (hwM.smul hDM)
    apply ((hdw.const_mul 2).add (hw.const_mul (2*K*h⁻¹^2))).mono' (hMeas.norm.pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have hSum := actual_partition_gradient_finite_budget ({z}:Finset (Fin d→ℤ))
      (fun z=>scaledLatticeEta h z x) (fun z=>fderiv ℝ (scaledLatticeEta h z) x)
      (w x) (dw x) (K*h⁻¹^2) (actual_lattice_partition_finite_mass h x {z})
      (hBound h hh x {z})
    simp only [Finset.sum_singleton] at hSum
    change ‖scaledLatticeEta h z x • dw x+w x • fderiv ℝ (scaledLatticeEta h z) x‖^2≤
      2*‖dw x‖^2+(2*K*h⁻¹^2)*(w x)^2
    nlinarith only [hSum]

theorem actual_concrete_lattice_determinants_vector_continuity
    {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    (μ : Measure (Position d)) (a : ℝ) (ha : 0<a)
    (h : Option ℕ→ℝ) (hLower : ∀ p,a≤h p)
    (w : Option ℕ→Position d→ℝ) (dw : Option ℕ→Position d→(Position d→L[ℝ]ℝ))
    (D : Option ℕ→(Fin d→ℤ)→H) (C : ℝ) (hC : 0≤C)
    (hwM : ∀ p,AEStronglyMeasurable (w p) μ) (hdwM : ∀ p,AEStronglyMeasurable (dw p) μ)
    (hw : ∀ p,Integrable (fun x=>(w p x)^2) μ) (hdw : ∀ p,Integrable (fun x=>‖dw p x‖^2) μ)
    (hOrb : ∀ p i,‖D p i‖^2≤C*((∫ x,(scaledLatticeEta (h p) i x*w p x)^2 ∂μ)+
      (∫ x,‖scaledLatticeEta (h p) i x • dw p x+
        w p x • fderiv ℝ (scaledLatticeEta (h p) i) x‖^2 ∂μ)))
    (hDiffw : ∀ n,Integrable (fun x=>‖w (some n) x-w none x‖^2) μ)
    (hDiffdw : ∀ n,Integrable (fun x=>‖dw (some n) x-dw none x‖^2) μ)
    (hsw : Tendsto (fun n=>∫ x,‖w (some n) x-w none x‖^2 ∂μ) atTop (𝓝 0))
    (hsdw : Tendsto (fun n=>∫ x,‖dw (some n) x-dw none x‖^2 ∂μ) atTop (𝓝 0))
    (hD : ∀ i,Tendsto (fun n=>D (some n) i) atTop (𝓝 (D none i))) :
    (∀ p,Summable (fun i=>‖D p i‖^2)) ∧
      (∀ n,Summable (fun i=>‖D (some n) i-D none i‖^2)) ∧
      Tendsto (fun n=>∑' i,‖D (some n) i-D none i‖^2) atTop (𝓝 0) := by
  obtain ⟨K,hK,hBound⟩ := actual_scaled_lattice_gradient_bound d
  let L := K*a⁻¹^2
  have hL : 0≤L := by positivity
  have hG (p : Option ℕ) (B : Finset (Fin d→ℤ)) (x : Position d) :
      (∑ i∈B,‖fderiv ℝ (scaledLatticeEta (h p) i) x‖^2)≤L := by
    have hp : 0<h p := ha.trans_le (hLower p)
    have h1 := hBound (h p) hp x B
    have h2 : (h p)⁻¹≤a⁻¹ := (inv_le_inv₀ hp ha).mpr (hLower p)
    have h3 := (sq_le_sq₀ (inv_nonneg.mpr hp.le) (inv_nonneg.mpr ha.le)).mpr h2
    exact h1.trans (mul_le_mul_of_nonneg_left h3 hK)
  have hI (p : Option ℕ) (i) := actual_scaled_lattice_cell_integrability μ (h p)
    (ha.trans_le (hLower p)) i (w p) (dw p) (hwM p) (hdwM p) (hw p) (hdw p)
  exact actual_localized_determinants_countable_H1_continuity μ (actualLatticeTailHead d a)
    actualLatticeTailRegion actual_lattice_tail_region_measurable
    (Filter.Eventually.of_forall actual_lattice_tail_region_escape)
    (fun p=>scaledLatticeEta (h p)) (fun p i=>fderiv ℝ (scaledLatticeEta (h p) i))
    w dw D L C hL hC
    (fun p B x=>actual_lattice_partition_finite_mass (h p) x B) hG
    (fun p k i hi x hx=>actual_lattice_spatial_tail_support a (h p) ha (hLower p) k i hi x hx)
    hw hdw (fun p i=>(hI p i).1) (fun p i=>(hI p i).2) hOrb
    hDiffw hDiffdw hsw hsdw hD

#print axioms actual_scaled_lattice_eta_le_one
#print axioms actual_scaled_lattice_cell_integrability
#print axioms actual_concrete_lattice_determinants_vector_continuity
end
end LiebFiniteSpinSewing
