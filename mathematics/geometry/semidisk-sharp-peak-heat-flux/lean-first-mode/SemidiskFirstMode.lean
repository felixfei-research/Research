import SemidiskVariationalUpper

noncomputable section
namespace SemidiskModel
open Set Filter Function MeasureTheory
open scoped ContDiff Topology

def testMass (f : Point → ℝ) : ℝ := ∫ p, (f p)^2
def testQuotient (f : Point → ℝ) := (∫ p, testEnergy f p)/testMass f
def dirichletTests (R : ℝ) : Set (Point → ℝ) :=
  {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ domain R ∧ 0 < testMass f}
def firstRayleigh (R : ℝ) : ℝ := sInf (testQuotient '' dirichletTests R)

theorem mass_eq_restrict {R : ℝ} {f : Point → ℝ} (h : tsupport f ⊆ domain R) :
    testMass f = ∫ p in domain R, (f p)^2 := by
  unfold testMass
  rw [← integral_indicator (domain_measurable R)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases H : p∈domain R
  · rw [indicator_of_mem H]
  · rw [indicator_of_notMem H,image_eq_zero_of_notMem_tsupport (f:=f) (fun e => H (h e))]
    norm_num

theorem energy_eq_restrict {R : ℝ} {f : Point → ℝ} (h : tsupport f ⊆ domain R) :
    (∫ p, testEnergy f p) = ∫ p in domain R, testEnergy f p := by
  rw [← integral_indicator (domain_measurable R)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases H : p∈domain R
  · rw [indicator_of_mem H]
  · unfold testEnergy dx dy
    rw [indicator_of_notMem H,fderiv_of_notMem_tsupport ℝ (fun e => H (h e))]
    simp

theorem rayleigh_first_root {k j : ℝ} (hk : 0<k) (hj : 0<j) (hz : j1 j=0)
    (hFirst : ∀ r ∈ Ioo 0 j, 0<j1 r) : firstRayleigh (j/k) = k^2 := by
  let R := j/k
  let f := fun n => approximant k j (cutoffEps n)
  let m := ∫ p in domain R, (mode k p)^2
  have m0 : 0<m := by
    unfold m R
    rw [norm_model_exact hk hj hz]
    exact sq_pos_of_pos (normFactor_pos hk hj (j0_nonzero_at_firstRoot hj hz hFirst))
  obtain ⟨M,E,I,_⟩ := all_mode_approximation_limits hk hj hz hFirst
  have S (n : ℕ) := approximant_support hk hz (cutoffEps_pos n)
  have M' : Tendsto (fun n => testMass (f n)) atTop (𝓝 m) := by
    apply M.congr
    intro n
    exact (mass_eq_restrict (S n).2).symm
  have E' : Tendsto (fun n => ∫ p, testEnergy (f n) p) atTop (𝓝 (k^2*m)) := by
    rw [I] at E
    exact E.congr (fun n => (energy_eq_restrict (S n).2).symm)
  have MP : ∀ᶠ n in atTop, 0<testMass (f n) := M' (Ioi_mem_nhds m0)
  have S' : ∀ᶠ n in atTop, f n ∈ dirichletTests R := by
    filter_upwards [MP] with n hn
    exact ⟨approximant_smooth hk hz (cutoffEps_pos n),(S n).1,(S n).2,hn⟩
  have L (w : Point → ℝ) (hw : w ∈ dirichletTests R) : k^2 ≤ testQuotient w := by
    unfold testQuotient
    rw [le_div_iff₀ hw.2.2.2]
    exact actual_dirichlet_lower hk hFirst (hw.1.of_le (by norm_num)) hw.2.1 hw.2.2.1
  have BR : BddBelow (testQuotient '' dirichletTests R) := ⟨k^2,by
    rintro _ ⟨w,hw,rfl⟩
    exact L w hw⟩
  have NR : (testQuotient '' dirichletTests R).Nonempty := by
    obtain ⟨n,hn⟩ := S'.exists
    exact ⟨testQuotient (f n),⟨f n,hn,rfl⟩⟩
  refine le_antisymm ?_ (le_csInf NR (fun q hq => by
    obtain ⟨w,hw,rfl⟩ := hq
    exact L w hw))
  have T := E'.div M' m0.ne'
  rw [mul_div_cancel_right₀ _ m0.ne'] at T
  apply le_of_tendsto_of_tendsto tendsto_const_nhds T
  filter_upwards [S'] with n hn
  exact csInf_le BR ⟨f n,hn,rfl⟩

/-- Exact semidisk first Rayleigh eigenvalue and normalized sharp normal peak. The
eigenvalue is the infimum over actual (C_c^\infty) Cartesian Dirichlet tests. -/
theorem actual_semidisk_first_mode_attainment (R : ℝ) (hR : 0<R) :
    ∃ j > 0, j1 j=0 ∧ (∀ r∈Ioo 0 j, 0<j1 r) ∧
    let k := j/R
    firstRayleigh R = k^2 ∧
    (∀ p∈domain R, 0 < normalizedMode k j p) ∧
    (∫ p in domain R, (normalizedMode k j p)^2) = 1 ∧
    HasDerivAt (fun t => normalizedMode k j (0,t)) (k/(2*normFactor k j)) 0 ∧
    (∀ x, ∃ g : ℝ, HasDerivAt (fun t => normalizedMode k j (x,t)) g 0 ∧ |g|≤k/(2*normFactor k j)) ∧
    (∀ p : Point, radius p=R → ∃ g : ℝ,
      HasDerivAt (fun t => normalizedMode k j ((1-t/R)*p.1,(1-t/R)*p.2)) g 0 ∧
      |g|≤k/(2*normFactor k j)) ∧
    (k/(2*normFactor k j))/k^2 = 1/(Real.sqrt Real.pi*j*|j0 j|) := by
  obtain ⟨j,hj,hz,hFirst⟩ := exists_first_positive_j1_zero
  let k := j/R
  have hk : 0<k := div_pos hj hR
  have E : j/k=R := by dsimp [k]; field_simp
  have H := actual_boundary_normal_peak hk hj hz hFirst
  rw [E] at H
  refine ⟨j,hj,hz,hFirst,?_,?_,?_,H.1,H.2.1,H.2.2.1,H.2.2.2⟩
  · simpa only [E] using rayleigh_first_root hk hj hz hFirst
  · intro p hp
    have hM := normFactor_pos hk hj (j0_nonzero_at_firstRoot hj hz hFirst)
    unfold normalizedMode
    exact div_pos (mode_positive_of_firstRoot hk hFirst p (by rwa [E])) hM
  · simpa only [E] using normalized_mode_mass_one hk hj hz hFirst

#print axioms rayleigh_first_root
#print axioms actual_semidisk_first_mode_attainment

/-- The constructed classical model belongs to the Dirichlet form closure with
its actual Cartesian derivatives: explicit smooth compactly supported approximants
converge in the joint mass and gradient norm. -/
theorem actual_mode_in_dirichlet_form_closure {k j : ℝ} (hk : 0<k) (hj : 0<j)
    (hz : j1 j=0) (hFirst : ∀ r∈Ioo 0 j, 0<j1 r) :
    ∃ f : ℕ → Point → ℝ, (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n) ∧
      tsupport (f n) ⊆ domain (j/k)) ∧
      Tendsto (fun n => ∫ p in domain (j/k), (f n p - mode k p)^2 +
        (dx (f n) p - modeX k p.1 p.2)^2 + (dy (f n) p - modeY k p.1 p.2)^2) atTop (𝓝 0) := by
  let f := fun n => approximant k j (cutoffEps n)
  refine ⟨f, ?_, (all_mode_approximation_limits hk hj hz hFirst).2.2.2⟩
  intro n
  exact ⟨approximant_smooth hk hz (cutoffEps_pos n),approximant_support hk hz (cutoffEps_pos n)⟩

#print axioms actual_mode_in_dirichlet_form_closure
