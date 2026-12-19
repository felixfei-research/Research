import LLLEigenspacePhysicalForm
open MeasureTheory Filter
open scoped BigOperators Topology
namespace LLLCharge
noncomputable section

def physicalNormSq {I : Type*} [Fintype I] (L : ℝ) (f : (I → physicalSpinPoint) → ℂ) : ℝ :=
  ∫ x, ‖f x‖^2 ∂Measure.pi (fun _ : I => squareSpinMeasure L)

def physicalAlternating {I : Type*} [Fintype I] [DecidableEq I] (f : (I → physicalSpinPoint) → ℂ) : Prop :=
  ∀ (p : Equiv.Perm I) x, f (x ∘ p) = (↑((Equiv.Perm.sign p : ℤˣ) : ℤ) : ℂ)*f x

/-- The exact physical eigenspace chart is the full tensor synthesis of the
complete one-particle basis, restricted by the actual physical permutation
test. Both spin states occur in every one-particle factor. -/
def inPhysicalProjectedSector (m N : ℕ) (a L : ℝ) (f : (Fin N → physicalSpinPoint) → ℂ) : Prop :=
  f ∈ Set.range (tensorSynthesis (I:=Fin N) (thetaSpinBasis m a L)) ∧ physicalAlternating f

def physicalEnergyValues (m N : ℕ) (a L : ℝ) : Set ℝ :=
  {E | ∃ f : (Fin N → physicalSpinPoint) → ℂ, inPhysicalProjectedSector m N a L f ∧
    physicalNormSq L f = 1 ∧ E = physicalSquareFourierEnergy a L f}

def entirePhysicalGroundEnergy (m N : ℕ) (a L : ℝ) : ℝ :=
  sInf (physicalEnergyValues m N a L)

/-- Generic unitary readout on the exact chart: the normalized physical
squared norm turns permutation and equality tests into coefficient tests. -/
theorem synthesis_injective_from_actual_norm {m N : ℕ} {a L : ℝ}
    (hNorm : ∀ c : (Fin N → spinOrb m) → ℂ,
     physicalNormSq L (tensorSynthesis (thetaSpinBasis m a L) c) = ∑ u, ‖c u‖^2) :
    Function.Injective (tensorSynthesis (I:=Fin N) (thetaSpinBasis m a L)) := by
  classical
  intro c d h
  funext u
  have H := hNorm (fun u => c u-d u)
  have E : tensorSynthesis (thetaSpinBasis m a L) (fun u => c u-d u) = 0 := by
    funext x
    rw [tensorSynthesis_sub,congrFun h x,sub_self]
    rfl
  rw [E] at H
  have hzero : physicalNormSq (I:=Fin N) L 0 = 0 := by simp [physicalNormSq]
  rw [hzero] at H
  have U := Finset.single_le_sum (f := fun u => ‖c u-d u‖^2)
    (fun x _ => sq_nonneg _) (Finset.mem_univ u)
  have K : ‖c u-d u‖ = 0 := by
    rw [← H] at U
    nlinarith [norm_nonneg (c u-d u)]
  exact sub_eq_zero.mp (norm_eq_zero.mp K)

theorem physicalAlternating_iff_coefficients {m N : ℕ} {a L : ℝ}
    (hNorm : ∀ c : (Fin N → spinOrb m) → ℂ,
     physicalNormSq L (tensorSynthesis (thetaSpinBasis m a L) c) = ∑ u, ‖c u‖^2)
    (c : (Fin N → spinOrb m) → ℂ) :
    physicalAlternating (tensorSynthesis (thetaSpinBasis m a L) c) ↔ Antisymmetric c := by
  constructor
  · intro h p
    have E : tensorSynthesis (thetaSpinBasis m a L) (fun u => c (u ∘ p)) =
        tensorSynthesis (thetaSpinBasis m a L) (fun u => (↑((Equiv.Perm.sign p : ℤˣ) : ℤ) : ℂ)*c u) := by
      funext x
      rw [← tensorSynthesis_comp_perm,tensorSynthesis_smul,h p x]
    exact congrFun (synthesis_injective_from_actual_norm hNorm E)
  · exact fun h => tensorSynthesis_preserves_antisymmetry (thetaSpinBasis m a L) c h

theorem physical_energyValues_identified {m N : ℕ} {a L : ℝ}
    (hNorm : ∀ c : (Fin N → spinOrb m) → ℂ,
     physicalNormSq L (tensorSynthesis (thetaSpinBasis m a L) c) = ∑ u, ‖c u‖^2)
    (hEnergy : ∀ c : (Fin N → spinOrb m) → ℂ,
      physicalSquareFourierEnergy a L (tensorSynthesis (thetaSpinBasis m a L) c) =
        physicalPairFourierEnergy a c) :
    physicalEnergyValues m N a L = physicalPairEnergyValues m N a := by
  ext z
  constructor
  · rintro ⟨_,⟨⟨c,rfl⟩,hperm⟩,hn,hz⟩
    exact ⟨c,(physicalAlternating_iff_coefficients hNorm c).mp hperm,
      (hNorm c).symm.trans hn,hz.trans (hEnergy c)⟩
  · rintro ⟨c,hperm,hn,hz⟩
    exact ⟨_,⟨⟨c,rfl⟩,(physicalAlternating_iff_coefficients hNorm c).mpr hperm⟩,
      (hNorm c).trans hn,hz.trans (hEnergy c).symm⟩

theorem actual_entire_sector_ground_eq (m N : ℕ) {a L : ℝ}
    (hL : 1≤L) (ha : 0<a) (hdual : a*L=2*Real.pi)
    (hgrid : ((m:ℝ)+1)*a=L) (harea : ((m:ℝ)+1)*a^2=2*Real.pi)
    (hChart : squareChartRows m a L) :
    entirePhysicalGroundEnergy m N a L = physicalPairGroundEnergy m N a := by
  unfold entirePhysicalGroundEnergy physicalPairGroundEnergy
  rw [physical_energyValues_identified]
  · intro c
    exact (actual_spatial_fourier_chart hL ha hdual hgrid harea hChart c).2.2
  · intro c
    exact (actual_spatial_fourier_chart hL ha hdual hgrid harea hChart c).1

def physicalShiftedGroundForm (m N : ℕ) (a L : ℝ) : ℝ :=
    entirePhysicalGroundEnergy m N a L -
      physicalScalarCoefficient a m*(N:ℝ)^2 + classicalPairSelfCoefficient a m*(N:ℝ)

theorem actual_entire_physical_square_LLL_gap_and_linear_doping :
    ∃ κ c : ℝ, 0<κ ∧ 0<c ∧ ∀ᶠ m : ℕ in atTop, ∀ a L : ℝ,
      0<a → a≤1 → 1≤L → ((m:ℝ)+1)*a=L → ((m:ℝ)+1)*a^2=2*Real.pi →
      squareChartRows m a L →
      c ≤ entirePhysicalGroundEnergy m (m+2) a L + entirePhysicalGroundEnergy m m a L -
          2*entirePhysicalGroundEnergy m (m+1) a L ∧
      ∀ N : ℕ, N≤(m+1)*2 → 1≤|(N:ℝ)-((m:ℝ)+1)| →
        |(N:ℝ)-((m:ℝ)+1)|≤κ*((m:ℝ)+1) →
        c*|(N:ℝ)-((m:ℝ)+1)|≤physicalShiftedGroundForm m N a L := by
  obtain ⟨c₀,hc₀,H₀⟩ := actual_explicit_projected_pair_ground_gap
  obtain ⟨κ,c₁,hκ,hc₁,H₁⟩ := actual_LLL_charge_activation
  refine ⟨κ,min c₀ c₁,hκ,lt_min hc₀ hc₁,?_⟩
  filter_upwards [H₀,H₁] with m E K
  intro a L ha ha' hL hgrid harea hChart
  have hdual : a*L=2*Real.pi := by rw [← hgrid]; linear_combination harea
  have hgrid' : ((m+1:ℕ):ℝ)*a=L := by exact_mod_cast hgrid
  have harea' : ((m+1:ℕ):ℝ)*a^2=2*Real.pi := by exact_mod_cast harea
  have G (N : ℕ) := actual_entire_sector_ground_eq m N hL ha hdual hgrid harea hChart
  constructor
  · simp only [G]
    exact (min_le_left _ _).trans (E a L ha ha' hL hgrid' harea')
  · intro N hN hd hd'
    have HS : physicalShiftedGroundForm m N a L = shiftedGroundEnergy m N a := by
      unfold physicalShiftedGroundForm
      rw [G,physicalPairGroundEnergy_eq ha hN]
      unfold projectedGroundEnergy
      ring
    rw [HS]
    apply shiftedGroundEnergy_lower a _ hN
    intro ψ hψ hn
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans ?_
    have H := K a L ha ha' hL hgrid' harea' (Fin N) ψ hψ hn
    simpa using H (by simpa using hd) (by simpa using hd')

#print axioms actual_entire_sector_ground_eq
#print axioms actual_entire_physical_square_LLL_gap_and_linear_doping

end
end LLLCharge
