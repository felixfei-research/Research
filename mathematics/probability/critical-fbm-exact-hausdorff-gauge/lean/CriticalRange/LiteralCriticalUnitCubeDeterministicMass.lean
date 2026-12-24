import CriticalRange.LiteralCriticalUnitCubeRealVariance
import CriticalRange.CriticalGridCovarianceCesaroBound
import Mathlib.Analysis.Normed.Group.Bounded

/-! The literal critical Hausdorff range mass of the actual unit
parameter cube is a deterministic finite constant. Its real variance
is the same normalized double covariance sum for every lattice size.
Actually proved weak decorrelation plus the deterministic strip bound
force that variance to vanish. The real-to-ENNReal return is on the
explicit HLY finite event. Positivity and the common-event occupation
statement are separate. -/

open Set Filter Bornology Function MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators Topology

namespace CriticalRange
noncomputable section

/-- Actual zero variance on the physical unit cube, not merely a
hypothetical statistic with supplied marginal or covariance laws. -/
theorem literal_critical_unit_cube_range_mass_variance_zero
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ} (hd : 0<d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H : ℝ) (hH0 : 0<H) (hH1 : H<1) (hcrit : H*(d:ℝ)=(N:ℝ))
    (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hUpper : HLYGammaZeroExternalCoverBound P x (literalCriticalUnitCube N)) :
    Var[fun ω => (literalCriticalMassOnParameterSet x (literalCriticalUnitCube N) ω).toReal;P] = 0 := by
  cases N with
  | zero =>
      have hpos : 0<H*(d:ℝ) := mul_pos hH0 (Nat.cast_pos.mpr hd)
      rw [hcrit] at hpos
      norm_num at hpos
  | succ m =>
      let J := literalCriticalUnitCube (m+1)
      have hJ : IsCompact J := isCompact_literalCriticalUnitCube (m+1)
      let X (ω : Ω) : ℝ := (literalCriticalMassOnParameterSet x J ω).toReal
      let M := literalCriticalTranslatedBoxMass x J
      let c (u : ParameterEuclidean (m+1)) : ℝ := cov[M 0,M u;P]
      have hSmall : Tendsto c (cobounded (ParameterEuclidean (m+1))) (𝓝 0) := by
        simpa only [c,M,zero_add] using literal_critical_translated_box_mass_covariance_tendsto
          hd P x hx hcx H hH0 hH1 hcrit law J hJ hUpper 0
      obtain ⟨B,hB,hBig⟩ :=
        literal_critical_box_mass_covariance_lag_bounded hd P x hx hcx H hH0 hcrit law J hJ hUpper
      change Var[X;P]=0
      by_contra hNe
      have hPos : 0<Var[X;P] := lt_of_le_of_ne (variance_nonneg X P) (Ne.symm hNe)
      let ε : ℝ := Var[X;P]/3
      have he : 0<ε := div_pos hPos (by norm_num)
      have hEv : ∀ᶠ v in cobounded (ParameterEuclidean (m+1)), c v < ε :=
        hSmall.eventually (Iio_mem_nhds he)
      have hBad : IsBounded ({v : ParameterEuclidean (m+1) | c v < ε}ᶜ) :=
        IsCobounded.compl (show IsCobounded {v : ParameterEuclidean (m+1) | c v < ε} from hEv)
      obtain ⟨r,hr⟩ := isBounded_iff_forall_norm_le.mp hBad
      obtain ⟨R,hR⟩ := exists_nat_ge r
      have hFar (v : ParameterEuclidean (m+1)) (hv : (R:ℝ)<‖v‖) : c v ≤ ε := by
        by_cases hc : c v<ε
        · exact hc.le
        · have hb : v ∈ ({w : ParameterEuclidean (m+1) | c w < ε}ᶜ) := hc
          exact False.elim ((not_le_of_gt hv) ((hr v hb).trans hR))
      let C : ℝ := (2*(R:ℝ)+1)*B
      obtain ⟨n,hnR⟩ := exists_nat_gt (max (0:ℝ) (C/ε))
      have hnPos : 0<(n:ℝ) := (le_max_left _ _).trans_lt hnR
      have hn : 0<n := Nat.cast_pos.mp hnPos
      have hnRate : C/(n:ℝ)<ε := by
        apply (div_lt_iff₀ hnPos).mpr
        have h := (div_lt_iff₀ he).mp ((le_max_right (0:ℝ) (C/ε)).trans_lt hnR)
        simpa only [mul_comm] using h
      have hV := literal_critical_unit_cube_mass_variance_eq_grid_covariance hd P x hx hcx H
        hH0 hcrit law hUpper n hn
      have hBound := critical_grid_covariance_cesaro_upper m n hn R ε B he.le hB c hBig hFar
      have hLt : Var[X;P] ≤ ε+C/(n:ℝ) := hV.trans_le hBound
      dsimp only [ε] at hLt hnRate
      linarith only [hPos,hLt,hnRate]

/-- There exists an ordinary deterministic finite nonnegative critical
Hausdorff mass of the actual unit-cube range, with no variance premise.
The independently proved lower endpoint can separately show positivity. -/
theorem literal_critical_unit_cube_range_mass_ae_deterministic
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ} (hd : 0<d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H : ℝ) (hH0 : 0<H) (hH1 : H<1) (hcrit : H*(d:ℝ)=(N:ℝ))
    (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hUpper : HLYGammaZeroExternalCoverBound P x (literalCriticalUnitCube N)) :
    ∃ c : ℝ≥0∞, c≠∞ ∧ ∀ᵐ ω ∂P,
      literalCriticalMassOnParameterSet x (literalCriticalUnitCube N) ω = c := by
  let J := literalCriticalUnitCube N
  have hJ : IsCompact J := isCompact_literalCriticalUnitCube N
  let raw := literalCriticalMassOnParameterSet x J
  let X (ω : Ω) : ℝ := (raw ω).toReal
  have hLp : MemLp X 2 P :=
    critical_hly_cover_bound_box_mass_memLp_two hd P x hx hcx J J hJ Subset.rfl hUpper
  have hVar : (evariance X P).toReal = 0 :=
    literal_critical_unit_cube_range_mass_variance_zero hd P x hx hcx H hH0 hH1 hcrit law hUpper
  have heVar : evariance X P = 0 :=
    ((ENNReal.toReal_eq_zero_iff (evariance X P)).mp hVar).resolve_right hLp.evariance_ne_top
  have hConst : X =ᵐ[P] (fun _ => ∫ ω, X ω ∂P) :=
    (evariance_eq_zero_iff hLp.aemeasurable).mp heVar
  refine ⟨ENNReal.ofReal (∫ ω, X ω ∂P), ENNReal.ofReal_ne_top, ?_⟩
  obtain ⟨B,hB,hCover⟩ := hUpper
  have hFinite : ∀ᵐ ω ∂P, raw ω≠∞ :=
    hCover.mono fun _ h => ne_top_of_le_ne_top hB
      (literal_diameter_measure_le_hly_closed_ball_cover_budget hd _ B h)
  filter_upwards [hFinite,hConst] with ω hω hEq
  change raw ω = ENNReal.ofReal (∫ t, X t ∂P)
  calc
    _ = ENNReal.ofReal (X ω) := (ENNReal.ofReal_toReal hω).symm
    _ = _ := congrArg ENNReal.ofReal hEq

end
end CriticalRange
