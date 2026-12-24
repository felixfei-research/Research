import LiebActualHardyStrongGraph

/-! Remove the positive epsilon in the centered Hardy field via
Fatou on the actual configuration measure. The complete full
diagonal has measure zero. This proves square integrability of
the actual divided wave and the unregularized relative Hardy
inequality for every strong Sobolev graph. -/
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_hardy_graph_unregularized (hD:2<N*(d+1)) (F:ActualPhysicalConfigApprox N d H) :
    MemLp (fun x=>(actualPhysicalConfigRadius x)⁻¹ • F.value x) 2 ∧
    (actualHardyLambda N d)^2*(∫ x,‖(actualPhysicalConfigRadius x)⁻¹ • F.value x‖^2)≤∑ i:I,∫ x,‖F.jet i x‖^2 := by
  let a:=actualHardyLambda N d
  have ha:0<a:=actual_hardy_lambda_pos hD
  let ε (n:ℕ):ℝ:=1/((n:ℝ)+1)
  have hε n:0<ε n:=by unfold ε; positivity
  have hεT:Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let P (n:ℕ) (x:X):ℝ:=a^2*(‖F.value x‖^2/(actualPhysicalRadiusSq x+ε n))
  let Q (x:X):ℝ:=a^2*(‖F.value x‖^2/actualPhysicalRadiusSq x)
  let C:ℝ:=∑ i:I,∫ x,‖F.jet i x‖^2
  have hC:0≤C:=Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _
  have hPI n:Integrable (P n) := by
    let M:=actualHardyRegularizedWeight (N:=N) (d:=d) (ε n)
    have hM : AEStronglyMeasurable M volume := (actual_hardy_regularized_weight_measurable (N:=N) (d:=d) (ε n)).aestronglyMeasurable
    have hf:=actual_Hilbert_multiplier_memLp M F.value hM F.valueMem _ (actual_hardy_regularized_weight_bound (ε n) (hε n))
    have hI := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    simpa only [P,M,actual_hardy_regularized_weight_sq (ε n) (hε n)] using (hI.const_mul (a^2))
  have hPN n : 0≤ᶠ[ae volume] P n := Eventually.of_forall fun x=>mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (actual_hardy_denominator_pos _ (hε n) x).le)
  have hLI n: (∫⁻ x,ENNReal.ofReal (P n x))≤ENNReal.ofReal C := by
    rw [←ofReal_integral_eq_lintegral_ofReal (hPI n) (hPN n)]
    apply ENNReal.ofReal_le_ofReal
    rw [show (∫ x,P n x)=a^2*(∫ x,‖F.value x‖^2/(actualPhysicalRadiusSq x+ε n)) from integral_const_mul _ _]
    exact actual_hardy_regularized_graph_bound hD (ε n) (hε n) F
  have hN:0<N := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hD
  have hPt:∀ᵐ x:X ∂volume,Tendsto (fun n=>ENNReal.ofReal (P n x)) atTop (𝓝 (ENNReal.ofReal (Q x))) := by
    filter_upwards [actual_physical_radius_ae_nonzero (d:=d) hN] with x hx
    have hR:0<actualPhysicalRadiusSq x := by rw [actual_physical_radius_sq_eq]; exact sq_pos_of_ne_zero hx
    have hD:Tendsto (fun n=>actualPhysicalRadiusSq x+ε n) atTop (𝓝 (actualPhysicalRadiusSq x)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x:=actualPhysicalRadiusSq x)).add hεT
    have hP:Tendsto (fun n=>P n x) atTop (𝓝 (Q x)) :=
      ((tendsto_const_nhds (x:=‖F.value x‖^2)).div hD hR.ne').const_mul _
    exact (ENNReal.continuous_ofReal.tendsto (Q x)).comp hP
  have hFatou:=lintegral_liminf_le' (μ:=volume) (f:=fun n x=>ENNReal.ofReal (P n x))
    (fun n=>ENNReal.measurable_ofReal.comp_aemeasurable (hPI n).aemeasurable)
  have hLim : (∫⁻ x,ENNReal.ofReal (Q x))≤ENNReal.ofReal C := by
    have he:(∫⁻ x,liminf (fun n=>ENNReal.ofReal (P n x)) atTop)=∫⁻ x,ENNReal.ofReal (Q x) :=
      lintegral_congr_ae (hPt.mono fun x hx=>hx.liminf_eq)
    rw [he] at hFatou
    exact hFatou.trans (liminf_le_of_le (hf:=isBoundedUnder_of ⟨0,fun _=>zero_le _⟩) (fun b hb=>by
      obtain ⟨n,hn⟩:=Filter.Eventually.exists hb
      exact hn.trans (hLI n)))
  have hQm:AEStronglyMeasurable Q volume := aestronglyMeasurable_const.mul
    (((F.valueMem.aestronglyMeasurable.norm.pow 2).aemeasurable.div actual_physical_radius_sq_smooth.continuous.measurable.aemeasurable).aestronglyMeasurable)
  have hQpos:0≤ᶠ[ae volume] Q := Eventually.of_forall fun x=>mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (actual_physical_radius_sq_nonnegative x))
  have hQI:Integrable Q := ⟨hQm,(hasFiniteIntegral_iff_ofReal hQpos).mpr (lt_of_le_of_lt hLim ENNReal.ofReal_lt_top)⟩
  have hQI' : (∫ x,Q x)≤C := by
    have hh:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hLim
    rwa [←ofReal_integral_eq_lintegral_ofReal hQI hQpos,ENNReal.toReal_ofReal (integral_nonneg_of_ae hQpos),ENNReal.toReal_ofReal hC] at hh
  let L (x:X):H:=(actualPhysicalConfigRadius x)⁻¹ • F.value x
  have hLm:AEStronglyMeasurable L volume := actual_physical_radius_measurable.inv.aestronglyMeasurable.smul F.valueMem.aestronglyMeasurable
  have hEq x : Q x=a^2*‖L x‖^2 := by
    unfold Q L
    rw [actual_physical_radius_sq_eq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,div_eq_mul_inv]
    ring
  have hLI' : Integrable (fun x=>‖L x‖^2) := by
    have hh:=hQI.const_mul (a^2)⁻¹
    convert hh using 1
    funext x
    rw [hEq,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ha.ne'),one_mul]
  refine ⟨(memLp_two_iff_integrable_sq_norm hLm).mpr hLI',?_⟩
  simp_rw [hEq,integral_const_mul] at hQI'
  exact hQI'

#print axioms actual_hardy_graph_unregularized
end LiebFiniteSpinSewing
