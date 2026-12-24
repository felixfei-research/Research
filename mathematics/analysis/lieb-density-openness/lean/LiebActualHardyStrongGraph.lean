import LiebActualHardyCompactBound

/-! The compact Hardy estimates pass to arbitrary actual strong
Cartesian Sobolev graphs by the bounded regularized square-root
multiplier and continuity of each physical L² norm. -/
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_Hilbert_squared_mass_strong {Y:Type*} [MeasurableSpace Y] (μ:Measure Y)
    (f:ℕ→Y→H) (g:Y→H) (hf:∀ n,MemLp (f n) 2 μ) (hg:MemLp g 2 μ)
    (h:Tendsto (fun n=>∫ x,‖f n x-g x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖f n x‖^2 ∂μ) atTop (𝓝 (∫ x,‖g x‖^2 ∂μ)) := by
  have hT: Tendsto (fun n=>‖(hf n).toLp (f n)‖^2) atTop (𝓝 (‖hg.toLp g‖^2)) :=
    (actual_toLp_strong_from_squared_integral μ f g hf hg h).norm.pow 2
  have hfP n : ‖(hf n).toLp (f n)‖^2=∫ x,‖f n x‖^2 ∂μ := by
    rw [actual_L2_class_norm_squared μ]
    exact integral_congr_ae ((hf n).coeFn_toLp.mono fun x hx=>congrArg (fun y:H=>‖y‖^2) hx)
  have hgP : ‖hg.toLp g‖^2=∫ x,‖g x‖^2 ∂μ := by
    rw [actual_L2_class_norm_squared μ]
    exact integral_congr_ae (hg.coeFn_toLp.mono fun x hx=>congrArg (fun y:H=>‖y‖^2) hx)
  simpa only [hfP,hgP] using hT

def actualHardyRegularizedWeight (ε:ℝ) (x:X):ℝ :=
  (Real.sqrt (actualPhysicalRadiusSq x+ε))⁻¹

theorem actual_hardy_regularized_weight_nonneg (ε:ℝ) (x:X) : 0≤actualHardyRegularizedWeight ε x :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem actual_hardy_regularized_weight_bound (ε:ℝ) (hε:0<ε) (x:X) :
    ‖actualHardyRegularizedWeight ε x‖≤(Real.sqrt ε)⁻¹ := by
  rw [Real.norm_eq_abs,abs_of_nonneg (actual_hardy_regularized_weight_nonneg ε x),actualHardyRegularizedWeight]
  apply (inv_le_inv₀ (Real.sqrt_pos.mpr (actual_hardy_denominator_pos ε hε x)) (Real.sqrt_pos.mpr hε)).mpr
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (actual_physical_radius_sq_nonnegative x))

theorem actual_hardy_regularized_weight_measurable (ε:ℝ) :
    Measurable (actualHardyRegularizedWeight ε : X→ℝ) :=
  ((actual_physical_radius_sq_smooth.continuous.measurable.add measurable_const).sqrt).inv

theorem actual_hardy_regularized_weight_sq (ε:ℝ) (hε:0<ε) (x:X) (v:H) :
    ‖actualHardyRegularizedWeight ε x • v‖^2=‖v‖^2/(actualPhysicalRadiusSq x+ε) := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (actual_hardy_regularized_weight_nonneg ε x),mul_pow,
    actualHardyRegularizedWeight,inv_pow,Real.sq_sqrt (actual_hardy_denominator_pos ε hε x).le]
  ring

theorem actual_hardy_regularized_graph_bound (hD:2<N*(d+1)) (ε:ℝ) (hε:0<ε)
    (F:ActualPhysicalConfigApprox N d H) :
    (actualHardyLambda N d)^2*(∫ x,‖F.value x‖^2/(actualPhysicalRadiusSq x+ε))≤∑ i:I,∫ x,‖F.jet i x‖^2 := by
  let M:=actualHardyRegularizedWeight (N:=N) (d:=d) ε
  let K:ℝ:=(Real.sqrt ε)⁻¹
  have hM: AEStronglyMeasurable M volume := (actual_hardy_regularized_weight_measurable ε).aestronglyMeasurable
  have hF n : MemLp (F.approx n) 2 := (F.approxContinuous n).memLp_of_hasCompactSupport (F.approxCompact n)
  have hJ n i : MemLp (F.approxJet n i) 2 := (F.approxJetContinuous n i).memLp_of_hasCompactSupport (F.approxJetCompact n i)
  have hMb n := actual_Hilbert_multiplier_memLp M (F.approx n) hM (hF n) K (actual_hardy_regularized_weight_bound ε hε)
  have hMv := actual_Hilbert_multiplier_memLp M F.value hM F.valueMem K (actual_hardy_regularized_weight_bound ε hε)
  have hMS:=actual_Hilbert_multiplier_strong M F.approx F.value hM hF F.valueMem K (by positivity)
    (actual_hardy_regularized_weight_bound ε hε) F.approxStrong
  have hMass:=actual_Hilbert_squared_mass_strong volume (fun n x=>M x • F.approx n x) (fun x=>M x • F.value x) hMb hMv hMS
  have hMV : Tendsto (fun n=>∫ x,‖F.approx n x‖^2/(actualPhysicalRadiusSq x+ε)) atTop
      (𝓝 (∫ x,‖F.value x‖^2/(actualPhysicalRadiusSq x+ε))) := by
    simpa only [M,actual_hardy_regularized_weight_sq ε hε] using hMass
  have hGrad i := actual_Hilbert_squared_mass_strong volume (fun n=>F.approxJet n i) (F.jet i) (fun n=>hJ n i) (F.jetMem i) (F.approxJetStrong i)
  have hG: Tendsto (fun n=>∑ i:I,∫ x,‖F.approxJet n i x‖^2) atTop (𝓝 (∑ i:I,∫ x,‖F.jet i x‖^2)) :=
    tendsto_finset_sum Finset.univ (fun i _=>hGrad i)
  exact le_of_tendsto_of_tendsto' (hMV.const_mul _) hG
    (fun n=>actual_hardy_compact_regularized_squared hD ε hε (F.approx n) (F.approxJet n)
      (F.approxContinuous n) (F.approxJetContinuous n) (F.approxCompact n) (F.approxJetCompact n) (F.approxDerivative n))

#print axioms actual_Hilbert_squared_mass_strong
#print axioms actual_hardy_regularized_weight_nonneg
#print axioms actual_hardy_regularized_weight_bound
#print axioms actual_hardy_regularized_weight_measurable
#print axioms actual_hardy_regularized_weight_sq
#print axioms actual_hardy_regularized_graph_bound
end LiebFiniteSpinSewing
