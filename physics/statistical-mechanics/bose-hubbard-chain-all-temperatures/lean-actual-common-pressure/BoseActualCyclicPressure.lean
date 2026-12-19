import BoseClassicalOperatorTrace

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Real InnerProductSpace Topology Matrix Matrix.Norms.Operator
noncomputable section
namespace BoseTransfer
open Classical

def cyclicBoseHeatCutoff (L Q : ℕ) (h : 0 < L) (β U μ J : ℝ) : ℝ :=
  (matExp ((-β) • (actualBoseCycleHamiltonian h U μ J : LatticeMatrix L Q)) 1).trace

theorem cyclicBoseHeatCutoff_mono {L : ℕ} (hL : 3 ≤ L) (β U μ J : ℝ) (hβJ : 0 ≤ β*J) :
    Monotone fun Q : ℕ => ENNReal.ofReal (cyclicBoseHeatCutoff L Q (by omega) β U μ J) := by
  intro Q R h
  change ENNReal.ofReal (cyclicBoseHeatCutoff L Q (by omega) β U μ J) ≤
    ENNReal.ofReal (cyclicBoseHeatCutoff L R (by omega) β U μ J)
  unfold cyclicBoseHeatCutoff
  rw [← actual_cycle_cutoff_history_partition (Q:=Q) hL β U μ J hβJ,
    ← actual_cycle_cutoff_history_partition (Q:=R) hL β U μ J hβJ]
  apply lintegral_mono
  intro H
  apply ENNReal.ofReal_le_ofReal
  exact Finset.prod_le_prod (fun i _ => bondKernel_nn Q β U μ J _ _)
    (fun i _ => bondKernel_monotone β U μ J _ _ h)

theorem cyclic_heat_limit_ofReal {L : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J) (N : ℝ)
    (hh : Tendsto (fun Q : ℕ => cyclicBoseHeatCutoff L Q (by omega) β U μ J) atTop (𝓝 N)) :
    (⨆ Q : ℕ, ENNReal.ofReal (cyclicBoseHeatCutoff L Q (by omega) β U μ J)) = ENNReal.ofReal N :=
  tendsto_nhds_unique (tendsto_atTop_iSup (cyclicBoseHeatCutoff_mono hL β U μ J hβJ))
    ((ENNReal.continuous_ofReal.tendsto N).comp hh)

lemma eigen_of_normalized_powers {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (T P : A →L[ℝ] A) (r : ℝ) (hr : 0 < r) (v : A)
    (hP : P v = v)
    (h : Tendsto (fun n : ℕ => ((r^n)⁻¹) • T^n) atTop (𝓝 P)) :
    T v = r • v := by
  let z := fun n : ℕ => ((r^n)⁻¹) • (T^n) v
  have hv : Tendsto z atTop (𝓝 v) := by
    have hh := ((ContinuousLinearMap.apply ℝ A v).continuous.tendsto P).comp h
    simpa [z,Function.comp_def,ContinuousLinearMap.apply_apply,hP] using hh
  have h1 := (T.continuous.tendsto v).comp hv
  have h2 : Tendsto (fun n => r • z (n+1)) atTop (𝓝 (r • v)) :=
    tendsto_const_nhds.smul (hv.comp (tendsto_add_atTop_nat 1))
  apply tendsto_nhds_unique h1
  refine h2.congr' (Eventually.of_forall fun n => ?_)
  change r • ((r^(n+1))⁻¹ • (T^(n+1)) v) = T (((r^n)⁻¹) • (T^n) v)
  rw [pow_succ' T n,ContinuousLinearMap.mul_apply,map_smul,smul_smul]
  congr 1
  rw [pow_succ, mul_inv]
  field_simp [hr.ne']

theorem actual_bose_cyclic_perron_ratio (classicalPerron : ClassicalPositiveKernelPerron)
    (blockPower : ClassicalDiagonalBlockPower) (traceKernel : ClassicalTraceOfKernel)
    (traceComparison : BoseWinding.FiniteTraceComparison)
    {β U μ J : ℝ} (hβ : 0 < β) (hU : 0 < U) (hJ : 0 < J)
    {Zlim : ℕ → ℝ} {Nlim : ℤ → ℕ → ℝ} (openTrace : BoseWinding.OpenTraceData β U μ J Zlim Nlim)
    (Zcycle : ℕ → ℝ) (cycleLimit : ∀ L, ∀ hL : 3 ≤ L,
      Tendsto (fun Q : ℕ => cyclicBoseHeatCutoff L Q (by omega) β U μ J) atTop (𝓝 (Zcycle L))) :
    let p := actualSectorPerron classicalPerron β U μ J hβ hU hJ 0
    Tendsto (fun L : ℕ => Zcycle L / p.r^L) atTop (𝓝 1) := by
  dsimp only
  letI : SigmaFinite bondMeasure := bondMeasure_sigmaFinite
  let p := actualSectorPerron classicalPerron β U μ J hβ hU hJ 0
  let T := boseActualTransfer β U μ J hβ hU hJ.le
  let K := boseActualKernelL2 β U μ J hβ hU hJ.le
  let kr := fun z : BondHistory × BondHistory => infiniteBondKernel β U μ J z.1 z.2
  have hkr := infiniteBondKernel_measurable β U μ J
  have hK : ∀ᵐ z ∂historyProduct, kr z = ENNReal.ofReal (K z) ∧ 0 ≤ K z := by
    filter_upwards [infiniteKernel_finite_ae (μ:=μ) hβ hU hJ.le,
      MemLp.coeFn_toLp (real_kernel_memLp (μ:=μ) hβ hU hJ.le)] with z hz hK
    change K z = (kr z).toReal at hK
    rw [hK,ENNReal.ofReal_toReal hz]
    exact ⟨rfl,ENNReal.toReal_nonneg⟩
  obtain ⟨D⟩ := traceKernel bondMeasure K kr hkr hK
  have h := actual_bose_full_power_limit classicalPerron blockPower traceComparison hβ hU hJ openTrace
  change Tendsto (fun n : ℕ => ((p.r^n)⁻¹) • T^n) atTop (𝓝 p.P) at h
  have hv := eigen_of_normalized_powers T p.P p.r p.r_pos p.v (by rw [p.rank_one,p.uv_norm,one_smul]) h
  have hTr : D.traceFunctional p.P = p.r^2 := by
    rw [D.rank_one p.P p.u p.v p.rank_one]
    change ⟪(T^2) p.v,p.u⟫_ℝ = p.r^2
    rw [pow_two,ContinuousLinearMap.mul_apply,hv,map_smul,hv,smul_smul,real_inner_smul_left,p.uv_norm,mul_one,pow_two]
  have ha := (D.traceFunctional.continuous.tendsto p.P).comp h
  rw [hTr] at ha
  have hb := (ha.comp (tendsto_sub_atTop_nat 2)).const_mul ((p.r^2)⁻¹)
  have hc : (p.r^2)⁻¹ * p.r^2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ p.r_pos.ne')
  rw [hc] at hb
  refine hb.congr' ?_
  filter_upwards [eventually_ge_atTop (3:ℕ),(ha.comp (tendsto_sub_atTop_nat 2)).eventually_const_lt
    (pow_pos p.r_pos 2)] with L hL hp
  have hp' : 0 < D.traceFunctional (T^(L-2)) := by
    have hh : 0 < (p.r^(L-2))⁻¹ * D.traceFunctional (T^(L-2)) := by
      simpa [Function.comp_def,map_smul,smul_eq_mul,T] using hp
    exact pos_of_mul_pos_right hh (inv_nonneg.mpr (pow_nonneg p.r_pos.le _))
  have hC : ENNReal.ofReal (Zcycle L) = ENNReal.ofReal (D.traceFunctional (T^(L-2))) := by
    rw [← cyclic_heat_limit_ofReal hL β U μ J (mul_nonneg hβ.le hJ.le) _ (cycleLimit L hL)]
    have hh := actual_cycle_history_partition_uncut hL β U μ J (mul_nonneg hβ.le hJ.le)
    exact hh.symm.trans (D.integral_cycle L hL)
  have hZ : 0 < Zcycle L := ENNReal.ofReal_pos.mp (hC.symm ▸ ENNReal.ofReal_pos.mpr hp')
  have he : Zcycle L = D.traceFunctional (T^(L-2)) := by
    have hh := congrArg ENNReal.toReal hC
    simpa only [ENNReal.toReal_ofReal hZ.le,ENNReal.toReal_ofReal hp'.le] using hh
  have hpow : p.r^L = p.r^(L-2) * p.r^2 := by
    rw [← pow_add,Nat.sub_add_cancel (show 2 ≤ L by omega)]
  change ((p.r^2)⁻¹ * D.traceFunctional (((p.r^(L-2))⁻¹) • T^(L-2))) = Zcycle L / p.r^L
  rw [he,hpow,map_smul,smul_eq_mul]
  ring

theorem actual_bose_common_pressure (classicalPerron : ClassicalPositiveKernelPerron)
    (blockPower : ClassicalDiagonalBlockPower) (traceKernel : ClassicalTraceOfKernel)
    (traceComparison : BoseWinding.FiniteTraceComparison)
    {β U μ J : ℝ} (hβ : 0 < β) (hU : 0 < U) (hJ : 0 < J)
    {Zlim : ℕ → ℝ} {Nlim : ℤ → ℕ → ℝ} (openTrace : BoseWinding.OpenTraceData β U μ J Zlim Nlim)
    (Zcycle : ℕ → ℝ) (cycleLimit : ∀ L, ∀ hL : 3 ≤ L,
      Tendsto (fun Q : ℕ => cyclicBoseHeatCutoff L Q (by omega) β U μ J) atTop (𝓝 (Zcycle L))) :
    let r := (actualSectorPerron classicalPerron β U μ J hβ hU hJ 0).r
    Tendsto (fun L : ℕ => Real.log (Zlim L)/(β*(L:ℝ))) atTop (𝓝 (Real.log r/β)) ∧
      Tendsto (fun L : ℕ => Real.log (Zcycle L)/(β*(L:ℝ))) atTop (𝓝 (Real.log r/β)) := by
  dsimp only
  refine ⟨actual_bose_open_pressure classicalPerron hβ hU hJ openTrace,?_⟩
  exact normalized_pressure_from_positive_perron hβ
    (actualSectorPerron classicalPerron β U μ J hβ hU hJ 0).r_pos zero_lt_one Zcycle
    (actual_bose_cyclic_perron_ratio classicalPerron blockPower traceKernel traceComparison
      hβ hU hJ openTrace Zcycle cycleLimit)

#print axioms actual_bose_cyclic_perron_ratio
#print axioms actual_bose_common_pressure
end BoseTransfer
