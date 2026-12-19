import BoseOpenPerronLimit

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Real InnerProductSpace Topology Matrix Matrix.Norms.Operator
noncomputable section
namespace BoseTransfer
open Classical

theorem actual_signed_charged_finite_integral {L Q : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J) (w : ℤ) :
    let C := cycleNeighborEquiv (by omega : 0 < L)
    ENNReal.ofReal (BoseWinding.chargedZ L Q (by omega) β U μ J w) =
      ∫⁻ H, ENNReal.ofReal (∏ x, shiftedBondKernel Q β U μ J
        (signedEndpointCharge (by omega) w x)
        (closeOpenHistories H (C.symm x)) (closeOpenHistories H x))
        ∂(Measure.pi fun _ : Fin (L-1) => bondMeasure) := by
  dsimp only
  have hxy : BoseWinding.endpointLeft L (by omega) ≠ BoseWinding.endpointRight L (by omega) := by
    intro h
    have he := congrArg Fin.val h
    change 0 = L-1 at he
    omega
  by_cases h : w < 0
  · simp only [signedEndpointCharge,if_pos h,BoseWinding.chargedZ]
    rw [actual_charged_open_cutoff_history_partition hL β U μ J hβJ _ _ hxy.symm]
    simp [BoseWinding.E,matExp,boundaryReadout,traceCLM]
  · simp only [signedEndpointCharge,if_neg h,BoseWinding.chargedZ]
    rw [actual_charged_open_cutoff_history_partition hL β U μ J hβJ _ _ hxy]
    simp [BoseWinding.E,matExp,boundaryReadout,traceCLM]

theorem actual_signed_charged_mono {L : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J) (w : ℤ) :
    Monotone fun Q : ℕ => ENNReal.ofReal (BoseWinding.chargedZ L Q (by omega) β U μ J w) := by
  intro Q R h
  change ENNReal.ofReal (BoseWinding.chargedZ L Q (by omega) β U μ J w) ≤
    ENNReal.ofReal (BoseWinding.chargedZ L R (by omega) β U μ J w)
  rw [actual_signed_charged_finite_integral (Q:=Q) hL β U μ J hβJ,
    actual_signed_charged_finite_integral (Q:=R) hL β U μ J hβJ]
  apply lintegral_mono
  intro H
  apply ENNReal.ofReal_le_ofReal
  exact Finset.prod_le_prod (fun i _ => shifted_nn Q β U μ J _ _ _)
    (fun i _ => shiftedBondKernel_monotone β U μ J _ h)

theorem actual_charged_heat_limit_ofReal {L : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J) (w : ℤ) (N : ℝ)
    (hh : Tendsto (fun Q : ℕ => BoseWinding.chargedZ L Q (by omega) β U μ J w) atTop (𝓝 N)) :
    (⨆ Q : ℕ, ENNReal.ofReal (BoseWinding.chargedZ L Q (by omega) β U μ J w)) = ENNReal.ofReal N :=
  tendsto_nhds_unique (tendsto_atTop_iSup (actual_signed_charged_mono hL β U μ J hβJ w))
    ((ENNReal.continuous_ofReal.tendsto N).comp hh)

theorem actual_open_charged_perron_data (classicalPerron : ClassicalPositiveKernelPerron)
    {β U μ J : ℝ} (hβ : 0 < β) (hU : 0 < U) (hJ : 0 < J)
    {Zlim : ℕ → ℝ} {Nlim : ℤ → ℕ → ℝ} (openTrace : BoseWinding.OpenTraceData β U μ J Zlim Nlim) :
    BoseWinding.OpenPerronData Zlim Nlim (fun w => (actualSectorPerron classicalPerron β U μ J hβ hU hJ w).r) := by
  let r := fun w => (actualSectorPerron classicalPerron β U μ J hβ hU hJ w).r
  have hr (w : ℤ) : 0 < r w := (actualSectorPerron classicalPerron β U μ J hβ hU hJ w).r_pos
  have hn (w : ℤ) : ∃ c > 0, Tendsto (fun L : ℕ => Nlim w L / (r w)^L) atTop (𝓝 c) := by
    let T := boseSectorTransfer β U μ J hβ hU hJ.le w
    let f := boseEndpointL2 β U μ J hβ hU hJ.le (-w) true
    let g := boseEndpointL2 β U μ J hβ hU hJ.le w false
    obtain ⟨c,hc,hcT⟩ := actual_charged_power_coefficient classicalPerron β U μ J hβ hU hJ w
    change Tendsto (fun n : ℕ => ⟪(T^n) f,g⟫_ℝ / (r w)^n) atTop (𝓝 c) at hcT
    refine ⟨((r w)^2)⁻¹*c,mul_pos (inv_pos.mpr (pow_pos (hr w) 2)) hc,?_⟩
    have ht := tendsto_const_nhds.mul (hcT.comp (tendsto_sub_atTop_nat 2))
      (f := fun _ : ℕ => ((r w)^2)⁻¹)
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (3:ℕ),
      (hcT.comp (tendsto_sub_atTop_nat 2)).eventually_const_lt hc] with L hL hpos
    have hp : 0 < ⟪(T^(L-2)) f,g⟫_ℝ :=
      (div_pos_iff_of_pos_right (pow_pos (hr w) _)).mp hpos
    have h' := actual_bose_charged_sector_powers (n:=L-2) (by omega) β U μ J hβ hU hJ.le w
    have hl : L-2+2=L := Nat.sub_add_cancel (by omega)
    have h' : ENNReal.ofReal (Nlim w L) = ENNReal.ofReal ⟪(T^(L-2)) f,g⟫_ℝ := by
      rw [← actual_charged_heat_limit_ofReal hL β U μ J (mul_nonneg hβ.le hJ.le) w (Nlim w L)
        (openTrace.charged_limit L (by omega) w)]
      simpa only [hl] using h'
    have hnpos : 0 < Nlim w L := ENNReal.ofReal_pos.mp (h'.symm ▸ ENNReal.ofReal_pos.mpr hp)
    have he : Nlim w L = ⟪(T^(L-2)) f,g⟫_ℝ := by
      have hx := congrArg ENNReal.toReal h'
      simpa only [ENNReal.toReal_ofReal hnpos.le,ENNReal.toReal_ofReal hp.le] using hx
    change (((r w)^2)⁻¹ * (⟪(T^(L-2)) f,g⟫_ℝ / (r w)^(L-2))) = Nlim w L/(r w)^L
    have hpow : (r w)^L = (r w)^(L-2) * (r w)^2 := by
      rw [← pow_add,hl]
    rw [he,hpow]
    ring
  refine ⟨hr,?_,fun w _ => hn w⟩
  obtain ⟨c,hc,h⟩ := hn 0
  refine ⟨c,hc,h.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with L hL
  have he : Nlim 0 L = Zlim L := by
    apply tendsto_nhds_unique (openTrace.charged_limit L hL 0)
    simpa only [actual_zero_charge_is_open hL β U μ J] using openTrace.uncharged_limit L hL
  rw [he]

theorem actual_bose_open_pressure (classicalPerron : ClassicalPositiveKernelPerron)
    {β U μ J : ℝ} (hβ : 0 < β) (hU : 0 < U) (hJ : 0 < J)
    {Zlim : ℕ → ℝ} {Nlim : ℤ → ℕ → ℝ} (openTrace : BoseWinding.OpenTraceData β U μ J Zlim Nlim) :
    Tendsto (fun L : ℕ => Real.log (Zlim L)/(β*(L:ℝ))) atTop
      (𝓝 (Real.log (actualSectorPerron classicalPerron β U μ J hβ hU hJ 0).r / β)) := by
  let P := actual_open_charged_perron_data classicalPerron hβ hU hJ openTrace
  obtain ⟨c,hc,h⟩ := P.openPerron
  exact normalized_pressure_from_positive_perron hβ (P.r_pos 0) hc Zlim h

#print axioms actual_bose_open_pressure
end BoseTransfer

namespace BoseTransfer
theorem actual_bose_uniform_winding (classicalPerron : ClassicalPositiveKernelPerron)
    (traceComparison : BoseWinding.FiniteTraceComparison)
    {β U μ J : ℝ} (hβ : 0 < β) (hU : 0 < U) (hJ : 0 < J)
    {Zlim : ℕ → ℝ} {Nlim : ℤ → ℕ → ℝ} (openTrace : BoseWinding.OpenTraceData β U μ J Zlim Nlim) :
    let r := fun w => (actualSectorPerron classicalPerron β U μ J hβ hU hJ w).r
    ∃ κ > (0:ℝ), ∀ w : ℤ, w ≠ 0 → r w ≤ Real.exp (-κ/2) * r 0 :=
  BoseWinding.winding_radius_separation traceComparison hβ hJ openTrace
    (actual_open_charged_perron_data classicalPerron hβ hU hJ openTrace)

#print axioms actual_bose_uniform_winding
end BoseTransfer
