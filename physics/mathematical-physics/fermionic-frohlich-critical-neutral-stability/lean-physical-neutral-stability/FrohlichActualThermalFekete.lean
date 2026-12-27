import FrohlichActualThermalSequence
/-! Elementary Fekete argument with a proved linear lower bound. The
limit is the infimum over positive electron numbers. -/
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT LondonLower LondonOperator

def positiveEnergyRatios (u:ℕ→ℝ):Set ℝ:={x|∃n:ℕ,0<n∧x=u n/(n:ℝ)}

theorem positive_ratios_nonempty (u:ℕ→ℝ):(positiveEnergyRatios u).Nonempty:=⟨_,1,by omega,rfl⟩

theorem positive_ratios_bddBelow (u:ℕ→ℝ)(c:ℝ)(hc:∀n:ℕ,c*(n:ℝ)≤u n):
    BddBelow (positiveEnergyRatios u):=by
  refine ⟨c,?_⟩
  rintro x ⟨n,hn,rfl⟩
  exact (le_div_iff₀ (by exact_mod_cast hn)).2 (hc n)

theorem subadditive_multiple_remainder (u:ℕ→ℝ)(hu:∀m n,u (m+n)≤u m+u n)
    (m r k:ℕ):u (k*m+r)≤(k:ℝ)*u m+u r:=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,show k*m+m+r=m+(k*m+r) by omega]
    have H:=hu m (k*m+r)
    rw [Nat.cast_succ]
    linarith only [H,ih]

theorem subadditive_ratio_upper (u:ℕ→ℝ)(hu:∀m n,u (m+n)≤u m+u n)
    (m:ℕ)(hm:0<m):
    ∃B:ℝ,0≤B∧∀n,0<n→u n/(n:ℝ)≤u m/(m:ℝ)+B/(n:ℝ):=by
  let c:=u m/(m:ℝ)
  let B:=∑r∈Finset.range m,|u r-(r:ℝ)*c|
  have hB:0≤B:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  refine ⟨B,hB,?_⟩
  intro n hn
  let k:=n/m
  let r:=n%m
  have he:k*m+r=n:=by dsimp [k,r];rw [Nat.mul_comm,Nat.div_add_mod]
  have hr:r<m:=Nat.mod_lt n hm
  have hR:u r-(r:ℝ)*c≤B:=by
    apply (le_abs_self _).trans
    unfold B
    exact Finset.single_le_sum (f:=fun r:ℕ=>|u r-(r:ℝ)*c|) (fun _ _=>abs_nonneg _) (Finset.mem_range.mpr hr)
  have hK:=subadditive_multiple_remainder u hu m r k
  rw [he] at hK
  have hm':(0:ℝ)<m:=by exact_mod_cast hm
  have hmC:c*(m:ℝ)=u m:=div_mul_cancel₀ _ hm'.ne'
  have he':(k:ℝ)*(m:ℝ)+(r:ℝ)=n:=by exact_mod_cast he
  have hN:0<(n:ℝ):=by exact_mod_cast hn
  change u n/(n:ℝ)≤c+B/(n:ℝ)
  apply (div_le_iff₀ hN).2
  rw [add_mul,div_mul_cancel₀ _ hN.ne']
  have H:(k:ℝ)*u m+(r:ℝ)*c=(n:ℝ)*c:=by rw [←hmC,←he'];ring
  linarith only [hR,hK,H]

theorem subadditive_ratio_fekete (u:ℕ→ℝ)(hu:∀m n,u (m+n)≤u m+u n)
    (c:ℝ)(hc:∀n:ℕ,c*(n:ℝ)≤u n):
    Tendsto (fun n:ℕ=>u n/(n:ℝ)) atTop (𝓝 (sInf (positiveEnergyRatios u))):=by
  let inf:=sInf (positiveEnergyRatios u)
  have hNE:=positive_ratios_nonempty u
  have hBD:=positive_ratios_bddBelow u c hc
  have hLo(n:ℕ)(hn:0<n):inf≤u n/(n:ℝ):=csInf_le hBD ⟨n,hn,rfl⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact ha.trans_le (hLo n hn)
  · intro a ha
    obtain ⟨y,hy,hya⟩:=exists_lt_of_csInf_lt hNE ha
    obtain ⟨m,hm,rfl⟩:=hy
    obtain ⟨B,hB,hU⟩:=subadditive_ratio_upper u hu m hm
    have hInv:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hErr:Tendsto (fun n:ℕ=>B/(n:ℝ)) atTop (𝓝 0):=by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hInv
    have hE:∀ᶠ n:ℕ in atTop,B/(n:ℝ)<a-u m/(m:ℝ):=hErr.eventually_lt_const (sub_pos.mpr hya)
    filter_upwards [eventually_gt_atTop (0:ℕ),hE] with n hn he
    have H:=hU n hn
    linarith

theorem actual_neutral_thermodynamic_limit (q:ℕ)(hq:0<q)(α:ℝ)(hα:0<α):
    Tendsto (fun n:ℕ=>actualNeutralGroundEnergy q α hα.le n/(n:ℝ)) atTop
      (𝓝 (sInf (positiveEnergyRatios (actualNeutralGroundEnergy q α hα.le))))∧
    -(fullCanonicalStability actualOrdinarySpinLTConstant q*(α+α^2))≤
      sInf (positiveEnergyRatios (actualNeutralGroundEnergy q α hα.le)):=by
  let u:=actualNeutralGroundEnergy q α hα.le
  let c:=-(fullCanonicalStability actualOrdinarySpinLTConstant q*(α+α^2))
  have hc:∀n:ℕ,c*(n:ℝ)≤u n:=actual_neutral_ground_energy_linear_lower q hq α hα
  refine ⟨subadditive_ratio_fekete u (actual_neutral_ground_energy_subadditive q hq α hα.le) c hc,?_⟩
  apply le_csInf (positive_ratios_nonempty u)
  rintro x ⟨n,hn,rfl⟩
  exact (le_div_iff₀ (by exact_mod_cast hn)).2 (hc n)

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.subadditive_ratio_fekete
#print axioms NeutralFrohlichFock.actual_neutral_thermodynamic_limit
