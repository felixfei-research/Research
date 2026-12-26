import LondonActualCompactChargeGreenEnergy
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 28000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J:Type*} [Fintype J]

def londonPolarization (f:J→E→ℝ)(p:J→E)(x:E):E:=∑i,f i x • p i
def londonPolarizationCharge (G:J→E→E)(p:J→E)(x:E):ℝ:=∑i,inner ℝ (p i) (G i x)
def londonPolarizationEnergy (ρ:E→ℝ):ℝ:= (1/2:ℝ)*(∫x,ρ x*londonChargePotential μ ρ x ∂μ)

/-- Real-space counterpart of the longitudinal Fourier projection. The
actual electrostatic energy of the divergence of a finite smooth compact
polarization is positive and bounded above by one half the Newton coefficient
times its vector L² norm, with neither Plancherel nor a Fourier field. -/
theorem actual_london_polarization_green_bound
    (hDim:Module.finrank ℝ E=3)(f:J→E→ℝ)(G:J→E→E)(p:J→E)
    (hf:∀i,Continuous (f i))(hG:∀i,Continuous (G i))
    (hD:∀i x,HasFDerivAt (f i) (innerSL ℝ (G i x)) x)
    {R:ℝ}(hR:0<R)(hSupp:∀i x,R≤‖x‖→f i x=0)
    (hC:ContDiff ℝ 1 (londonPolarizationCharge G p)):
    0≤londonPolarizationEnergy μ (londonPolarizationCharge G p) ∧
      londonPolarizationEnergy μ (londonPolarizationCharge G p)≤
        (3*μ.real (ball (0:E) 1)/2)*(∫x,‖londonPolarization f p x‖^2 ∂μ):=by
  let P:=londonPolarization f p
  let ρ:=londonPolarizationCharge G p
  let Φ:=londonChargePotential μ ρ
  let gd:=londonAtomicGradient ρ
  let U:=londonShiftedCoulomb μ gd
  let c:=3*μ.real (ball (0:E) 1)
  have hV:0<μ.real (ball (0:E) 1):=ENNReal.toReal_pos (measure_ball_pos μ (0:E) zero_lt_one).ne' measure_ball_lt_top.ne
  have hc:0<c:=by unfold c;positivity
  obtain ⟨hgd,hρD⟩:=london_atomic_gradient_actual ρ hC
  have hGS(i:J)(x:E)(h:R+1≤‖x‖):G i x=0:=
    (actual_london_compact_test_gradient μ (f i) (G i) (hG i) (hD i) hR (hSupp i)).1 x h
  have hρS(x:E)(hx:R+1≤‖x‖):ρ x=0:=by
    unfold ρ londonPolarizationCharge
    simp [hGS _ _ hx]
  have hρ:Continuous ρ:=hC.continuous
  obtain ⟨hΦ,hU,hDΦ,hUI,hEnergy⟩:=actual_london_compact_charge_green_energy μ hDim ρ gd hρ hgd hρD (by linarith:0<R+1) hρS
  have hE:(∫x,‖U x‖^2 ∂μ)=c*(∫x,ρ x*Φ x ∂μ):=hEnergy
  have hPc:Continuous P:=continuous_finset_sum _ (fun i _=>(hf i).smul continuous_const)
  have hPS(x:E)(hx:R≤‖x‖):P x=0:=by
    unfold P londonPolarization
    simp [hSupp _ _ hx]
  have hUI':Integrable (fun x=>‖U x‖^2) μ:=(memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hUI
  have hPI:Integrable (fun x=>‖P x‖^2) μ:=actual_london_compact_scalar_integrable μ _ (hPc.norm.pow 2) (R:=R) (fun x hx=>by simp [hPS x hx])
  have hPU:Integrable (fun x=>inner ℝ (P x) (U x)) μ:=actual_london_compact_scalar_integrable μ _ (hPc.inner hU) (R:=R) (fun x hx=>by simp [hPS x hx])
  have hIBP(i:J):=(actual_london_compact_arbitrary_coordinate_ibp μ (p i) Φ U hΦ hU hDΦ (f i) (G i) (hf i) (hG i) (hD i) hR (hSupp i))
  have hPair:(∫x,ρ x*Φ x ∂μ)=-(∫x,inner ℝ (P x) (U x) ∂μ):=by
    have hL:(fun x=>ρ x*Φ x)=(fun x=>∑i,Φ x*inner ℝ (p i) (G i x)):=by
      funext x;unfold ρ londonPolarizationCharge;rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;ring
    have hR':(fun x=>inner ℝ (P x) (U x))=(fun x=>∑i,f i x*inner ℝ (p i) (U x)):=by
      funext x;unfold P londonPolarization;rw [sum_inner];simp only [real_inner_smul_left]
    rw [hL,hR',integral_finset_sum _ (fun i _=>(hIBP i).1),integral_finset_sum _ (fun i _=>(hIBP i).2.1)]
    simp_rw [(hIBP _).2.2]
    rw [Finset.sum_neg_distrib]
  have hPt(x:E):2*(-c*inner ℝ (P x) (U x))≤‖U x‖^2+c^2*‖P x‖^2:=by
    have H:=real_inner_le_norm (-(P x)) (U x)
    rw [inner_neg_left,norm_neg] at H
    have hH:=mul_le_mul_of_nonneg_left H hc.le
    nlinarith only [hH,sq_nonneg (‖U x‖-c*‖P x‖)]
  have hInt:=integral_mono ((hPU.const_mul (-c)).const_mul 2) (hUI'.add (hPI.const_mul (c^2))) hPt
  change (∫x,2*(-c*inner ℝ (P x) (U x)) ∂μ)≤(∫x,‖U x‖^2+c^2*‖P x‖^2 ∂μ) at hInt
  rw [integral_const_mul,integral_const_mul,integral_add hUI' (hPI.const_mul (c^2)),integral_const_mul] at hInt
  rw [hPair] at hE
  have hBound:(∫x,‖U x‖^2 ∂μ)≤c^2*(∫x,‖P x‖^2 ∂μ):=by linarith only [hInt,hE]
  have hPos:0≤(∫x,‖U x‖^2 ∂μ):=integral_nonneg (fun _=>sq_nonneg _)
  have hEnergyPos:0≤(∫x,ρ x*Φ x ∂μ):=by
    rw [←hPair] at hE
    -- hPair rewrites the physical pairing, restoring exact energy.
    rw [hE] at hPos
    exact nonneg_of_mul_nonneg_right hPos hc
  have hB:(∫x,ρ x*Φ x ∂μ)≤c*(∫x,‖P x‖^2 ∂μ):=by
    have hE':(∫x,‖U x‖^2 ∂μ)=c*(∫x,ρ x*Φ x ∂μ):=hEnergy
    rw [hE'] at hBound
    exact le_of_mul_le_mul_left (hBound.trans_eq (by ring)) hc
  change 0≤(1/2:ℝ)*(∫x,ρ x*Φ x ∂μ) ∧ (1/2:ℝ)*(∫x,ρ x*Φ x ∂μ)≤c/2*(∫x,‖P x‖^2 ∂μ)
  constructor
  · exact mul_nonneg (by norm_num) hEnergyPos
  · linarith only [hB]
#print axioms actual_london_polarization_green_bound
end
end LondonLower
