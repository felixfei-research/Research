import ASEP1DRankMartingaleSmallFourth
import ASEPGenericL4Products
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem realMemLp4_of_integrableFourth {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (f:Ω→ℝ)
    (hf:AEStronglyMeasurable f μ) (h4:Integrable (fun a=>(f a)^4) μ):MemLp f 4 μ:=by
  apply (memLp_norm_rpow_iff (p:=4) (q:=4) hf (by norm_num) (by norm_num)).mp
  rw [ENNReal.div_self (by norm_num) (by norm_num)]
  apply memLp_one_iff_integrable.mpr
  have E:∀a,‖f a‖^((4:ENNReal).toReal)=(f a)^4:=by
    intro a
    rw [show (4:ENNReal).toReal=(4:ℝ) by norm_num,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs,show (4:ℕ)=2*2 by norm_num,pow_mul,pow_mul,sq_abs]
  simpa only [E] using h4
theorem actualRankMartingale_memLp4 (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (t:NNReal):
    MemLp (actualRankMartingale S p hp t) 4 (pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  have e:∀ᵐa∂μ,actualRankMartingale S p hp 0 a=0:=by
    filter_upwards [actualRankMartingale_exactAllAE S hS ρ hρ hρ1 p hp] with a ha
    rw [ha 0];simp [actualRankDriftIntegral]
  rcases eq_or_lt_of_le (zero_le t) with h|h
  · subst t
    exact (memLp_congr_ae e).mpr MemLp.zero
  · have H:Integrable (fun a=>(actualRankMartingale S p hp t a-actualRankMartingale S p hp 0 a)^4) μ:=(actualRankMartingaleIncrement_fourthIntegrable S hS ρ hρ hρ1 p hp hpos 0 t h).1
    have E:∀ᵐa∂μ,(actualRankMartingale S p hp t a-actualRankMartingale S p hp 0 a)^4=(actualRankMartingale S p hp t a)^4:=by filter_upwards [e] with a ha;rw [ha,sub_zero]
    exact realMemLp4_of_integrableFourth μ _ (actualRankMartingale_squareIntegrable S hS ρ hρ hρ1 p hp hpos t).aestronglyMeasurable (H.congr E)
#print axioms realMemLp4_of_integrableFourth
#print axioms actualRankMartingale_memLp4
end
end ASEP1D
