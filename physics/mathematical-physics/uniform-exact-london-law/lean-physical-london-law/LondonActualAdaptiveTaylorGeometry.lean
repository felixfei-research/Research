import LondonActualRealPowerPacking
import LondonActualResidualKernelBudget
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]

def londonAdaptiveTaylorBound (y:S→E)(s:S→ℝ)(A:ℝ)(i j:S):ℝ:=
  if i=j then 0 else londonNeutralTaylorBound (y i-y j) (A*Real.log (s i)) (A*Real.log (s j))

lemma london_adaptive_taylor_bound_nonneg (y:S→E)(s:S→ℝ){A R:ℝ}(hA:0≤A)(hR:1≤R)(hS:∀i,R≤s i)(i j:S):
    0≤londonAdaptiveTaylorBound y s A i j:=by
  unfold londonAdaptiveTaylorBound londonNeutralTaylorBound
  split
  · exact le_rfl
  · have hi:=Real.log_nonneg (hR.trans (hS i))
    have hj:=Real.log_nonneg (hR.trans (hS j))
    positivity

lemma london_adaptive_taylor_bound_symm (y:S→E)(s:S→ℝ)(A:ℝ)(i j:S):
    londonAdaptiveTaylorBound y s A i j=londonAdaptiveTaylorBound y s A j i:=by
  unfold londonAdaptiveTaylorBound londonNeutralTaylorBound
  by_cases h:i=j
  · subst j;simp
  · rw [if_neg h,if_neg (Ne.symm h),norm_sub_rev]
    ring

lemma london_log_sixth {r:ℝ}(hr:1≤r):Real.log r≤6*r^(1/6:ℝ):=by
  have hp:0<r:=zero_lt_one.trans_le hr
  have h:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp (1/6:ℝ))
  rw [Real.log_rpow hp] at h
  linarith

/-- Universal inverse-seven-halves bound on an actual adaptive pair
Taylor remainder; no comparable-spacing assumption is needed. -/
theorem actual_london_adaptive_taylor_point (y:S→E)(s:S→ℝ){A R:ℝ}(hA:0≤A)(hR:1≤R)(hS:∀i,R≤s i)
    (hSep:∀i j,i≠j→s i≤dist (y i) (y j))(i j:S)(hij:i≠j):
    londonAdaptiveTaylorBound y s A i j≤165888*A^3*(dist (y i) (y j))^(-7/2:ℝ):=by
  let r:=dist (y i) (y j)
  have hr1:1≤r:=hR.trans ((hS i).trans (hSep i j hij))
  have hr:0<r:=zero_lt_one.trans_le hr1
  have hli:0≤Real.log (s i):=Real.log_nonneg (hR.trans (hS i))
  have hlj:0≤Real.log (s j):=Real.log_nonneg (hR.trans (hS j))
  have hl:0≤Real.log r:=Real.log_nonneg hr1
  have hi:Real.log (s i)≤Real.log r:=Real.log_le_log (zero_lt_one.trans_le (hR.trans (hS i))) (hSep i j hij)
  have hj:Real.log (s j)≤Real.log r:=Real.log_le_log (zero_lt_one.trans_le (hR.trans (hS j))) (by
    unfold r;rw [dist_comm];exact hSep j i (Ne.symm hij))
  unfold londonAdaptiveTaylorBound londonNeutralTaylorBound
  rw [if_neg hij,←dist_eq_norm]
  change 384*(A*Real.log (s i))*(A*Real.log (s j))*(A*Real.log (s i)+A*Real.log (s j))*(r^4)⁻¹≤_
  calc
    _≤384*(A*Real.log r)*(A*Real.log r)*(A*Real.log r+A*Real.log r)*(r^4)⁻¹:=by gcongr
    _=768*A^3*(Real.log r)^3*(r^4)⁻¹:=by ring
    _≤768*A^3*(6*r^(1/6:ℝ))^3*(r^4)⁻¹:=by gcongr;exact london_log_sixth hr1
    _=165888*A^3*r^(-7/2:ℝ):=by
      rw [mul_pow]
      have h1:(r^(1/6:ℝ))^3=r^(1/2:ℝ):=by
        rw [←Real.rpow_natCast,←Real.rpow_mul hr.le]
        norm_num
      have h2:(r^4)⁻¹=r^(-4:ℝ):=by rw [Real.rpow_neg hr.le]; congr 1; exact (Real.rpow_natCast r 4).symm
      rw [h1,h2]
      have h3:r^(1/2:ℝ)*r^(-4:ℝ)=r^(-7/2:ℝ):=by rw [←Real.rpow_add hr];norm_num
      calc
        _=165888*A^3*(r^(1/2:ℝ)*r^(-4:ℝ)):=by ring
        _=_:=by rw [h3]

include μ in
/-- Actual row bound and actual squared pair-trace bound on the
adaptive Taylor remainder, uniform in the total number and geometry
of nuclei. The square bound gains an extra inverse separation over
the London pair law. -/
theorem actual_london_adaptive_taylor_geometry (hDim:Module.finrank ℝ E=3)(y:S→E)(s:S→ℝ)
    {A R:ℝ}(hA:0≤A)(hR:1≤R)(hS:∀i,R≤s i)
    (hSep:∀i j,i≠j→s i≤dist (y i) (y j)):
    let M:=165888*A^3
    let C:=londonAdaptiveTaylorBound y s A
    (∀i,∑j,C i j≤768*M*R^(-7/2:ℝ))∧
    (∑i:S,∑j:S,(C i j)^2)≤(2*M^2/R)*londonWeight (fun i j=>dist (y i) (y j)):=by
  intro M C
  have hM:0≤M:=by unfold M;positivity
  have hRp:0<R:=zero_lt_one.trans_le hR
  have hC(i j:S):0≤C i j:=london_adaptive_taylor_bound_nonneg y s hA hR hS i j
  have hP(i j:S)(hij:i≠j):C i j≤M*(dist (y i) (y j))^(-7/2:ℝ):=
    actual_london_adaptive_taylor_point y s hA hR hS hSep i j hij
  constructor
  · intro i
    have H:=actual_london_real_power_row μ hDim y hRp (fun i j h=>(hS i).trans (hSep i j h)) (k:=7/2) (by norm_num) i
    have hConst:(3*(2:ℝ)^(2*(7/2:ℝ))/((7/2:ℝ)-3))=768:=by norm_num
    rw [hConst] at H
    have hRpow:R^(-(7/2:ℝ))=R^(-7/2:ℝ):=by congr 1;ring
    rw [show (-(7/2:ℝ))=(-7/2:ℝ) by ring] at H
    have he:(∑j:S,C i j)=∑j∈Finset.univ.erase i,C i j:=by
      rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp [C,londonAdaptiveTaylorBound]
    rw [he]
    calc
      _≤∑j∈Finset.univ.erase i,M*(dist (y i) (y j))^(-7/2:ℝ):=Finset.sum_le_sum (fun j hj=>hP i j (Finset.mem_erase.mp hj).1.symm)
      _=M*∑j∈Finset.univ.erase i,(dist (y i) (y j))^(-7/2:ℝ):=by rw [Finset.mul_sum]
      _≤M*(768*R^(-7/2:ℝ)):=mul_le_mul_of_nonneg_left H hM
      _=_:=by ring
  · have H(i j:S):(C i j)^2≤(M^2/R)*((dist (y i) (y j))^6)⁻¹:=by
      by_cases h:i=j
      · subst j
        simp [C,londonAdaptiveTaylorBound]
      · let d:=dist (y i) (y j)
        have hdR:R≤d:=(hS i).trans (hSep i j h)
        have hd:0<d:=hRp.trans_le hdR
        have Q:=pow_le_pow_left₀ (hC i j) (hP i j h) 2
        change (C i j)^2≤(M*d^(-7/2:ℝ))^2 at Q
        rw [mul_pow] at Q
        have hPow:(d^(-7/2:ℝ))^2=d^(-7:ℝ):=by
          rw [←Real.rpow_natCast,←Real.rpow_mul hd.le]
          norm_num
        rw [hPow] at Q
        have he:d^(-7:ℝ)=d⁻¹*(d^6)⁻¹:=by
          rw [←Real.rpow_natCast,←Real.rpow_neg hd.le,←Real.rpow_neg_one,←Real.rpow_add hd]
          norm_num
        rw [he] at Q
        calc
          _≤M^2*(d⁻¹*(d^6)⁻¹):=Q
          _≤M^2*(R⁻¹*(d^6)⁻¹):=by gcongr
          _=_:=by ring
    have H2: (∑i:S,∑j:S,(C i j)^2)≤∑i:S,∑j:S,(M^2/R)*((dist (y i) (y j))^6)⁻¹:=
      Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>H i j))
    simp_rw [←Finset.mul_sum] at H2
    unfold londonWeight orderedPairWeight
    refine H2.trans_eq ?_
    have hE(i:S):(∑j:S,((dist (y i) (y j))^6)⁻¹)=∑j∈Finset.univ.erase i,((dist (y i) (y j))^6)⁻¹:=by
      rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp
    simp_rw [hE]
    ring

#print axioms actual_london_adaptive_taylor_point
#print axioms actual_london_adaptive_taylor_geometry
end
end LondonLower
