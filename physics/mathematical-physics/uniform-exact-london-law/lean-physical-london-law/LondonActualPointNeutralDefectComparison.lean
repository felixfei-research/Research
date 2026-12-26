import LondonActualMovingDefectFubini
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J S:Type*}[Fintype J][DecidableEq J][Fintype S][DecidableEq S]

/-- Literal smoothed potential of a single signed source equals its
double Coulomb interaction. Absolute integrability is supplied by the
actual finite smear-pair theorem. -/
lemma actual_london_smoothed_signed_source_pair (hDim:Module.finrank ℝ E=3)
    (p:LondonRadialNormalizedBlob μ)(y z:E){T r:ℝ}(hT:0<T)(hr:0<r)(w:ℝ):
    londonSmoothedComponent μ p.ζ T (fun v=>w*londonSmearPotential μ p.ζ z r v) y=
      w*londonSmearPair μ p.ζ y z T r:=by
  have hcap(x:E):p.ζ x≤p.B:=by simpa [Real.norm_of_nonneg (p.positive x)] using p.bound x
  have H:=(actual_london_smear_pair_bound μ hDim p.ζ p.continuousζ p.integrableζ p.mass p.positive p.Bnonnegative hcap y z hT hr).1
  unfold londonSmoothedComponent londonSmearPair
  rw [integral_prod _ H,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  unfold londonSmearPotential
  rw [←integral_const_mul,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  ring

/-- Unsmoothed genuine point-charge neutral--defect cross comparison.
Remote ionic sources are exactly represented by smooth convolution.
For exterior electrons, repulsion is lowered by smearing; the sum of
all lost nuclear attractions is no more than 2/L per exterior electron,
rather than proportional to the number of neutral nuclei. -/
theorem actual_london_point_neutral_defect_comparison (hDim:Module.finrank ℝ E=3)
    (p:LondonRadialNormalizedBlob μ)(external:Finset J)(z:J→E)(r w:J→ℝ)(hr:∀j,0<r j)
    (y x:S→E)(s ell:S→ℝ){L M:ℝ}(hL:0<L)(hM:0<M)(hs:∀i,0<s i)
    (hEll:∀i,0<ell i)(hSep:∀i k,i≠k→s i≤dist (y i) (y k))
    (hSmall:∀i,M*ell i+M*L≤s i/100)(hLoc:∀i,‖x i‖≤ell i)
    (hRemote:∀i j,j∉external → r j+M*ell i+ell i≤dist (y i) (z j))
    (hExt:∀j∈external,r j=M*L ∧ w j= -1)(hOut:∀i j,j∈external→L/2≤dist (y i) (z j))
    (hDistinctY:∀i j,y i≠z j)(hDistinctX:∀i j,y i+x i≠z j):
    let Φ:=londonChargePotential μ (londonSignedDensity p.ζ w z r Finset.univ)
    (∑i:S,londonPhysicalDefectPotential μ p.ζ Φ (M*ell i) (y i) (x i))-
      (2/L)*(external.card:ℝ)≤
      ∑i:S,∑j:J,w j*(londonCoulombKernel (y i) (z j)-londonCoulombKernel (y i+x i) (z j)):=by
  intro Φ
  let t:=fun i=>M*ell i
  let KP:=fun i j=>londonCoulombKernel (y i) (z j)
  let KE:=fun i j=>londonCoulombKernel (y i+x i) (z j)
  let SP:=fun i j=>londonSmearPair μ p.ζ (y i) (z j) (t i) (r j)
  let SE:=fun i j=>londonSmearPair μ p.ζ (y i+x i) (z j) (t i) (r j)
  have ht(i:S):0<t i:=mul_pos hM (hEll i)
  have hcap(v:E):p.ζ v≤p.B:=by simpa [Real.norm_of_nonneg (p.positive v)] using p.bound v
  obtain ⟨hNewton,hExterior⟩:=actual_london_radial_smear_newton μ hDim p.ζ p.g p.continuousζ p.continuousg p.derivative
      p.integrableζ p.integrableg p.mass p.positive p.Bnonnegative p.Cnonnegative p.bound p.gradbound p.supportζ p.supportg p.radial
  let Φj:=fun j v=>w j*londonSmearPotential μ p.ζ (z j) (r j) v
  let A:=fun j=>|w j| *(r j)⁻¹*(1+(8/3:ℝ)*p.B*μ.real (closedBall (0:E) 1))
  have hSum:Φ=fun x=>∑j,Φj j x:=by
    funext v
    exact actual_london_signed_potential_source_sum μ hDim p.ζ p.continuousζ p.integrableζ p.mass p.positive p.Bnonnegative hcap w z r hr Finset.univ v
  have hPhiC(j:J):Continuous (Φj j):=by
    have H:londonChargePotential μ (londonSignedDensity p.ζ w z r {j})=Φj j:=by
      funext v
      simpa [Φj] using actual_london_signed_potential_source_sum μ hDim p.ζ p.continuousζ p.integrableζ p.mass p.positive p.Bnonnegative hcap w z r hr {j} v
    rw [←H]
    exact (actual_london_signed_potential_field μ hDim p.ζ p.g p.continuousζ p.continuousg p.derivative p.integrableζ p.integrableg
      p.Bnonnegative p.Cnonnegative p.bound p.gradbound p.supportζ p.supportg w z r hr {j}).1
  have hBound(j:J)(v:E):|Φj j v|≤A j:=by
    have H:=actual_london_smear_potential_bound μ hDim p.ζ p.continuousζ.measurable p.integrableζ p.mass p.positive p.Bnonnegative hcap v (z j) (hr j)
    unfold Φj A
    rw [abs_mul,abs_of_nonneg H.2.1,mul_assoc]
    exact mul_le_mul_of_nonneg_left H.2.2 (abs_nonneg _)
  have hRead(i:S):londonPhysicalDefectPotential μ p.ζ Φ (t i) (y i) (x i)=∑j:J,w j*(SP i j-SE i j):=by
    rw [hSum,actual_london_source_sum_potential μ p.ζ Φj p.integrableζ hPhiC (ht i) A hBound]
    apply Finset.sum_congr rfl;intro j _
    unfold londonPhysicalDefectPotential Φj SP SE
    rw [actual_london_smoothed_signed_source_pair μ hDim p (y i) (z j) (ht i) (hr j),
      actual_london_smoothed_signed_source_pair μ hDim p (y i+x i) (z j) (ht i) (hr j)]
    ring
  have hCompare(i:S)(j:J):w j*(SP i j-SE i j)-(if j∈external then KP i j-SP i j else 0)≤w j*(KP i j-KE i j):=by
    have hy:=actual_london_newton_pair_comparison μ hDim p.ζ p.continuousζ p.integrableζ p.mass p.positive p.Bnonnegative hcap p.supportζ hNewton hExterior _ _ (hDistinctY i j) (ht i) (hr j)
    have hx:=actual_london_newton_pair_comparison μ hDim p.ζ p.continuousζ p.integrableζ p.mass p.positive p.Bnonnegative hcap p.supportζ hNewton hExterior _ _ (hDistinctX i j) (ht i) (hr j)
    by_cases hj:j∈external
    · rw [if_pos hj,(hExt j hj).2]
      have HX:SE i j≤KE i j:=hx.1
      linarith only [HX]
    · have hRemoteY:t i+r j≤dist (y i) (z j):=by unfold t;linarith only [hRemote i j hj,hEll i]
      have hRemoteX:t i+r j≤dist (y i+x i) (z j):=by
        have H:=dist_triangle (y i) (y i+x i) (z j)
        have HE:dist (y i) (y i+x i)=‖x i‖:=by
          rw [dist_comm,dist_eq_norm,show y i+x i-y i=x i by abel]
        unfold t
        rw [HE] at H
        linarith only [H,hRemote i j hj,hLoc i]
      have HY:SP i j=KP i j:=hy.2 hRemoteY
      have HX:SE i j=KE i j:=hx.2 hRemoteX
      rw [HY,HX,if_neg hj,sub_zero]
  have hLoss:(∑i:S,∑j:J,if j∈external then KP i j-SP i j else 0)≤(2/L)*(external.card:ℝ):=by
    have H:=actual_london_exterior_attraction_loss μ hDim p.ζ p.continuousζ p.integrableζ p.mass p.positive p.Bnonnegative hcap p.supportζ hNewton hExterior
      y (fun j:↥external=>z j) s t (mul_pos hM hL) hL hs ht hSep hSmall (fun i j=>hOut i j j.property)
    have hR:(∑i:S,∑j:J,if j∈external then KP i j-SP i j else 0)=
      ∑i:S,∑j:↥external,(londonCoulombKernel (y i) (z j)-londonSmearPair μ p.ζ (y i) (z j) (t i) (M*L)):=by
      apply Finset.sum_congr rfl;intro i _
      rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter]
      have hU:(Finset.univ:Finset J).subtype (fun j=>j∈external)=(Finset.univ:Finset ↥external):=by ext j;simp
      rw [hU]
      apply Finset.sum_congr rfl;intro j _
      simp [KP,SP,(hExt j j.property).1]
    rw [hR]
    simpa using H
  have H:=Finset.sum_le_sum (s:=(Finset.univ:Finset S)) (fun i _=>Finset.sum_le_sum (s:=(Finset.univ:Finset J)) (fun j _=>hCompare i j))
  simp_rw [Finset.sum_sub_distrib] at H
  change (∑i:S,londonPhysicalDefectPotential μ p.ζ Φ (t i) (y i) (x i))-_≤_
  simp_rw [hRead]
  linarith only [H,hLoss]

#print axioms actual_london_smoothed_signed_source_pair
#print axioms actual_london_point_neutral_defect_comparison
end
end LondonLower
