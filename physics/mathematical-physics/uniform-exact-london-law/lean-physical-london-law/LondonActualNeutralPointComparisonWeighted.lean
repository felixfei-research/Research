import LondonActualPointNeutralDefectComparison
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J S T:Type*}[Fintype J][DecidableEq J][Fintype S][DecidableEq S][Fintype T][DecidableEq T]

/-- The true pointwise neutral-defect comparison weighted by the
actual localized wave. On zero fibers the geometry need not hold. -/
theorem actual_london_neutral_point_comparison_weighted (hDim:Module.finrank ℝ E=3)
    (p:LondonRadialNormalizedBlob μ)(external:Finset J)
    (z:J→(T→E)→E)
    (r w:J→ℝ)(hr:∀j,0<r j)
    (y:S→E)(s ell:S→ℝ){L M:ℝ}(hL:0<L)(hM:0<M)(hs:∀i,0<s i)
    (hEll:∀i,0<ell i)(hSep:∀i k,i≠k→s i≤dist (y i) (y k))
    (hSmall:∀i,M*ell i+M*L≤s i/100)
    (hExt:∀j∈external,r j=M*L ∧ w j= -1)
    (F:((S⊕T)→E)→ℝ)
    (hLoc:∀q i,ell i≤‖q (Sum.inl i)‖→F q=0)
    (hRemote:∀v:T→E,(∀x:S→E,londonNeutralSpectatorSlice F v x=0)∨
      (∀i j,j∉external → r j+M*ell i+ell i≤dist (y i) (z j v)))
    (hOut:∀v:T→E,(∀x:S→E,londonNeutralSpectatorSlice F v x=0)∨
      (∀i j,j∈external→L/2≤dist (y i) (z j v)))
    (q:(S⊕T)→E)
    (hq:∀i:S,∀j:J,y i+q (Sum.inl i)≠z j ((londonNeutralSpectatorSplit (E:=E) S T) q).2):
    let sp:=londonNeutralSpectatorSplit (E:=E) S T
    let Φ:=fun v:T→E=>londonChargePotential μ (londonSignedDensity p.ζ w (fun j=>z j v) r Finset.univ)
    let W:=fun i q=>londonPhysicalDefectPotential μ p.ζ (Φ (sp q).2) (M*ell i) (y i) (q (Sum.inl i))
    let V:=fun i j q=>w j*(londonCoulombKernel (y i) (z j (sp q).2)-
      londonCoulombKernel (y i+q (Sum.inl i)) (z j (sp q).2))
    (∑i:S,W i q*(F q)^2)-(2/L)*(external.card:ℝ)*(F q)^2≤∑i:S,∑j:J,V i j q*(F q)^2:=by
  intro sp Φ W V
  by_cases hn:F q=0
  · simp [hn]
  let v:=(sp q).2
  have hNotZero:¬(∀x:S→E,londonNeutralSpectatorSlice F v x=0):=by
    intro H
    have Hq:=H (sp q).1
    unfold londonNeutralSpectatorSlice v at Hq
    have hE:((londonNeutralSpectatorSplit (E:=E) S T).symm ((sp q).1,(sp q).2))=q:=sp.symm_apply_apply q
    rw [hE] at Hq
    exact hn Hq
  have hGeo:∀i j,j∉external → r j+M*ell i+ell i≤dist (y i) (z j v):=(hRemote v).resolve_left hNotZero
  have hO:∀i j,j∈external→L/2≤dist (y i) (z j v):=(hOut v).resolve_left hNotZero
  have hDY(i:S)(j:J):y i≠z j v:=by
    intro H
    by_cases hj:j∈external
    · have HH:=hO i j hj;rw [H,dist_self] at HH;linarith only [HH,hL]
    · have HH:=hGeo i j hj;rw [H,dist_self] at HH
      linarith only [HH,hr j,mul_pos hM (hEll i),hEll i]
  have hLQ(i:S):‖q (Sum.inl i)‖≤ell i:=le_of_lt (lt_of_not_ge (fun h=>hn (hLoc q i h)))
  have H:=actual_london_point_neutral_defect_comparison μ hDim p external (fun j=>z j v) r w hr
    y (fun i=>q (Sum.inl i)) s ell hL hM hs hEll hSep hSmall hLQ hGeo hExt hO hDY hq
  change (∑i:S,W i q)-(2/L)*(external.card:ℝ)≤∑i:S,∑j:J,V i j q at H
  have HH:=mul_le_mul_of_nonneg_right H (sq_nonneg (F q))
  simp_rw [sub_mul,Finset.sum_mul] at HH
  exact HH
#print axioms actual_london_neutral_point_comparison_weighted
end
end LondonLower
