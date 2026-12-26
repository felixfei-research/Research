import LondonActualAssignedDefectPointForms
import LondonActualMovingDefectFieldPaid
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S T I:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T][Fintype I][DecidableEq I]

/-- Actual defect--defect point-charge interaction and reserved
repulsion pay the genuine common smoothed charge energy on the
localized spatial wave, plus explicit per-ion and per-exterior errors.
All like/unlike charge terms are literal weighted Coulomb integrals.
The support geometry is needed only on nonzero wave positions. -/
theorem actual_london_assigned_defect_cross_paid (hDim:Module.finrank ℝ E=3)
    (p:LondonRadialNormalizedBlob μ)(y:I→E)(a:T→E)(home:T→Option I)(s ell:I→ℝ)
    {M L:ℝ}(hM:0<M)(hL:0<L)
    (hMbig:36*(1+(8/3:ℝ)*p.B*μ.real (closedBall (0:E) 1))≤M)
    (hs:∀i,0<s i)(hEll:∀i,L≤ell i)(hsep:∀i k,i≠k→s i≤dist (y i) (y k))
    (hSmall:∀i,(M+1)*ell i≤s i/100)(hSmallExt:∀i,M*ell i+M*L≤s i/100)
    (hIonic:∀i,londonIonicElectronCount home i≠1)
    (F:((S⊕T)→E)→ℝ)(hF:Continuous F)(hFS:HasCompactSupport F)
    (hAssigned:∀q,F q≠0→∀j i,home j=some i→dist (a j+q (Sum.inr j)) (y i)≤ell i)
    (hOut:∀q,F q≠0→∀j,home j=none→∀i,L/2≤dist (y i) (a j+q (Sum.inr j)))
    (hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3):
    let ν:=londonManyMeasure μ (S⊕T)
    let mass:=∫q:(S⊕T)→E,(F q)^2 ∂ν
    let z:=fun q:((S⊕T)→E)=>fun j:T=>a j+q (Sum.inr j)
    let loc:=fun q=>londonDefectLocation y (z q)
    let R:=londonDefectRadius home (fun i=>M*ell i) (M*L)
    let D:=fun q=>londonCoulombEnergy μ (londonSignedDensity p.ζ londonDefectWeight (loc q) R Finset.univ)
    let Cross:=fun q=>londonDefectCross home (fun b c=>londonCoulombKernel (loc q b) (loc q c))
    let Res:=fun i q=>londonIonicReservedRepulsion (z q) home i
    let C:=1+(8/3:ℝ)*p.B*μ.real (closedBall (0:E) 1)
    let err:=C/(M*L)*(∑i:I,|(londonIonicElectronCount home i:ℝ)-1|)+
      (C/(M*L)+2/L)*(Fintype.card {j:T//home j=none}:ℝ)
    Integrable (fun q=>D q*(F q)^2) ν ∧ Integrable (fun q=>Cross q*(F q)^2) ν ∧
    (∀i:I,Integrable (fun q=>Res i q*(F q)^2) ν) ∧
    (∫q:(S⊕T)→E,D q*(F q)^2 ∂ν)≤(∫q:(S⊕T)→E,Cross q*(F q)^2 ∂ν)+
      (∑i:I,∫q:(S⊕T)→E,Res i q*(F q)^2 ∂ν)+err*mass:=by
  intro ν mass z loc R D Cross Res C err
  have hFL:MemLp F 2 ν:=hF.memLp_of_hasCompactSupport hFS
  have hy(i k:I)(h:i≠k):y i≠y k:=by intro hh;have H:=hsep i k h;rw [hh,dist_self] at H;linarith only [H,hs i]
  have Hforms:=actual_london_assigned_defect_point_forms μ hDim F hF hFS y hy a
  have hEntry(i j:I⊕T):Integrable (fun q=>londonCoulombKernel (loc q i) (loc q j)*(F q)^2) ν:=Hforms.1 i j
  have hAE:∀ᵐq:(S⊕T)→E ∂ν,∀i j:I⊕T,i≠j→loc q i≠loc q j:=Hforms.2
  have hR(b:I⊕T):0<R b:=by
    cases b with
    | inl i=>exact mul_pos hM (hL.trans_le (hEll i))
    | inr j=>unfold R londonDefectRadius;cases h:home j <;> simp [h,mul_pos hM hL,mul_pos hM (hL.trans_le (hEll _))]
  have hCrossI:Integrable (fun q=>Cross q*(F q)^2) ν:=by
    unfold Cross londonDefectCross
    simp_rw [mul_assoc,Finset.sum_mul]
    -- pull the outer factor 1/2 outside the literal finite sum
    apply Integrable.const_mul
    apply integrable_finset_sum
    intro i _
    apply integrable_finset_sum
    intro j _
    by_cases h:londonDefectCell home i≠londonDefectCell home j
    · simp only [if_pos h,mul_assoc]
      simpa only [mul_assoc] using (hEntry i j).const_mul (londonDefectWeight i*londonDefectWeight j)
    · simp [h]
  have hResI(i:I):Integrable (fun q=>Res i q*(F q)^2) ν:=by
    unfold Res londonIonicReservedRepulsion
    simp_rw [mul_assoc,Finset.sum_mul]
    apply Integrable.const_mul
    apply integrable_finset_sum
    intro j _
    apply integrable_finset_sum
    intro k _
    exact hEntry (Sum.inr j) (Sum.inr k)
  obtain ⟨χ,gχ,G,hχ,hgc,hχD,hχ0,hχ1,hχin,hχout,hgIn,hgOut,hG,hGB⟩:=actual_london_compact_green_cutoff μ
  have hD0(q:(S⊕T)→E):0≤D q:=actual_london_blob_charge_energy_nonnegative μ hDim p (loc q) R londonDefectWeight hR hVolume
  have hPoint:∀ᵐq:(S⊕T)→E ∂ν,D q*(F q)^2≤Cross q*(F q)^2+(∑i:I,Res i q*(F q)^2)+err*(F q)^2:=by
    filter_upwards [hAE] with q hq
    by_cases hq0:F q=0
    · simp [hq0]
    have H:=actual_london_radial_ionic_green_lower μ hDim p.ζ p.g p.continuousζ p.continuousg p.derivative
      p.integrableζ p.integrableg p.mass p.positive p.Bnonnegative p.Cnonnegative p.bound p.gradbound p.supportζ p.supportg p.radial
      y (z q) home s ell hM hL hMbig hs hEll hsep hSmall hSmallExt (hAssigned q hq0) (hOut q hq0) hq hIonic
      χ gχ hχ hgc hχD hχ0 hχ1 hχin hχout hgIn hgOut hG hGB hVolume
    have hD:=H.2.2.2
    change D q≤Cross q+(∑i:I,Res i q)+C/(M*L)*(∑i:I,|(londonIonicElectronCount home i:ℝ)-1|)+
      (C/(M*L)+2/L)*(Fintype.card {j:T//home j=none}:ℝ) at hD
    have HH:=mul_le_mul_of_nonneg_right hD (sq_nonneg (F q))
    simp_rw [add_mul,Finset.sum_mul] at HH
    unfold err
    rw [add_mul]
    linarith only [HH]
  have hDM:Measurable D:=by
    have hloc(b:I⊕T):Measurable (fun q:((S⊕T)→E)=>loc q b):=by
      cases b with
      | inl i=>exact measurable_const
      | inr j=>exact measurable_const.add (measurable_pi_apply (Sum.inr j))
    exact (actual_london_moving_defect_measurable μ p.ζ p.continuousζ.measurable
      (fun b q=>loc q b) hloc R londonDefectWeight 1 (0:E)).2.2.1
  have hRight:Integrable (fun q=>Cross q*(F q)^2+(∑i:I,Res i q*(F q)^2)+err*(F q)^2) ν:=
    (hCrossI.add (integrable_finset_sum _ (fun i _=>hResI i))).add (hFL.integrable_sq.const_mul err)
  have hDI:Integrable (fun q=>D q*(F q)^2) ν:=by
    apply hRight.mono' (hDM.aestronglyMeasurable.mul hFL.integrable_sq.1)
    filter_upwards [hPoint] with q hq
    change |D q*(F q)^2|≤_
    rw [abs_of_nonneg (mul_nonneg (hD0 q) (sq_nonneg _))]
    exact hq
  refine ⟨hDI,hCrossI,hResI,?_⟩
  have H:=integral_mono_ae hDI hRight hPoint
  have HA:=integral_add hCrossI (integrable_finset_sum (μ:=ν) Finset.univ (fun i _=>hResI i))
  have HB:=integral_add (hCrossI.add (integrable_finset_sum (μ:=ν) Finset.univ (fun i _=>hResI i))) (hFL.integrable_sq.const_mul err)
  simp only [Pi.add_apply] at HA HB
  rw [HB,HA,integral_const_mul,integral_finset_sum _ (fun i _=>hResI i)] at H
  exact H
#print axioms actual_london_assigned_defect_cross_paid
end
end LondonLower
