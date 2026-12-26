import LondonActualDefectLabels

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I] {J:Type*} [Fintype J] [DecidableEq J]

/-- Actual point-charge cross lower bound in the physical geometry.
One ionic nucleus per cell, a variable number of assigned electrons,
and distinct exterior electrons. No supplied cross-group estimate:
only the classical single radial Newton inequalities enter. -/
theorem actual_london_physical_defect_cross_lower
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(hζ:Continuous ζ)
    (hζint:Integrable ζ μ)(hMass:(∫z,ζ z ∂μ)=1)(hPos:∀z,0≤ζ z)
    {B:ℝ}(hB:0≤B)(hCap:∀z,ζ z≤B)
    (hSupp:∀z,1≤‖z‖→ζ z=0)
    (hNewton:∀(x y:E)(r:ℝ),0 < r → x ≠ y → londonSmearPotential μ ζ y r x≤londonCoulombKernel x y)
    (hExterior:∀(x y:E)(r:ℝ),0 < r → r ≤ dist x y → londonSmearPotential μ ζ y r x=londonCoulombKernel x y)
    (y:I→E)(z:J→E)(home:J→Option I)(s ell:I→ℝ){M U L:ℝ}(hM:0<M)(hU:0<U)(hL:0<L)
    (hs:∀i,0<s i)(hEll:∀i,0<ell i)
    (hsep:∀i k,i≠k→s i≤dist (y i) (y k))
    (hSmall:∀i,(M+1)*ell i≤s i/100)(hSmallExt:∀i,M*ell i+U≤s i/100)
    (hAssigned:∀j i,home j=some i→dist (z j) (y i)≤ell i)
    (hOut:∀j,home j=none→∀i,L/2≤dist (y i) (z j))
    (hDistinct:∀a b:I⊕J,a≠b→londonDefectLocation y z a≠londonDefectLocation y z b):
    let x:=londonDefectLocation y z
    let R:=londonDefectRadius home (fun i=>M*ell i) U
    londonCoulombEnergy μ (londonSignedDensity ζ londonDefectWeight x R Finset.univ)-
      (∑c:I⊕J,londonCoulombEnergy μ (londonSignedDensity ζ londonDefectWeight x R
        (Finset.univ.filter (fun a=>londonDefectCell home a=c))))-
      (2/L)*(Fintype.card {j:J//home j=none}:ℝ)≤
      londonDefectCross home (fun a b=>londonCoulombKernel (x a) (x b)):=by
  classical
  let x:=londonDefectLocation y z
  let R:=londonDefectRadius home (fun i=>M*ell i) U
  let K:=fun a b:I⊕J=>londonCoulombKernel (x a) (x b)
  let P:=fun a b:I⊕J=>londonSmearPair μ ζ (x a) (x b) (R a) (R b)
  change londonCoulombEnergy μ (londonSignedDensity ζ londonDefectWeight x R Finset.univ)-
    (∑c:I⊕J,londonCoulombEnergy μ (londonSignedDensity ζ londonDefectWeight x R
      (Finset.univ.filter (fun a=>londonDefectCell home a=c))))-
    (2/L)*(Fintype.card {j:J//home j=none}:ℝ)≤londonDefectCross home K
  have hRad(a:I⊕J):0<R a:=by
    cases a with
    | inl i=>exact mul_pos hM (hEll i)
    | inr j=>cases h:home j <;> simp [R,londonDefectRadius,h,hU,mul_pos hM (hEll _)]
  have hI(a b:I⊕J):= (actual_london_smear_pair_bound μ hDim ζ hζ hζint hMass hPos hB hCap (x a) (x b) (hRad a) (hRad b)).1
  have hK(a b:I⊕J):K a b=K b a:=by unfold K londonCoulombKernel;rw [norm_sub_rev]
  have hP(a b:I⊕J):P a b=P b a:=actual_london_smear_pair_symmetric μ ζ (x a) (x b) (R a) (R b)
  have hCmp(a b:I⊕J)(hne:a≠b):=actual_london_newton_pair_comparison μ hDim ζ hζ hζint hMass hPos
    hB hCap hSupp hNewton hExterior (x a) (x b) (hDistinct a b hne) (hRad a) (hRad b)
  have hNN(i k:I)(h:i≠k):P (Sum.inl i) (Sum.inl k)≤K (Sum.inl i) (Sum.inl k):=
    (hCmp _ _ (fun heq=>h (Sum.inl.inj heq))).1
  have hEE(j k:J)(h:londonDefectCell home (Sum.inr j)≠londonDefectCell home (Sum.inr k)):
      P (Sum.inr j) (Sum.inr k)≤K (Sum.inr j) (Sum.inr k):=
    (hCmp _ _ (fun eq=>h (congrArg (londonDefectCell home) eq))).1
  have hLocal(i k:I)(j:J)(hk:home j=some k)(hik:i≠k):P (Sum.inl i) (Sum.inr j)=K (Sum.inl i) (Sum.inr j):=by
    have hd:=actual_london_local_smear_separated y s ell M hs hsep hSmall i k hik
      (y i) (z j) (by rw [dist_self];exact (hEll i).le) (hAssigned j k hk)
    apply (hCmp (Sum.inl i) (Sum.inr j) (by simp)).2
    simpa [R,x,londonDefectRadius,londonDefectLocation,hk] using hd
  let d:=fun i:I=>fun j:J=>K (Sum.inl i) (Sum.inr j)-P (Sum.inl i) (Sum.inr j)
  have hEq(i:I)(j:J):
      (if home j≠some i then d i j else 0)=(if home j=none then d i j else 0):=by
    cases hk:home j with
    | none=>simp
    | some k=>
      by_cases h:k=i
      · simp [h]
      · have H:d i j=0:=sub_eq_zero.mpr (hLocal i k j hk (Ne.symm h)).symm
        simp [h,H]
  have hExt: (∑i:I,∑j:{j:J//home j=none},d i j)≤(2/L)*(Fintype.card {j:J//home j=none}:ℝ):=by
    have H:=actual_london_exterior_attraction_loss μ hDim ζ hζ hζint hMass hPos hB hCap
      hSupp hNewton hExterior y (fun j:{j:J//home j=none}=>z j) s (fun i=>M*ell i) hU hL
      hs (fun i=>mul_pos hM (hEll i)) hsep hSmallExt (fun i j=>hOut j j.property i)
    apply le_trans _ H
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp [d,K,P,x,R,londonDefectLocation,londonDefectRadius,j.property]
  have hLoss:(∑i:I,∑j:J,if home j≠some i then K (Sum.inl i) (Sum.inr j)-P (Sum.inl i) (Sum.inr j) else 0)≤
      (2/L)*(Fintype.card {j:J//home j=none}:ℝ):=by
    change (∑i:I,∑j:J,if home j≠some i then d i j else 0)≤_
    simp_rw [hEq,←Finset.sum_filter]
    simp_rw [←Finset.sum_subtype_eq_sum_filter]
    simpa using hExt
  have H:=actual_london_defect_cross_comparison home K P hK hP hNN hEE _ hLoss
  have hD:=actual_london_cross_group_charge_energy μ ζ londonDefectWeight x R (londonDefectCell home) hI
  rw [hD]
  exact H

#print axioms actual_london_physical_defect_cross_lower
end
end LondonLower
