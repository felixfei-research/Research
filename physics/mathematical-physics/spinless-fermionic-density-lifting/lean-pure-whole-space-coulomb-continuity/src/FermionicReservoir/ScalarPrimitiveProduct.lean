import FermionicReservoir.ScalarFiberSquareWeak

/-!
# Literal product law for recovered scalar local primitives

We use polarization of the genuine atomless primitive-square identity,
not an assumed Sobolev chain rule. The endpoint is the concrete real
local product, with derivative exactly the sum of the two real mixed
terms. This supplies the localization rule when the actual cosine grid
weight is represented by its explicit piecewise primitive.
-/

open Set MeasureTheory

namespace FermionicReservoir

private theorem primitiveLocal_intervalIntegrable {a : ℝ → ℝ}
    (ha : LocallyIntegrable a volume) (l r : ℝ) : IntervalIntegrable a volume l r := by
  rw [intervalIntegrable_iff]
  exact (ha.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc

private theorem continuous_mul_locallyIntegrable_interval {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : LocallyIntegrable g volume) (l r : ℝ) :
    IntervalIntegrable (fun t => f t * g t) volume l r := by
  rw [intervalIntegrable_iff]
  have hi := ((hg.integrableOn_isCompact isCompact_uIcc).mul_continuousOn
    hf.continuousOn isCompact_uIcc).mono_set (uIoc_subset_uIcc (a := l) (b := r))
  simpa only [mul_comm] using hi

/-- Polarized square identity for the two actual local primitives. -/
theorem shiftedPrimitive_product_increment (a b : ℝ → ℝ)
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume)
    (C D : ℝ) {l r : ℝ} (hlr : l ≤ r) :
    (weakLocalPrimitive a r+C)*(weakLocalPrimitive b r+D) -
      (weakLocalPrimitive a l+C)*(weakLocalPrimitive b l+D) =
    ∫ t in l..r, (weakLocalPrimitive a t+C)*b t + (weakLocalPrimitive b t+D)*a t := by
  let U (t : ℝ) := weakLocalPrimitive a t + C
  let V (t : ℝ) := weakLocalPrimitive b t + D
  have hUC : Continuous U := (weakLocalPrimitive_continuous ha).add continuous_const
  have hVC : Continuous V := (weakLocalPrimitive_continuous hb).add continuous_const
  have huAdd (t : ℝ) : weakLocalPrimitive (a+b) t+(C+D) = U t+V t := by
    change (∫ s in (0 : ℝ)..t, a s+b s)+(C+D) =
      ((∫ s in (0 : ℝ)..t, a s)+C)+((∫ s in (0 : ℝ)..t, b s)+D)
    rw [intervalIntegral.integral_add (primitiveLocal_intervalIntegrable ha 0 t)
      (primitiveLocal_intervalIntegrable hb 0 t)]
    ring
  have hsU : U r ^ 2-U l ^ 2 = ∫ t in l..r, 2*U t*a t :=
    shiftedPrimitive_square_increment a ha C hlr
  have hsV : V r ^ 2-V l ^ 2 = ∫ t in l..r, 2*V t*b t :=
    shiftedPrimitive_square_increment b hb D hlr
  have hsAll : (U r+V r)^2-(U l+V l)^2 = ∫ t in l..r, 2*(U t+V t)*(a t+b t) := by
    simpa only [huAdd, Pi.add_apply] using
      shiftedPrimitive_square_increment (a+b) (ha.add hb) (C+D) hlr
  have hU : IntervalIntegrable (fun t => 2*U t*a t) volume l r :=
    continuous_mul_locallyIntegrable_interval (continuous_const.mul hUC) ha l r
  have hV : IntervalIntegrable (fun t => 2*V t*b t) volume l r :=
    continuous_mul_locallyIntegrable_interval (continuous_const.mul hVC) hb l r
  have hUV : IntervalIntegrable (fun t => 2*(U t+V t)*(a t+b t)) volume l r :=
    continuous_mul_locallyIntegrable_interval (continuous_const.mul (hUC.add hVC)) (ha.add hb) l r
  have hPoint (t : ℝ) :
      U t*b t + V t*a t = (2*(U t+V t)*(a t+b t)-2*U t*a t-2*V t*b t)/2 := by ring
  change U r*V r-U l*V l = ∫ t in l..r, U t*b t+V t*a t
  simp_rw [hPoint]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hUV.sub hU) hV,
    intervalIntegral.integral_sub hUV hU, ← hsAll, ← hsU, ← hsV]
  ring

theorem shiftedPrimitive_product_is_localPrimitive (a b : ℝ → ℝ)
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume)
    (C D : ℝ) (t : ℝ) :
    (weakLocalPrimitive a t+C)*(weakLocalPrimitive b t+D) =
      C*D + weakLocalPrimitive (fun s =>
        (weakLocalPrimitive a s+C)*b s+(weakLocalPrimitive b s+D)*a s) t := by
  let U (s : ℝ) := weakLocalPrimitive a s+C
  let V (s : ℝ) := weakLocalPrimitive b s+D
  let j (s : ℝ) := U s*b s+V s*a s
  have hU0 : U 0 = C := by simp [U, weakLocalPrimitive]
  have hV0 : V 0 = D := by simp [V, weakLocalPrimitive]
  change U t*V t = C*D + ∫ s in (0:ℝ)..t, j s
  by_cases ht : 0 ≤ t
  · have hPt : U t*V t-U 0*V 0 = ∫ s in (0:ℝ)..t, j s :=
      shiftedPrimitive_product_increment a b ha hb C D ht
    rw [hU0, hV0] at hPt
    linarith only [hPt]
  · have hPt : U 0*V 0-U t*V t = ∫ s in t..(0:ℝ), j s :=
      shiftedPrimitive_product_increment a b ha hb C D (le_of_not_ge ht)
    rw [hU0, hV0] at hPt
    rw [intervalIntegral.integral_symm (f := j) t (0:ℝ)]
    linarith only [hPt]

end FermionicReservoir
