import SteklovNormalizationLimit
import Mathlib.Order.LiminfLimsup
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace SharpSteklov
set_option maxHeartbeats 3000000

theorem steklov_physical_eigenvalue_nonneg (K : ActualPlanarConvexBody) (n : ℕ) :
    0≤steklovPhysicalEigenvalue K.carrier n := by
  obtain ⟨B,F,p,q,hp,hq,hd,hFp,hFq,hB,hF⟩:=K.actual_diameter_normalization
  have H:=steklov_physical_similarity_covariance K B F hB hF n
  have h:=steklov_actual_eigenvalue_nonneg B n
  rw [H] at h
  exact nonneg_of_mul_nonneg_right h K.actual_diameter_positive

theorem steklov_nondegenerate_original_slope (K : ℕ→ActualPlanarConvexBody) (L : ActualPlanarConvexBody)
    (k : ℕ→ℕ) (hk : Tendsto k atTop atTop)
    (hD : Tendsto (fun n=>hausdorffDist (K n).carrier L.carrier) atTop (𝓝 0))
    {B : ℝ} (hB : Real.pi/steklovPerimeter L.carrier<B) :
    ∀ᶠ n in atTop,steklovPhysicalEigenvalue (K n).carrier (k n)/(k n:ℝ)<B := by
  by_contra! hNot
  have hFreq : ∃ᶠ n in atTop,B≤steklovPhysicalEigenvalue (K n).carrier (k n)/(k n:ℝ) := by
    rw [Filter.Frequently]
    simpa only [not_le] using hNot
  obtain ⟨ψ,hψ,hψB⟩:=extraction_of_frequently_atTop hFreq
  obtain ⟨φ,hφ,N,V,hN,hP,hScale⟩:=steklov_normalization_limit_subseq
    (fun n=>K (ψ n)) L (hD.comp hψ.tendsto_atTop)
  let d:=diam L.carrier
  have hd : 0<d:=L.actual_diameter_positive
  have hPpos : 0<steklovPerimeter L.carrier:=steklov_arbitrary_perimeter_pos L
  have H : Real.pi/steklovPerimeter V.carrier<d*B := by
    rw [hP]
    have H0 : Real.pi/(steklovPerimeter L.carrier/d)=d*(Real.pi/steklovPerimeter L.carrier) := by field_simp [hd.ne',hPpos.ne'] <;> ring
    rw [H0]
    exact mul_lt_mul_of_pos_left hB hd
  let C:=(Real.pi/steklovPerimeter V.carrier+d*B)/2
  have hC : Real.pi/steklovPerimeter V.carrier<C:=by unfold C;linarith
  have hC' : C<d*B:=by unfold C;linarith
  let k' n:=k (ψ (φ n))
  have hk' : Tendsto k' atTop atTop := hk.comp (hψ.tendsto_atTop.comp hφ.tendsto_atTop)
  have hRate:=steklov_nondegenerate_aligned_slope N V k' hk' hN hC
  have hDiam : Tendsto (fun n=>diam (K (ψ (φ n))).carrier) atTop (𝓝 d) :=
    (steklov_body_diam_tendsto K L hD).comp (hψ.tendsto_atTop.comp hφ.tendsto_atTop)
  have hDB := hDiam.mul_const B
  have hEv := (tendsto_order.1 hDB).1 C hC'
  have hBoth : ∀ᶠ (n : ℕ) in atTop,False := by
    filter_upwards [hRate,hEv] with n hn hDn
    have HS:=hScale n (k' n)
    change steklovActualEigenvalue (N n) (k' n)=diam (K (ψ (φ n))).carrier*steklovPhysicalEigenvalue (K (ψ (φ n))).carrier (k' n) at HS
    rw [HS,mul_div_assoc] at hn
    have H := hψB (φ n)
    change B≤steklovPhysicalEigenvalue (K (ψ (φ n))).carrier (k' n)/(k' n:ℝ) at H
    have H' := mul_le_mul_of_nonneg_left H (K (ψ (φ n))).actual_diameter_positive.le
    exact (not_lt_of_ge (hDn.le.trans H')) hn
  obtain ⟨n,hn⟩:=eventually_atTop.1 hBoth; exact hn n le_rfl

theorem steklov_original_nondegenerate_limsup (K : ℕ→ActualPlanarConvexBody) (L : ActualPlanarConvexBody)
    (k : ℕ→ℕ) (hk : Tendsto k atTop atTop)
    (hD : Tendsto (fun n=>hausdorffDist (K n).carrier L.carrier) atTop (𝓝 0)) :
    limsup (fun n=>steklovPhysicalEigenvalue (K n).carrier (k n)/(k n:ℝ)) atTop≤Real.pi/steklovPerimeter L.carrier := by
  let u n:=steklovPhysicalEigenvalue (K n).carrier (k n)/(k n:ℝ)
  have hc : (atTop:Filter ℕ).IsCoboundedUnder (·≤·) u :=
    isCoboundedUnder_le_of_le _ (fun n=>div_nonneg (steklov_physical_eigenvalue_nonneg (K n) _) (Nat.cast_nonneg _))
  have hb : (atTop:Filter ℕ).IsBoundedUnder (·≤·) u := isBoundedUnder_of_eventually_le
    ((steklov_nondegenerate_original_slope K L k hk hD (show Real.pi/steklovPerimeter L.carrier<Real.pi/steklovPerimeter L.carrier+1 by linarith)).mono
      (fun _ h=>h.le))
  exact (limsup_le_iff hc hb).mpr (fun B hB=>steklov_nondegenerate_original_slope K L k hk hD hB)
#print axioms steklov_original_nondegenerate_limsup
end SharpSteklov
