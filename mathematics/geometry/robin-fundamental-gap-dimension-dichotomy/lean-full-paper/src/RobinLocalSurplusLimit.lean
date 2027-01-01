import RobinSurplusLimitScalar
import RobinLocalizedEndpointL2
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
local instance : DecidablePred (fun P:Prop=>P) := Classical.propDecidable
open SharpSteklov RobinInterval
set_option maxHeartbeats 2300000
theorem local_surplus_limit (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (u:∀ n,H1 (alignedRobinRegion (K n))) {l t C G R:ℝ} (hlt:l≤t) (hC:0≤C) (hG:0≤G) (hR:0≤R)
    {g:ℝ→ℝ} (hg:Measurable g) (hgL:MemLp g 2 volume) (hGb:∀ x,|g x|≤G) (hSupp:∀ x∉Icc l t,g x=0)
    (hW:∀ n x,x∈Icc l t→1/2≤localizedWidth (K n) (β n) (hβ n) x)
    (hSlope:∀ n i,∀ᵐ x ∂(volume:Measure ℝ),x∈Icc l t→|localizedGraphSlope (K n) (β n) (hβ n) i x|≤C)
    (hTrace:∀ n,β n*(alignedThickness (K n))^2*‖H1Trace (alignedRobinCentered (K n)) (u n)‖^2≤R)
    (a L p:ℝ)
    (hP:Tendsto (fun n=>β n*alignedThickness (K n)) atTop (𝓝 p) ∨ Tendsto (fun n=>β n*alignedThickness (K n)) atTop atTop)
    (hp:0≤p)
    (hρ:Tendsto (fun n=>alignedThickness (K n)/alignedLocalizationRadius (K n) (β n)) atTop (𝓝 0))
    (hD:∀ i,∀ᵐ x ∂(volume:Measure ℝ),x∈Icc l t→Tendsto (fun n=>localizedGraphSlope (K n) (β n) (hβ n) i x) atTop (𝓝 a))
    (hWLim:∀ x∈Icc l t,Tendsto (fun n=>localizedWidth (K n) (β n) (hβ n) x) atTop (𝓝 1))
    (hS:∀ x∈Icc l t,∀ᶠ n in atTop,x∈localizedProjection (K n) (β n) (hβ n))
    (hGTrace:Tendsto (fun n=>(∫ x,g x*localizedEndpointTrace (K n) (β n) (hβ n) (u n) 0 x)+
      (∫ x,g x*localizedEndpointTrace (K n) (β n) (hβ n) (u n) 1 x)) atTop (𝓝 L)) :
    Tendsto (fun n=>(∫ x,localizedSurplusWeight (K n) (β n) (hβ n) 0 g x*localizedEndpointTrace (K n) (β n) (hβ n) (u n) 0 x)+
      (∫ x,localizedSurplusWeight (K n) (β n) (hβ n) 1 g x*localizedEndpointTrace (K n) (β n) (hβ n) (u n) 1 x))
      atTop (𝓝 (if Tendsto (fun n=>β n*alignedThickness (K n)) atTop (𝓝 p) then p*(a^2/2)*cos (evenRoot (p/2))*L else 0)) := by
  classical
  let P (n:ℕ):=β n*alignedThickness (K n)
  have hP0 (n:ℕ):0<P n:=mul_pos (hβ n) (aligned_thickness_spec (K n)).2.1
  let T (n:ℕ) (i:Fin 2):=(localized_endpoint_memLp (K n) (hβ n) (u n) i).toLp (localizedEndpointTrace (K n) (β n) (hβ n) (u n) i)
  have hT (n:ℕ) (i:Fin 2):P n*‖T n i‖^2≤R:=by
    have H:=localized_endpoint_pair_norm (K n) (hβ n) (u n)
    have H':‖T n i‖^2≤alignedThickness (K n)*‖H1Trace (alignedRobinCentered (K n)) (u n)‖^2:=by
      change ‖T n 0‖^2+‖T n 1‖^2≤_ at H
      fin_cases i
      · exact (le_add_of_nonneg_right (sq_nonneg ‖T n 1‖)).trans H
      · exact (le_add_of_nonneg_left (sq_nonneg ‖T n 0‖)).trans H
    have h:=mul_le_mul_of_nonneg_left H' (hP0 n).le
    unfold P at h
    nlinarith only [h,hTrace n]
  have hTL (n:ℕ) (i:Fin 2):(T n i:ℝ→ℝ)=ᵐ[volume] localizedEndpointTrace (K n) (β n) (hβ n) (u n) i:=
    (localized_endpoint_memLp (K n) (hβ n) (u n) i).coeFn_toLp
  have H (n:ℕ) (i:Fin 2):=localized_surplus_weight_L2 (K n) (hβ n) hlt hC hG i hg hGb hSupp (hW n) (hSlope n i)
  let B (n:ℕ) (i:Fin 2):=(H n i).choose.toLp (localizedSurplusWeight (K n) (β n) (hβ n) i g)
  have hBL (n:ℕ) (i:Fin 2):(B n i:ℝ→ℝ)=ᵐ[volume] localizedSurplusWeight (K n) (β n) (hβ n) i g:=(H n i).choose.coeFn_toLp
  have hEq (n:ℕ) (i:Fin 2):(∫ x,B n i x*T n i x)=∫ x,localizedSurplusWeight (K n) (β n) (hβ n) i g x*localizedEndpointTrace (K n) (β n) (hβ n) (u n) i x:=by
    apply integral_congr_ae;filter_upwards [hBL n i,hTL n i] with x hb ht;rw [hb,ht]
  have hG' (n:ℕ) (i:Fin 2):(∫ x,hgL.toLp g x*T n i x)=∫ x,g x*localizedEndpointTrace (K n) (β n) (hβ n) (u n) i x:=by
    apply integral_congr_ae;filter_upwards [hgL.coeFn_toLp,hTL n i] with x hb ht;rw [hb,ht]
  have hGT:Tendsto (fun n=>(∫ x,hgL.toLp g x*T n 0 x)+(∫ x,hgL.toLp g x*T n 1 x)) atTop (𝓝 L):=by simpa only [hG'] using hGTrace
  by_cases hLim:Tendsto P atTop (𝓝 p)
  · rw [if_pos (show Tendsto (fun n=>β n*alignedThickness (K n)) atTop (𝓝 p) from hLim)]
    by_cases hPos:0<p
    · have hBT (i:Fin 2):Tendsto (fun n=>B n i) atTop (𝓝 ((p*(a^2/2)*cos (evenRoot (p/2)))•hgL.toLp g)):=by
        obtain ⟨B',hB',hBT⟩:=localized_surplus_weights_finite_strong K β hβ i hlt hC hG hg hgL hGb hSupp hLim hρ (hD i) hW hWLim hS (fun n=>hSlope n i)
        have hE (n:ℕ):B' n=B n i:=Lp.ext ((hB' n).trans (hBL n i).symm)
        exact hBT.congr hE
      simpa only [hEq] using surplus_integral_finite_positive hP0 hPos hLim T B (hgL.toLp g) hR hT hBT hGT
    · have hp':p=0:=le_antisymm (le_of_not_gt hPos) hp
      let M:=C^2/2*G*sqrt (t-l)*max 1 (4*(1+π/2))
      have hM:0≤M:=by unfold M;positivity
      have hBN (n:ℕ) (i:Fin 2):‖B n i‖≤M*P n ∧ ‖B n i‖≤M:=by
        have H':=(H n i).choose_spec
        change ‖B n i‖≤(C^2/2*G*sqrt (t-l))*P n ∧ ‖B n i‖≤(C^2/2*G*sqrt (t-l))*(4*(1+π/2)) at H'
        refine ⟨H'.1.trans (mul_le_mul_of_nonneg_right (show C^2/2*G*sqrt (t-l)≤M from ?_) (hP0 n).le),H'.2.trans ?_⟩
        · unfold M; exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
        · unfold M;gcongr;exact le_max_right _ _
      rw [hp',zero_mul,zero_mul,zero_mul]
      exact (surplus_integrals_extreme hP0 T B hR hM hT hBN (Or.inl (hp' ▸ hLim))).congr (fun n=>by rw [hEq,hEq])
  · rw [if_neg (show ¬Tendsto (fun n=>β n*alignedThickness (K n)) atTop (𝓝 p) from hLim)]
    have hinfty:Tendsto P atTop atTop:=hP.resolve_left hLim
    let M:=C^2/2*G*sqrt (t-l)*max 1 (4*(1+π/2))
    have hM:0≤M:=by unfold M;positivity
    have hBN (n:ℕ) (i:Fin 2):‖B n i‖≤M*P n ∧ ‖B n i‖≤M:=by
      have H':=(H n i).choose_spec
      change ‖B n i‖≤(C^2/2*G*sqrt (t-l))*P n ∧ ‖B n i‖≤(C^2/2*G*sqrt (t-l))*(4*(1+π/2)) at H'
      refine ⟨H'.1.trans (mul_le_mul_of_nonneg_right (show C^2/2*G*sqrt (t-l)≤M from ?_) (hP0 n).le),H'.2.trans ?_⟩
      · unfold M; exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
      · unfold M;gcongr;exact le_max_right _ _
    exact (surplus_integrals_extreme hP0 T B hR hM hT hBN (Or.inr hinfty)).congr (fun n=>by rw [hEq,hEq])
#print axioms local_surplus_limit
end RobinFull
