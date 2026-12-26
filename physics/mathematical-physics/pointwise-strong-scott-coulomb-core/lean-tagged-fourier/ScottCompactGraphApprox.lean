import ScottTagGrowingCore

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace Topology BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A common finite-volume support converts actual L² control to L¹
control, including for an almost-everywhere supported Hilbert-valued
function. This makes the compact-cutoff graph approximation hypothesis
usable directly with strong H² approximation. -/
theorem compact_l2_l1 (G:Space→H)(B:Set Space)(hB:MeasurableSet B)(hV:volume B≠∞)
    (hL:MemLp G 2 volume)(hSupp:∀ᵐ x ∂volume, x∉B→G x=0):
    Integrable G ∧ (∫ x:Space,‖G x‖)≤Real.sqrt (volume B).toReal * Real.sqrt (∫ x:Space,‖G x‖^2) :=by
  let b:Space→ℝ:=B.indicator (fun _=>1)
  have hb:MemLp b 2 volume:=memLp_indicator_const 2 hB 1 (Or.inr hV)
  have hb0:∀ x,b x≥0:=fun x=>by by_cases h:x∈B <;> simp [b,h]
  have hprod:MemLp (fun x=>‖G x‖ * b x) 1 volume:=hb.mul' hL.norm
  have hInt:=memLp_one_iff_integrable.mp hprod
  have hEq:(fun x=>‖G x‖ * b x)=ᵐ[volume] fun x=>‖G x‖:=by
    filter_upwards [hSupp] with x hx
    by_cases h:x∈B
    · simp [b,h]
    · simp [b,h,hx h]
  have hn:Integrable (fun x=>‖G x‖):=hInt.congr hEq
  have hI:Integrable G:=(integrable_norm_iff hL.1).mp hn
  refine ⟨hI,?_⟩
  have hb2:(∫ x:Space,b x^2)=(volume B).toReal:=by
    have hh:(fun x:Space=>b x^2)=b:=by
      funext x
      by_cases h:x∈B <;> simp [b,h]
    rw [hh]
    exact integral_indicator_one hB
  calc
    _=∫ x:Space,‖G x‖*b x:=(integral_congr_ae hEq).symm
    _≤Real.sqrt (∫ x:Space,‖G x‖^2)*Real.sqrt (∫ x:Space,b x^2):=
      real_L2_product_bound _ _ hL.norm hb (fun _=>norm_nonneg _) hb0
    _=_:=by rw [hb2,mul_comm]

theorem integrals_l1_tendsto_from_compact_l2 (G:Space→H)(seq:ℕ→Space→H)(B:Set Space)
    (hB:MeasurableSet B)(hV:volume B≠∞)
    (hG:MemLp G 2 volume)(hSeq:∀ n,MemLp (seq n) 2 volume)
    (hSupp:∀ᵐ x ∂volume,x∉B→G x=0)
    (hSeqSupp:∀ n,∀ᵐ x ∂volume,x∉B→seq n x=0)
    (hErr:Tendsto (fun n=>∫ x:Space,‖seq n x-G x‖^2) atTop (𝓝 0)):
    Tendsto (fun n=>∫ x:Space,‖seq n x-G x‖) atTop (𝓝 0) :=by
  have H:∀ n,(∫ x:Space,‖seq n x-G x‖)≤
      Real.sqrt (volume B).toReal*Real.sqrt (∫ x:Space,‖seq n x-G x‖^2):=by
    intro n
    have hS:∀ᵐ x ∂volume,x∉B→seq n x-G x=0:=by
      filter_upwards [hSupp,hSeqSupp n] with x h1 h2
      intro hx
      rw [h1 hx,h2 hx,sub_zero]
    exact (compact_l2_l1 (fun x=>seq n x-G x) B hB hV ((hSeq n).sub hG) hS).2
  apply squeeze_zero (fun _=>integral_nonneg fun _=>norm_nonneg _) H
  have h:=tendsto_const_nhds (x:=Real.sqrt (volume B).toReal) |>.mul ((Real.continuous_sqrt.continuousAt).tendsto.comp hErr)
  simpa using h

/-- Supply the actual physical tag theorem from a bounded-support L²
graph approximation, with no L¹ regularity or Fourier identity supplied.
Smooth-graph approximation itself remains explicit. -/
theorem tag_density_from_compact_l2_graph (d:Space→ℝ){K M:ℝ}
    (G T:Space→H)(seq:ℕ→Space→H)(B:Set Space)(hB:MeasurableSet B)(hV:volume B≠∞)
    (hGL:MemLp G 2 volume)(hTL:MemLp T 2 volume)
    (hC:∀ n,ContDiff ℝ 2 (seq n))(hS:∀ n,HasCompactSupport (seq n))
    (hLSeq:∀ n,MemLp (seq n) 2 volume)(hLSeqT:∀ n,MemLp (negLap (seq n)) 2 volume)
    (hGS:∀ᵐ x ∂volume,x∉B→G x=0)(hTS:∀ᵐ x ∂volume,x∉B→T x=0)
    (hSeqS:∀ n,∀ᵐ x ∂volume,x∉B→seq n x=0)
    (hSeqTS:∀ n,∀ᵐ x ∂volume,x∉B→negLap (seq n) x=0)
    (hErr:Tendsto (fun n=>∫ x:Space,‖seq n x-G x‖^2) atTop (𝓝 0))
    (hTErr:Tendsto (fun n=>∫ x:Space,‖negLap (seq n) x-T x‖^2) atTop (𝓝 0))
    (hEnergy:(∫ x:Space,‖G x‖^2)≤K*M)(hTEnergy:(∫ x:Space,‖T x‖^2)≤K*M)
    (hCont:ContinuousOn d (ball (0:Space) 1))
    (hRep:d=ᵐ[volume.restrict (ball (0:Space) 1)] (fun x=>‖G x‖^2)):
    TagDensityCell (H:=H) d K M :=by
  refine ⟨G,T,seq,(compact_l2_l1 G B hB hV hGL hGS).1,hGL,
    (compact_l2_l1 T B hB hV hTL hTS).1,hTL,hC,hS,?_,?_,hEnergy,hTEnergy,hCont,hRep⟩
  · exact integrals_l1_tendsto_from_compact_l2 G seq B hB hV hGL hLSeq hGS hSeqS hErr
  · exact integrals_l1_tendsto_from_compact_l2 T (fun n=>negLap (seq n)) B hB hV hTL hLSeqT hTS hSeqTS hTErr

end
end ScottFourier
#print axioms ScottFourier.compact_l2_l1
#print axioms ScottFourier.integrals_l1_tendsto_from_compact_l2
#print axioms ScottFourier.tag_density_from_compact_l2_graph
