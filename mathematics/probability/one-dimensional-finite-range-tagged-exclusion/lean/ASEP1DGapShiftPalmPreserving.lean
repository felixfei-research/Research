import ASEP1DGapCoordinateDecode
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
theorem gapInteger_shift (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (k:ℤ):
    Measure.map (fun g:ℤ→ℕ=>fun j:ℤ=>g ((k+j))) (gapIntegerMeasure ρ hρ hρ1)=gapIntegerMeasure ρ hρ hρ1:=by
  apply Measure.eq_infinitePi
  intro S A hA
  let e:ℤ≃ℤ:=⟨fun j=>k+j,fun j=>j-k,by intro j;change k+j-k=j;omega,by intro j;change k+(j-k)=j;omega⟩
  let T:=S.map e.toEmbedding
  let B:=fun i:ℤ=>A (e.symm i)
  have hB:∀i∈T,MeasurableSet (B i):=by
    intro i hi;obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hi;simpa [B] using hA j hj
  have hM:Measurable (fun g:ℤ→ℕ=>fun j:ℤ=>g (e j)):=measurable_pi_lambda _ fun _=>measurable_pi_apply _
  change Measure.map (fun g:ℤ→ℕ=>fun j:ℤ=>g (e j)) (gapIntegerMeasure ρ hρ hρ1) _ = _
  rw [Measure.map_apply hM (MeasurableSet.pi S.finite_toSet.countable (fun i hi=>hA i hi))]
  have he:(fun g:ℤ→ℕ=>fun j:ℤ=>g (e j))⁻¹' ((↑S:Set ℤ).pi A)=(↑T:Set (ℤ)).pi B:=by
    ext g
    simp only [Set.mem_preimage,Set.mem_pi,Finset.mem_coe]
    constructor
    · intro H i hi
      obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hi
      change g (e j)∈A (e.symm (e j))
      rw [e.symm_apply_apply]
      exact H j hj
    · intro H j hj
      have HH:=H (e j) (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
      change g (e j)∈A (e.symm (e j)) at HH
      rw [e.symm_apply_apply] at HH
      exact HH
  rw [he]
  unfold gapIntegerMeasure
  rw [Measure.infinitePi_pi _ hB]
  unfold T
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro j hj
  change geometricPalmMeasure ρ hρ hρ1 (A (e.symm (e j)))=_
  rw [e.symm_apply_apply]

theorem gapDecode_pushforward (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    Measure.map gapDecode (gapIntegerMeasure ρ hρ hρ1)=palmMeasure ρ hρ hρ1:=by
  rw [←gapSequence_product ρ hρ hρ1,Measure.map_map gapDecode_measurable gapSequence_measurable]
  have H:gapDecode∘gapSequence=ᵐ[palmMeasure ρ hρ hρ1] id:=by
    filter_upwards [ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η hr hl
    exact gapDecode_encode η hr hl
  rw [Measure.map_congr H,Measure.map_id]
theorem orderReroot_preservesPalm (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (k:ℤ):
    Measure.map (fun η=>orderReroot η k) (palmMeasure ρ hρ hρ1)=palmMeasure ρ hρ hρ1:=by
  let f:=fun g:ℤ→ℕ=>fun j:ℤ=>g (k+j)
  have hf:Measurable f:=measurable_pi_lambda _ fun _=>measurable_pi_apply _
  have he:(fun η=>orderReroot η k)=ᵐ[palmMeasure ρ hρ hρ1] (gapDecode∘f∘gapSequence):=by
    filter_upwards [ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η hr hl
    have hGap:gapSequence (orderReroot η k)=f (gapSequence η):=funext fun j=>gapSequence_reroot η k j hr hl
    change orderReroot η k=gapDecode (f (gapSequence η))
    rw [←hGap]
    exact (gapDecode_encode _ (orderReroot_unboundedRight η k hr hl) (orderReroot_unboundedLeft η k hr hl)).symm
  rw [Measure.map_congr he,←Measure.map_map gapDecode_measurable (hf.comp gapSequence_measurable),←Measure.map_map hf gapSequence_measurable,gapSequence_product]
  rw [gapInteger_shift, gapDecode_pushforward]
#print axioms gapInteger_shift
#print axioms gapDecode_pushforward
#print axioms orderReroot_preservesPalm
end
end ASEP1D
