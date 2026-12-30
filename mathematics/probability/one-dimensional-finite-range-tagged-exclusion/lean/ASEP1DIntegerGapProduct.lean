import ASEP1DGapInfiniteProduct
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def gapIndexEquiv:ℤ≃Sum ℕ ℕ where
  toFun:=fun j=>match j with | .ofNat n=>.inl n | .negSucc n=>.inr n
  invFun:=Sum.elim Int.ofNat Int.negSucc
  left_inv:=by intro j;cases j <;> rfl
  right_inv:=by intro j;cases j <;> rfl
def gapSequence (η:ℤ→Bool):ℤ→ℕ:=fun j=>gapPair η (gapIndexEquiv j)
def gapIntegerMeasure (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):Measure (ℤ→ℕ):=
  Measure.infinitePi (fun _ : ℤ=>geometricPalmMeasure ρ hρ hρ1)
theorem gapInteger_reindex (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    Measure.map (fun g:Sum ℕ ℕ→ℕ=>fun j:ℤ=>g (gapIndexEquiv j)) (gapInfiniteMeasure ρ hρ hρ1)=gapIntegerMeasure ρ hρ hρ1:=by
  apply Measure.eq_infinitePi
  intro S A hA
  let e:=gapIndexEquiv
  let T:=S.map e.toEmbedding
  let B:=fun i:Sum ℕ ℕ=>A (e.symm i)
  have hB:∀i∈T,MeasurableSet (B i):=by
    intro i hi;obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hi;simpa [B] using hA j hj
  have hM:Measurable (fun g:Sum ℕ ℕ→ℕ=>fun j:ℤ=>g (e j)):=measurable_pi_lambda _ fun _=>measurable_pi_apply _
  rw [Measure.map_apply hM (MeasurableSet.pi S.finite_toSet.countable (fun i hi=>hA i hi))]
  have he:(fun g:Sum ℕ ℕ→ℕ=>fun j:ℤ=>g (e j))⁻¹' ((↑S:Set ℤ).pi A)=(↑T:Set (Sum ℕ ℕ)).pi B:=by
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
  unfold gapInfiniteMeasure
  rw [Measure.infinitePi_pi _ hB]
  unfold T
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro j hj
  change geometricPalmMeasure ρ hρ hρ1 (A (e.symm (e j)))=_
  rw [e.symm_apply_apply]
theorem gapSequence_measurable:Measurable gapSequence:=
  measurable_pi_lambda _ fun i=>(measurable_pi_apply (gapIndexEquiv i)).comp gapPair_measurable
theorem gapSequence_product (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    Measure.map gapSequence (palmMeasure ρ hρ hρ1)=gapIntegerMeasure ρ hρ hρ1:=by
  let f:=fun g:Sum ℕ ℕ→ℕ=>fun j:ℤ=>g (gapIndexEquiv j)
  have hf:Measurable f:=measurable_pi_lambda _ fun _=>measurable_pi_apply _
  change Measure.map (f∘gapPair) _=_
  rw [←Measure.map_map hf gapPair_measurable,gapPair_infinite_product]
  exact gapInteger_reindex ρ hρ hρ1
theorem actualGapSequence_product (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (t:NNReal):
    Measure.map (fun a=>gapSequence (envAt S a t)) (pathLaw S ρ hρ hρ1 p hp)=gapIntegerMeasure ρ hρ hρ1:=by
  change Measure.map (gapSequence ∘ (fun a=>envAt S a t)) (pathLaw S ρ hρ hρ1 p hp)=_
  rw [←Measure.map_map gapSequence_measurable (envAt_measurable S t),envAt_stationary S hS ρ hρ hρ1 p hp t,gapSequence_product]
#print axioms gapInteger_reindex
#print axioms gapSequence_measurable
#print axioms gapSequence_product
#print axioms actualGapSequence_product
end
end ASEP1D
