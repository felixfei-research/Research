import SteklovParametricFitted
import SteklovActualFittedCollarCount
import SteklovActualClosedCollarAssembly
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
namespace SharpSteklov
namespace SteklovWindowMesh
set_option maxHeartbeats 3000000
theorem roof_span (C : SteklovWindowMesh) (K : DiameterAlignedBody) {H₀ t : ℝ}
    (hH : 0<H₀) (hWide : H₀≤K.actualMaximumWidth) (ht : 0<t)
    (hT : 0≤t/((1+8*C.η))-1/(2*C.depth H₀)) :
    let A := (t/((1+8*C.η))-1/(2*C.depth H₀))/Real.pi
    ∃ W : Submodule ℝ (Plane → ℝ),FiniteDimensional ℝ W ∧
      (∑ i ∈ C.good K.roof,C.rotatedLength K.roof i)*A-(C.m:ℝ)≤(Module.finrank ℝ W:ℝ) ∧
      (∀ u∈W,EuclideanWeakH1 (interior K.carrier) u ∧ ∃ L,LipschitzWith L u) ∧
      (∀ u∈W,u≠0 → K.actualSteklovProbeForm t u<0) ∧
      (∀ u∈W,u≠0 → ¬ u =ᵐ[(volume:Measure Plane).restrict (interior K.carrier)] (fun _ => 0)) ∧
      (∀ u∈W,∀ z∈K.carrier,z∉C.upper K H₀ → u z=0) := by
  classical
  let A := (t/((1+8*C.η))-1/(2*C.depth H₀))/Real.pi
  let Wn := C.good K.roof
  let S (i : Wn) := C.buffer K H₀ i.val
  let L (i : ℕ) := C.rotatedLength K.roof i
  have hCN : 0≤A := div_nonneg hT Real.pi_pos.le
  have hLocal (i : Wn) :
      ∃ W : Submodule ℝ (Plane → ℝ),FiniteDimensional ℝ W ∧
        L i*A-1≤(Module.finrank ℝ W:ℝ) ∧
        (∀ u∈W,EuclideanWeakH1 (interior K.carrier) u ∧ ∃ M,LipschitzWith M u) ∧
        (∀ u∈W,u≠0 → K.actualSteklovProbeForm t u<0) ∧
        (∀ u∈W,u≠0 → ¬ u =ᵐ[(volume:Measure Plane).restrict (interior K.carrier)] (fun _ => 0)) ∧
        (∀ u∈W,∀ z∈K.carrier,z∉S i → u z=0) := by
    obtain ⟨c,had,hLip,hFit,hTop,hRoof,hBuffer⟩ :=
      C.fitted_window K hH hWide i.property
    obtain ⟨V,hFin,hDim,hAdm,hNe,hQ,hSup⟩ :=
      K.actual_fitted_one_sided_D_collar_count (η := 2*C.η)
        had (C.depth_pos hH) (by have:=C.ηpos;positivity)
        (by linarith [C.ηsmall]) ht hLip hFit hTop hRoof
    refine ⟨V,hFin,?_,hAdm,hNe,hQ,?_⟩
    · have hA : (1:ℝ)+4*(2*C.η)=(1+8*C.η) := by ring
      rw [hA] at hDim
      simpa only [A,L,rotatedLength,mul_div_assoc] using hDim
    · intro u hu z hz hNS
      by_contra hVal
      obtain ⟨hX,hY⟩ := hSup u hu z hz hVal
      exact hNS (hBuffer z hX hY)
  choose V hFin hDim hAd hNeg hQ hSup using hLocal
  have hD : Pairwise fun i j : Wn => Disjoint (S i) (S j) := by
    intro i j hij
    exact C.buffer_pairwise K H₀ (fun h => hij (Subtype.ext h))
  obtain ⟨W,hWS,hWD,hWA,hWN,hWQ,hWB⟩ :=
    K.actual_closed_disjoint_collar_spaces_assemble t S V
      (fun i => C.buffer_closed K H₀ i.val) hD hFin
      (fun i u hu => ⟨(hAd i u hu).1,(hAd i u hu).2,hSup i u hu⟩) hNeg hQ
  have hL : (∑ i∈C.good K.roof,C.rotatedLength K.roof i)=∑ i : Wn,L i.val := by rw [Finset.sum_coe_sort]
  have hCard : (Fintype.card Wn:ℝ)≤(C.m:ℝ) := by
    rw [Fintype.card_coe]
    have e : Wn.card≤C.m:= (Finset.card_le_card (Finset.filter_subset
      (fun i => ¬ C.η < collarGridSpread K.roof C.e C.m i) (Finset.range C.m))).trans_eq (Finset.card_range C.m)
    exact_mod_cast e
  refine ⟨W,hWS,?_,hWA,hWN,hWQ,?_⟩
  · have hSum : (∑ i : Wn,(L i*A-1))≤∑ i : Wn,(Module.finrank ℝ (V i):ℝ) :=
      Finset.sum_le_sum (s := Finset.univ) fun i _ => hDim i
    rw [hWD,Nat.cast_sum]
    refine le_trans ?_ hSum
    rw [Finset.sum_sub_distrib,← Finset.sum_mul]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    rw [←hL]
    exact sub_le_sub le_rfl hCard
  · intro u hu z hz hZ
    exact hWB u hu z hz (fun i h => hZ h.2)

#print axioms SteklovWindowMesh.roof_span
end SteklovWindowMesh
end SharpSteklov
