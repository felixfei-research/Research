import ASEP1DHeightAffineGridComparison
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
def heightOffCharacteristicDifference (S:Finset ℤ) (p:ℤ→ℝ) (ρ v:ℝ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  actualCenteredHeight S ρ p a ⌊v*t⌋ t-actualCenteredHeight S ρ p a ⌊(v-heightCharacteristic S ρ p)*t⌋ 0
theorem heightOffCharacteristic_gridMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K):
    ∃C:ℝ,0<C∧∀(N ell:ℕ) (hN:0<N) (hell:0<ell) (hZell:∀z∈S,|z|≤(ell:ℤ)) (v:ℝ) (T:NNReal)
      (R:ℤ) (hR:0≤R) (Y:Finset ℝ) (d l ε:ℝ) (hl:0<l) (hl1:l≤1) (hε:0<ε)
      (hNd:(N:ℝ)≤d) (hdet:(T:ℝ)*heightAffineDriftBound S p ρ N≤(ε/5)/3)
      (hY:∀t:NNReal,t≤T→∃u∈Y,|(v-heightCharacteristic S ρ p)*t-u|+1≤d)
      (hRY:∀u∈Y,∀k∈heightAffineClipBox N u (heightCharacteristic S ρ p) T,|k|≤R)
      (hRt:∀t:NNReal,t≤T→|⌊(v-heightCharacteristic S ρ p)*t⌋|≤R∧|⌊v*t⌋|≤R),
      ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤T∧ε < |heightOffCharacteristicDifference S p ρ v a t|}≤
      ENNReal.ofReal ((Y.card:ℝ)*(ρ*36*(T:ℝ)*heightKernelSecondMoment S p/N/(ε/5)^2+
        (S.card:ℝ)*36*(C*(T:ℝ)*(ρ*(1-ρ))^2*(ell:ℝ)^2/(N:ℝ)+(T:ℝ)^2*heightBlockAverageVarianceBound ρ N ell)*
          (1+heightKernelAbsMoment S p)^2/(ε/5)^2)+
        ((Finset.Icc (-R) R).card:ℝ)^2*(1+2*(T:ℝ)*heightLabVariationRate S p R K)*2*Real.exp (d*l^2-l*(ε/5))):=by
  obtain ⟨C,hC,H⟩:=heightAffineDifference_maximal S hS hSym ρ hρ hρ1 p hp hpos hgen K hK hZ
  refine ⟨C,hC,?_⟩
  intro N ell hN hell hZell v T R hR Y d l ε hl hl1 hε hNd hdet hY hRY hRt
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let c:=heightCharacteristic S ρ p
  let δ:=ε/5
  let E:=fun u:ℝ=>{a|∃t:NNReal,t≤T∧δ < |heightAffineDifference S p ρ N u T a t|}
  let W:={a|∃x z:ℤ,|x|≤R∧|z|≤R∧|(z:ℝ)-x|≤d∧∃t:NNReal,t≤T∧δ≤|actualCenteredHeight S ρ p a z t-actualCenteredHeight S ρ p a x t|}
  have hδ:0<δ:=by unfold δ;positivity
  have hsub:{a|∃t:NNReal,t≤T∧ε < |heightOffCharacteristicDifference S p ρ v a t|}⊆(⋃u∈Y,E u)∪W:=by
    rintro a ⟨t,ht,ha⟩
    by_cases hW:a∈W
    · exact Or.inr hW
    left
    obtain ⟨u,hu,hd⟩:=hY t ht
    apply Set.mem_iUnion.mpr
    refine ⟨u,Set.mem_iUnion.mpr ⟨hu,t,ht,?_⟩⟩
    have HH:=heightAffinePointDifference_gridCompare S p ρ N hN ((v-c)*t) u T t ht a R d δ hδ.le hNd hd (hRY u hu)
    have he:(v-c)*t+c*t=v*t:=by ring
    have hP:|⌊(v-c)*t+c*t⌋|≤R:=by rw [he];exact (hRt t ht).2
    have H0:=HH (hRt t ht).1 hP (fun x z hx hz hd s hs=>by
      by_contra H
      exact hW ⟨x,z,hx,hz,hd,s,hs,(lt_of_not_ge H).le⟩)
    have hE:heightAffinePointDifference S p ρ ((v-c)*t) a t=heightOffCharacteristicDifference S p ρ v a t:=by
      unfold heightAffinePointDifference heightOffCharacteristicDifference
      rw [he]
    rw [hE] at H0
    unfold δ at *
    linarith
  let A:=ρ*36*(T:ℝ)*heightKernelSecondMoment S p/N/δ^2+
        (S.card:ℝ)*36*(C*(T:ℝ)*(ρ*(1-ρ))^2*(ell:ℝ)^2/(N:ℝ)+(T:ℝ)^2*heightBlockAverageVarianceBound ρ N ell)*
          (1+heightKernelAbsMoment S p)^2/δ^2
  let B:=((Finset.Icc (-R) R).card:ℝ)^2*(1+2*(T:ℝ)*heightLabVariationRate S p R K)*2*Real.exp (d*l^2-l*δ)
  have hE(u:ℝ)(hu:u∈Y):ENNReal.ofReal ρ*μ (E u)≤ENNReal.ofReal A:=H N ell hN hell hZell u T δ hδ hdet
  have hW:ENNReal.ofReal ρ*μ W≤ENNReal.ofReal B:=actualHeightSpatial_boxAllTimeTail S hS hSym ρ hρ hρ1 p hp hpos R K hR (by omega) hZ T d l δ hl hl1
  have hA:0≤A:=by
    have hMoment:0≤heightKernelSecondMoment S p:=Finset.sum_nonneg (fun z _=>mul_nonneg (hp z) (sq_nonneg _))
    unfold A heightBlockAverageVarianceBound;positivity
  have hB:0≤B:=by
    have hRate:0≤heightLabVariationRate S p R K:=mul_nonneg (Finset.sum_nonneg fun i _=>hp _) (Nat.cast_nonneg _)
    unfold B;positivity
  have hUnion:ENNReal.ofReal ρ*μ (⋃u∈Y,E u)≤ENNReal.ofReal ((Y.card:ℝ)*A):=by
    apply (mul_le_mul_left' (heightFinite_unionMeasure μ Y E) _).trans
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum hE).trans
    rw [Finset.sum_const,←ENNReal.ofReal_nsmul,nsmul_eq_mul]
  calc
    _≤ENNReal.ofReal ρ*μ ((⋃u∈Y,E u)∪W):=mul_le_mul_left' (measure_mono hsub) _
    _≤ENNReal.ofReal ρ*(μ (⋃u∈Y,E u)+μ W):=mul_le_mul_left' (measure_union_le _ _) _
    _=ENNReal.ofReal ρ*μ (⋃u∈Y,E u)+ENNReal.ofReal ρ*μ W:=by rw [mul_add]
    _≤ENNReal.ofReal ((Y.card:ℝ)*A)+ENNReal.ofReal B:=add_le_add hUnion hW
    _=_:=by rw [←ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hA) hB]
#print axioms heightOffCharacteristic_gridMaximal
end
end ASEP1D
