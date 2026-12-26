import LondonActualLocalSourceParity
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 23000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)

def londonOddShiftedForm (W:E×E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀p,|W p|≤δ)
    (u v:LondonOddH μ hDim b):ℝ:=
  ⟪u,v⟫_ℝ-⟪londonBoundedScalarCLM (μ.prod μ) W hW hδ hB (londonEnergyL2Embedding u),londonEnergyL2Embedding v⟫_ℝ

lemma london_odd_shifted_form_symm (W:E×E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀p,|W p|≤δ)
    (u v:LondonOddH μ hDim b):
    londonOddShiftedForm μ hDim b W hW hδ hB u v=londonOddShiftedForm μ hDim b W hW hδ hB v u:=by
  unfold londonOddShiftedForm
  rw [london_odd_bounded_multiplier_pairing μ W hW hδ hB,
      london_odd_bounded_multiplier_pairing μ W hW hδ hB,real_inner_comm u v]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with p
  ring

lemma london_odd_shifted_form_pos (W:E×E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hS:δ<1/4)(hB:∀p,|W p|≤δ)
    (u:LondonOddH μ hDim b):
    0≤londonOddShiftedForm μ hDim b W hW hδ hB u u:=by
  let M:Lp ℝ 2 (μ.prod μ)→L[ℝ] Lp ℝ 2 (μ.prod μ):=londonBoundedScalarCLM (μ.prod μ) W hW hδ hB
  let A:Lp ℝ 2 (μ.prod μ):=londonEnergyL2Embedding u
  have hL:=london_odd_actual_embedding_bound μ hDim b u
  have hM:=london_bounded_scalar_l2_norm (μ.prod μ) W hW hδ hB A
  change ‖M A‖≤δ*‖A‖ at hM
  have hI:=real_inner_le_norm (M A) A
  have hM1:=mul_le_mul_of_nonneg_right hM (norm_nonneg A)
  have hA:‖A‖^2≤4*‖u‖^2:=by change ‖A‖≤2*‖u‖ at hL;nlinarith only [hL,norm_nonneg A,norm_nonneg u]
  have H:=mul_le_mul_of_nonneg_left hA hδ
  have H1:=mul_le_mul_of_nonneg_right (show 4*δ≤1 by linarith) (sq_nonneg ‖u‖)
  unfold londonOddShiftedForm
  rw [real_inner_self_eq_norm_sq]
  change 0≤‖u‖^2-⟪M A,A⟫_ℝ
  nlinarith only [hI,hM1,H,H1]

lemma london_odd_shifted_form_sum_left (W:E×E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀p,|W p|≤δ)
    (u:J→LondonOddH μ hDim b)(c:J→ℝ)(v:LondonOddH μ hDim b):
    londonOddShiftedForm μ hDim b W hW hδ hB (∑j,c j•u j) v=
      ∑j,c j*londonOddShiftedForm μ hDim b W hW hδ hB (u j) v:=by
  unfold londonOddShiftedForm
  simp only [sum_inner,_root_.map_sum,map_smul,real_inner_smul_left,mul_sub,Finset.sum_sub_distrib]

lemma london_odd_shifted_form_sub_left (W:E×E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀p,|W p|≤δ)
    (u v z:LondonOddH μ hDim b):
    londonOddShiftedForm μ hDim b W hW hδ hB (u-v) z=
      londonOddShiftedForm μ hDim b W hW hδ hB u z-londonOddShiftedForm μ hDim b W hW hδ hB v z:=by
  unfold londonOddShiftedForm
  rw [inner_sub_left,map_sub,map_sub,inner_sub_left]
  ring

/-- Any finite actual Galerkin family diagonal in the local shifted
form has inverse trace bounded above by the genuine full local
Friedrichs response. In particular finite spectral truncations
cannot overestimate the London C6 response. -/
theorem actual_london_local_galerkin_trace (L R:ℝ)
    (W:E×E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hS:δ<1/4)(hB:∀p,|W p|≤δ)
    (y:Lp ℝ 2 (μ.prod μ))(x:LondonOddH μ hDim b)
    (hx:x∈londonOddDirichletSubspace μ hDim b L R)
    (hEq:∀z:LondonOddH μ hDim b,z∈londonOddDirichletSubspace μ hDim b L R→
      ⟪x,z⟫_ℝ-(∫p:E×E,W p*(londonEnergyL2Embedding x) p*(londonEnergyL2Embedding z) p ∂μ.prod μ)=
        ⟪y,londonEnergyL2Embedding z⟫_ℝ)
    (u:J→LondonOddH μ hDim b)(hu:∀j,u j∈londonOddDirichletSubspace μ hDim b L R)
    (a:J→ℝ)(ha:∀j,0<a j)
    (hOrth:∀j k,londonOddShiftedForm μ hDim b W hW hδ hB (u j) (u k)=if j=k then a j else 0):
    (∑j,(⟪y,londonEnergyL2Embedding (u j)⟫_ℝ)^2/a j)≤⟪y,londonEnergyL2Embedding x⟫_ℝ:=by
  let V:=londonOddDirichletSubspace μ hDim b L R
  let A:=londonOddShiftedForm μ hDim b W hW hδ hB
  let J₀:=londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b)
  let t:=fun j=>⟪y,J₀ (u j)⟫_ℝ
  let c:=fun j=>t j/a j
  let v:=∑j,c j•u j
  have hv:v∈V:=V.sum_mem (fun j _=>V.smul_mem _ (hu j))
  have hX(z:LondonOddH μ hDim b)(hz:z∈V):A x z=⟪y,J₀ z⟫_ℝ:=by
    unfold A londonOddShiftedForm
    rw [london_odd_bounded_multiplier_pairing μ W hW hδ hB]
    exact hEq z hz
  have hSum(vv:LondonOddH μ hDim b):A (∑j,c j•u j) vv=∑j,c j*A (u j) vv:=
    london_odd_shifted_form_sum_left μ hDim b W hW hδ hB u c vv
  have hSym(p q:LondonOddH μ hDim b):A p q=A q p:=
    london_odd_shifted_form_symm μ hDim b W hW hδ hB p q
  have hSub(p q z:LondonOddH μ hDim b):A (p-q) z=A p z-A q z:=
    london_odd_shifted_form_sub_left μ hDim b W hW hδ hB p q z
  have hOrth'(j k:J):A (u j) (u k)=if j=k then a j else 0:=hOrth j k
  have hV(k:J):A v (u k)=c k*a k:=by
    change A (∑j,c j•u j) (u k)=_
    rw [hSum]
    simp_rw [hOrth']
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ h
      simp [h]
    · simp
  have hVV:A v v=∑j,(t j)^2/a j:=by
    change A (∑j,c j•u j) v=_
    rw [hSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hSym (u j) v,hV j]
    unfold c
    field_simp [(ha j).ne']
  have hXV:A x v=∑j,(t j)^2/a j:=by
    rw [hSym x v]
    change A (∑j,c j•u j) x=_
    rw [hSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hSym (u j) x,hX (u j) (hu j)]
    unfold c t
    ring
  have H:=london_odd_shifted_form_pos μ hDim b W hW hδ hS hB (x-v)
  change 0≤A (x-v) (x-v) at H
  rw [hSub,hSym x (x-v),hSub,hSym v (x-v),hSub,hSym v x,hX x hx,hXV,hVV] at H
  exact by linarith only [H]

#print axioms actual_london_local_galerkin_trace
end
end LondonLower
