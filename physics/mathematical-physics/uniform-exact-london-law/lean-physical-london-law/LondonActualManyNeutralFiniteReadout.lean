import LondonActualManyNeutralShell
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 28000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]
variable (I:S→Type*)[∀i,Fintype (I i)][∀i,DecidableEq (I i)]

def londonManyNeutralBilin (W:S→E→ℝ)(hW:∀i,Measurable (W i))(δ:S→ℝ)(hδ:∀i,0≤δ i)
    (hB:∀i x,0≤W i x ∧ W i x≤δ i)(e:S→ℝ):
    LondonManyCovariantGraph μ S→ₗ[ℝ] LondonManyCovariantGraph μ S→ₗ[ℝ]ℝ:=
  LinearMap.mk₂ ℝ (londonManyNeutralBilinear μ W hW δ hδ hB e) (by
    intro u v z;unfold londonManyNeutralBilinear;rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,inner_add_left];ring) (by
    intro a u v;unfold londonManyNeutralBilinear;rw [smul_eq_mul,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,real_inner_smul_left];ring) (by
    intro u v z;unfold londonManyNeutralBilinear;rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,inner_add_right];ring) (by
    intro a u v;unfold londonManyNeutralBilinear;rw [smul_eq_mul,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,real_inner_smul_right];ring)

def londonManyFiniteTensorGraph (u:(i:S)→Option (I i)→LondonAtomicH1Graph μ)(v:LondonTensorH I):LondonManyCovariantGraph μ S:=
  ∑c:((i:S)→Option (I i)),v c•londonManyTensorGraph μ (fun i=>u i (c i))

/-- Physical finite neutral tensor graph has exactly the coefficient mass
and the diagonal shifted local free energy used by the C6 lower bound.
No energy matrix readout is assumed. The form is the genuine covariant
physical graph form, including every radial-shell and ground shift. -/
theorem actual_london_many_neutral_finite_readout
    (W:S→E→ℝ)(hW:∀i,Measurable (W i))(δ:S→ℝ)(hδ:∀i,0≤δ i)
    (hB:∀i x,0≤W i x ∧ W i x≤δ i)(e:S→ℝ)
    (u:(i:S)→Option (I i)→LondonAtomicH1Graph μ)(a:(i:S)→I i→ℝ)
    (hOrtho:∀i j k,⟪(u i j).1,(u i k).1⟫_ℝ=if j=k then 1 else 0)
    (hDiag:∀i j k,londonNeutralBilinear μ (W i) (hW i) (hδ i) (hB i) (u i j) (u i k)-e i*⟪(u i j).1,(u i k).1⟫_ℝ=
      if j=k then j.elim 0 (a i) else 0)(v:LondonTensorH I):
    let F:=londonManyFiniteTensorGraph μ I u v
    ‖F.1‖^2=‖v‖^2 ∧
      londonManyNeutralBilinear μ W hW δ hδ hB e F F=londonTensorFreeEnergy I a v ∧
      (∀ᵐx ∂londonManyMeasure μ S,F.1 x=londonTensorProductWave μ (fun i=>Option (I i)) (fun i j=>(u i j).1) v x):=by
  classical
  let C:=((i:S)→Option (I i))
  let U:=fun c:C=>londonManyTensorGraph μ (fun i=>u i (c i))
  let F:=londonManyFiniteTensorGraph μ I u v
  let B:=londonManyNeutralBilin μ W hW δ hδ hB e
  let E:=fun c:C=>∑i:S,(c i).elim 0 (a i)
  have hM(c d:C):⟪(U c).1,(U d).1⟫_ℝ=if c=d then 1 else 0:=by
    unfold U londonManyTensorGraph
    rw [actual_london_many_scalar_product_inner];simp_rw [hOrtho]
    by_cases h:c=d
    · subst d;simp
    · rw [if_neg h]
      obtain ⟨i,hi⟩:∃i:S,c i≠d i:=by by_contra nh;push_neg at nh;exact h (funext nh)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hE(c d:C):B (U c) (U d)=if c=d then E c else 0:=by
    change londonManyNeutralBilinear μ W hW δ hδ hB e (U c) (U d)=_
    unfold U
    rw [actual_london_many_tensor_neutral_bilinear]
    simp_rw [hDiag,hOrtho]
    by_cases h:c=d
    · subst d;simp [E]
    · rw [if_neg h]
      obtain ⟨j,hj⟩:∃j:S,c j≠d j:=by by_contra nh;push_neg at nh;exact h (funext nh)
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi:c i=d i
      · have hij:j≠i:=fun h=>hj (h ▸ hi)
        have H:(∏k∈Finset.univ.erase i,if c k=d k then (1:ℝ) else 0)=0:=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ j⟩) (by simp [hj])
        rw [H,mul_zero]
      · simp [hi]
  have hF:F=∑c:C,v c•U c:=rfl
  have hMass:F.1=∑c:C,v c•(U c).1:=by
    rw [hF]
    exact map_sum (LinearMap.fst ℝ _ _) _ _
  have hMnorm:‖F.1‖^2=‖v‖^2:=by
    rw [←real_inner_self_eq_norm_sq,hMass,sum_inner]
    simp_rw [inner_sum,real_inner_smul_left,real_inner_smul_right,hM]
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs,pow_two]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_eq_single c]
    · simp
    · intro d _ hd;rw [if_neg (Ne.symm hd)]
    · intro hd;exact (hd (Finset.mem_univ c)).elim
  have hFree:B F F=londonTensorFreeEnergy I a v:=by
    rw [hF,_root_.map_sum]
    simp only [LinearMap.sum_apply,map_smul,LinearMap.smul_apply,_root_.map_sum,map_smul,smul_eq_mul,hE,Finset.mul_sum]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    unfold londonTensorFreeEnergy E
    apply Finset.sum_congr rfl;intro c _
    rw [Finset.sum_eq_single c]
    · simp;ring
    · intro d _ hd;rw [if_neg hd]
    · intro hd;exact (hd (Finset.mem_univ c)).elim
  have hAE:∀ᵐx ∂londonManyMeasure μ S,∀c:C,(U c).1 x=∏i,(u i (c i)).1 (x i):=by
    rw [ae_all_iff];intro c;exact london_many_scalar_product_ae μ (fun i=>(u i (c i)).1)
  have hSum:∀ᵐx ∂londonManyMeasure μ S,(∑c:C,v c•(U c).1) x=∑c:C,v c*(U c).1 x:=by
    have H(T:Finset C):∀ᵐx ∂londonManyMeasure μ S,(∑c∈T,v c•(U c).1) x=∑c∈T,v c*(U c).1 x:=by
      induction T using Finset.induction_on with
      | empty=>filter_upwards [Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=londonManyMeasure μ S)] with x hx;simp [hx]
      | @insert c T hc ih=>
        simp only [Finset.sum_insert hc]
        filter_upwards [Lp.coeFn_add (v c•(U c).1) (∑j∈T,v j•(U j).1),Lp.coeFn_smul (v c) (U c).1,ih] with x h1 h2 h3
        rw [h1,Pi.add_apply,h2,h3]
        rfl
    exact H Finset.univ
  refine ⟨hMnorm,hFree,?_⟩
  filter_upwards [hAE,hSum] with x hx hs
  rw [hMass,hs]
  simp [londonTensorProductWave,hx]
  rfl

#print axioms actual_london_many_neutral_finite_readout
end
end LondonLower
