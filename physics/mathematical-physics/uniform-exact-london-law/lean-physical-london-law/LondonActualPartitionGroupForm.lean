import LondonActualGroupPartitionSlope
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {G:Type*} [Fintype G] [DecidableEq G] {I:Type*} [Fintype I]

lemma london_partition_product_memLp (g:S→G)
    (W:(k:G)→(LondonGroupSites g k→E)→ℝ)
    (hW:∀k,MemLp (W k) 2 (Measure.pi (fun _:LondonGroupSites g k=>μ))):
    MemLp (londonPartitionProduct g W) 2 (Measure.pi (fun _:S=>μ)):=by
  have H:=actual_london_group_partition_product_integral μ g (fun k x=>(W k x)^2) (fun k=>(hW k).integrable_sq)
  have hEq:(fun x:S→E=>(londonPartitionProduct g W x)^2)=
      (fun x:S→E=>∏k:G,(W k (londonGroupRestriction g x k))^2):=by funext x;unfold londonPartitionProduct;rw [Finset.prod_pow]
  have hMeas:AEStronglyMeasurable (londonPartitionProduct g W) (Measure.pi (fun _:S=>μ)):=by
    unfold londonPartitionProduct
    let γ:=Measure.pi (fun k:G=>Measure.pi (fun _:LondonGroupSites g k=>μ))
    have hp:=actual_london_group_partition_measure μ g
    have HH:AEStronglyMeasurable (fun x:(k:G)→LondonGroupSites g k→E=>∏k:G,W k (x k)) γ:=by
      have H:=Finset.aestronglyMeasurable_prod (Finset.univ:Finset G) (fun k _=>(hW k).1.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ k))
      convert H using 1
      funext x;simp [Function.comp_def,Function.eval]
    exact HH.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  exact (memLp_two_iff_integrable_sq hMeas).2 (hEq ▸ H.1)

lemma london_partition_product_bounded_lip (g:S→G)
    (W:(k:G)→(LondonGroupSites g k→E)→ℝ)(hW:∀k,londonBoundedLip (W k)):
    londonBoundedLip (londonPartitionProduct g W):=by
  unfold londonPartitionProduct
  apply londonBoundedLip.finset_prod
  intro k _
  obtain ⟨⟨B,hB,hB0⟩,⟨C,hC,hC0⟩⟩:=hW k
  refine ⟨⟨B,hB,fun x=>hB0 _⟩,⟨C,hC,?_⟩⟩
  intro x z
  apply (hC0 _ _).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  exact norm_le_pi_norm (x-z) i.1

lemma london_partition_local_aediff (g:S→G)(b:I→E)
    (W:(k:G)→(LondonGroupSites g k→E)→ℝ)
    (hD:∀k,∀ᵐx:LondonGroupSites g k→E ∂Measure.pi (fun _:LondonGroupSites g k=>μ),∀i j,
      DifferentiableAt ℝ (fun t:ℝ=>W k (londonSiteLine x i (b j) t)) 0):
    ∀ᵐx:S→E ∂Measure.pi (fun _:S=>μ),∀k:G,∀i j,
      DifferentiableAt ℝ (fun t:ℝ=>W k (londonSiteLine (londonGroupRestriction g x k) i (b j) t)) 0:=by
  rw [ae_all_iff]
  intro k
  have hP:=actual_london_group_partition_measure μ g
  have hQ:=Measure.quasiMeasurePreserving_eval (fun k:G=>Measure.pi (fun _:LondonGroupSites g k=>μ)) k
  exact hP.quasiMeasurePreserving.ae (hQ.ae (hD k))

/-- Product across physical disjoint groups has exactly the sum of
the local shifted atomic one-body forms. It is itself globally
Lipschitz, form-admissible, a.e. differentiable and normalized;
local nuclear singularities and spectator factors are evaluated.
This is the full group product bridge rather than a bounded-size
one-group assumption. -/
theorem actual_london_partition_group_spatial_form
    (g:S→G)(b:I→E)(W:(k:G)→(LondonGroupSites g k→E)→ℝ)
    (hF:∀k,londonGroupFormAdmissible μ b (W k))
    (hN:∀k,(∫x:LondonGroupSites g k→E,(W k x)^2 ∂Measure.pi (fun _:LondonGroupSites g k=>μ))=1)
    (hD:∀k,∀ᵐx:LondonGroupSites g k→E ∂Measure.pi (fun _:LondonGroupSites g k=>μ),∀i j,
      DifferentiableAt ℝ (fun t:ℝ=>W k (londonSiteLine x i (b j) t)) 0)
    (hBL:∀k,londonBoundedLip (W k)):
    let P:=londonPartitionProduct g W
    londonGroupFormAdmissible μ b P ∧ londonBoundedLip P ∧
    (∀ᵐx:S→E ∂Measure.pi (fun _:S=>μ),∀i j,DifferentiableAt ℝ (fun t:ℝ=>P (londonSiteLine x i (b j) t)) 0) ∧
    (∫x:S→E,(P x)^2 ∂Measure.pi (fun _:S=>μ))=1 ∧
    londonOneBodyForm μ b P=∑k:G,londonOneBodyForm μ b (W k):=by
  intro P
  let ν:=Measure.pi (fun _:S=>μ)
  let R:=londonGroupRestriction (E:=E) g
  let D:=fun k:G=>LondonGroupSites g k
  let μk:=fun k:G=>Measure.pi (fun _:D k=>μ)
  let A:=fun i:S=>fun j:I=>fun x:S→E=>londonSiteSlope P x i (b j)
  let U:=fun i:S=>fun j:I=>fun x:D (g i)→E=>londonSiteSlope (W (g i)) x (⟨i,rfl⟩:D (g i)) (b j)
  let B:=fun i:S=>fun x:S→E=>∏k∈Finset.univ.erase (g i),(W k (R x k))^2
  have hLA:=london_partition_local_aediff μ g b W hD
  have hDP:∀ᵐx:S→E ∂ν,∀i j,DifferentiableAt ℝ (fun t:ℝ=>P (londonSiteLine x i (b j) t)) 0:=by
    filter_upwards [hLA] with x hx
    intro i j
    unfold P
    simp_rw [london_partition_product_line]
    exact (hx (g i) ⟨i,rfl⟩ j).mul_const _
  have hEqA:∀i j,(A i j)=ᶠ[ae ν]fun x=>U i j (R x (g i))*(∏k∈Finset.univ.erase (g i),W k (R x k)):=by
    intro i j
    filter_upwards [hLA] with x hx
    exact london_partition_product_slope g W x i (b j) (hx (g i) ⟨i,rfl⟩ j)
  have hEqA2:∀i j,(fun x=>(A i j x)^2)=ᶠ[ae ν]fun x=>(U i j (R x (g i)))^2*B i x:=by
    intro i j
    filter_upwards [hEqA i j] with x hx
    rw [hx,mul_pow,←Finset.prod_pow]
  have hU:∀i j,MemLp (U i j) 2 (μk (g i)):=fun i j=>(hF (g i)).2.1 ⟨i,rfl⟩ j
  have hAInt:∀i j,Integrable (fun x=>(A i j x)^2) ν ∧
      (∫x, (A i j x)^2 ∂ν)=∫z:D (g i)→E,(U i j z)^2 ∂μk (g i):=by
    intro i j
    have H:=actual_london_partition_one_group_factor μ g W (fun k=>(hF k).1) hN (g i)
      (fun z=>(U i j z)^2) (hU i j).integrable_sq
    exact ⟨H.1.congr (hEqA2 i j).symm,(integral_congr_ae (hEqA2 i j)).trans H.2⟩
  have hALp:∀i j,MemLp (A i j) 2 ν:=by
    intro i j
    let V:=Function.update W (g i) (U i j)
    have hV:∀k,MemLp (V k) 2 (μk k):=by
      intro k
      by_cases h:k=g i
      · subst k;simpa [V] using hU i j
      · simpa [V,Function.update_of_ne h] using (hF k).1
    have hVP:londonPartitionProduct g V=(fun x=>U i j (R x (g i))*(∏k∈Finset.univ.erase (g i),W k (R x k))):=by
      funext x
      unfold londonPartitionProduct
      rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (g i))]
      simp only [V,Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro k hk
      rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    exact (memLp_congr_ae (hEqA i j)).2 (hVP ▸ london_partition_product_memLp μ g V hV)
  have hP2:=actual_london_partition_product_norm μ g W (fun k=>(hF k).1) hN
  have hPSq:∀i x,P x^2=(W (g i) (R x (g i)))^2*B i x:=by
    intro i x
    unfold P londonPartitionProduct B R
    rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (g i)),mul_pow,←Finset.prod_pow]
  have hNuc:∀i:S,Integrable (fun x:S→E=>|1-2*‖x i‖⁻¹| *P x^2) ν:=by
    intro i
    have H:=actual_london_partition_one_group_factor μ g W (fun k=>(hF k).1) hN (g i)
      (fun z:D (g i)→E=>|1-2*‖z ⟨i,rfl⟩‖⁻¹| *(W (g i) z)^2) ((hF (g i)).2.2 ⟨i,rfl⟩)
    convert H.1 using 1
    funext x
    rw [hPSq i x]
    change _=|1-2*‖x i‖⁻¹| *(W (g i) (R x (g i)))^2*B i x
    ring
  have hPot:∀i:S,(∫x:S→E,‖x i‖⁻¹*P x^2 ∂ν)=(∫z:D (g i)→E,‖z ⟨i,rfl⟩‖⁻¹*(W (g i) z)^2 ∂μk (g i)):=by
    intro i
    have H:=actual_london_partition_one_group_factor μ g W (fun k=>(hF k).1) hN (g i)
      (fun z:D (g i)→E=>‖z ⟨i,rfl⟩‖⁻¹*(W (g i) z)^2) (london_form_admissible_nuclear μ b (W (g i)) (hF (g i)) ⟨i,rfl⟩)
    convert H.2 using 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change ‖x i‖⁻¹*P x^2=‖x i‖⁻¹*(W (g i) (R x (g i)))^2*B i x
    rw [hPSq i x]
    change _=‖x i‖⁻¹*(W (g i) (R x (g i)))^2*B i x
    ring
  have hAdm:londonGroupFormAdmissible μ b P:=⟨hP2.1,hALp,hNuc⟩
  refine ⟨hAdm,london_partition_product_bounded_lip g W hBL,hDP,hP2.2,?_⟩
  have hAeq:(∑i:S,∑j:I,∫x:S→E,londonSiteSlope P x i (b j)^2 ∂ν)=∑k:G,∑i:D k,∑j:I,∫z:D k→E,londonSiteSlope (W k) z i (b j)^2 ∂μk k:=by
    simp_rw [show ∀i j,(∫x:S→E,londonSiteSlope P x i (b j)^2 ∂ν)=∫z:D (g i)→E,(U i j z)^2 ∂μk (g i) from fun i j=>(hAInt i j).2]
    rw [←Fintype.sum_sigma (fun p:Σ k:G,D k=>∑j:I,∫z:D p.1→E,londonSiteSlope (W p.1) z p.2 (b j)^2 ∂μk p.1)]
    symm
    exact Fintype.sum_equiv (Equiv.sigmaFiberEquiv g) _ _ (by intro ⟨k,i,h⟩;subst k;rfl)
  have hPeq:(∑i:S,∫x:S→E,‖x i‖⁻¹*P x^2 ∂ν)=∑k:G,∑i:D k,∫z:D k→E,‖z i‖⁻¹*(W k z)^2 ∂μk k:=by
    simp_rw [hPot]
    rw [←Fintype.sum_sigma (fun p:Σ k:G,D k=>∫z:D p.1→E,‖z p.2‖⁻¹*(W p.1 z)^2 ∂μk p.1)]
    symm
    exact Fintype.sum_equiv (Equiv.sigmaFiberEquiv g) _ _ (by intro ⟨k,i,h⟩;subst k;rfl)
  have hCard:(Fintype.card S:ℝ)=∑k:G,(Fintype.card (D k):ℝ):=by
    have H:=Fintype.card_congr (Equiv.sigmaFiberEquiv g)
    rw [Fintype.card_sigma] at H
    exact_mod_cast H.symm
  rw [london_assigned_one_body_split μ b P hAdm,hP2.2,mul_one,hAeq,hPeq,hCard]
  simp_rw [london_assigned_one_body_split μ b _ (hF _),hN,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  unfold D μk
  simp_rw [div_eq_mul_inv,←Finset.sum_mul]
  ring

#print axioms actual_london_partition_group_spatial_form
end
end LondonLower
