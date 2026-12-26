import LondonActualGlobalWeakTruncation
import LondonActualManyProductMollifier
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace Convolution
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][MeasurableSpace X][BorelSpace X][FiniteDimensional ℝ X]
variable (ν:Measure X)[IsAddHaarMeasure ν]
variable {K J:Type*}[Fintype K][Fintype J][Nonempty J]

lemma london_L2_triangle_squared (a b c:X→ℝ)(ha:MemLp a 2 ν)(hb:MemLp b 2 ν)(hc:MemLp c 2 ν):
    (∫x,(a x-c x)^2 ∂ν)≤2*(∫x,(a x-b x)^2 ∂ν)+2*(∫x,(b x-c x)^2 ∂ν):=by
  have h1:Integrable (fun x:X=>(a x-b x)^2) ν:=(ha.sub hb).integrable_sq
  have h2:Integrable (fun x:X=>(b x-c x)^2) ν:=(hb.sub hc).integrable_sq
  have H:(∫x,(a x-c x)^2 ∂ν)≤∫x,2*(a x-b x)^2+2*(b x-c x)^2 ∂ν:=by
    apply integral_mono (ha.sub hc).integrable_sq ((h1.const_mul 2).add (h2.const_mul 2))
    intro x
    change (a x-c x)^2≤2*(a x-b x)^2+2*(b x-c x)^2
    nlinarith only [sq_nonneg (a x-2*b x+c x)]
  rw [integral_add (h1.const_mul 2) (h2.const_mul 2),integral_const_mul,integral_const_mul] at H
  exact H

/-- Common deterministic cutoff size and a common radius of convolution
for every element of a finite family and every weak direction.
The same two spatial operations are applied to every component,
so that the subsequent fermionic and spin symmetries are exact. -/
theorem actual_london_common_weak_H1_approx [ν.Regular]
    (f:K→X→ℝ)(D:K→J→X→ℝ)(v:J→X)
    (hf:∀k,MemLp (f k) 2 ν)(hD:∀k j,MemLp (D k j) 2 ν)
    (hfm:∀k,Measurable (f k))(hDm:∀k j,Measurable (D k j))
    (hW:∀k j,londonWeakDirectional ν (v j) (f k) (D k j))
    (χ:X→ℝ)(hχ:ContDiff ℝ 1 χ)(hχS:HasCompactSupport χ)(hχ0:χ 0=1)(hPos:∀x,0≤χ x∧χ x≤1)
    {ε:ℝ}(he:0<ε):
    ∃m:ℕ,∃δ:ℝ,0<δ∧∀φ:X→ℝ,ContDiff ℝ 1 φ→HasCompactSupport φ→
      (∀y,0≤φ y)→(∫y,φ y ∂ν)=1→(∀y,δ≤‖y‖→φ y=0)→
      let g:=fun k=>londonScalarConvolution ν (fun x=>londonTruncCutoff χ m x*f k x) φ
      (∀k,ContDiff ℝ 1 (g k)∧HasCompactSupport (g k)∧(∫x,(g k x-f k x)^2 ∂ν)<ε) ∧
      (∀k j,(∫x,(fderiv ℝ (g k) x (v j)-D k j x)^2 ∂ν)<ε):=by
  let H:=fun k j=>actual_london_global_weak_truncation ν (v j) (f k) (D k j) χ
    (hf k) (hD k j) (hW k j) hχ hχS hχ0 hPos
  let j0:J:=Classical.choice inferInstance
  classical
  have hEF:∀ᶠm:ℕ in atTop, ∀k:K,(∫x,(londonTruncCutoff χ m x*f k x-f k x)^2 ∂ν)<ε/8:=by
    have hE:∀ᶠm:ℕ in atTop, ∀k∈(Finset.univ:Finset K),(∫x,(londonTruncCutoff χ m x*f k x-f k x)^2 ∂ν)<ε/8:=by
      apply (eventually_all_finset _).2
      intro k _
      have he' := Metric.tendsto_nhds.mp (H k j0).2.1 (ε/8) (by positivity)
      filter_upwards [he'] with m hm
      rwa [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _=>sq_nonneg _))] at hm
    filter_upwards [hE] with m hm
    exact fun k=>hm k (Finset.mem_univ _)
  have hEG:∀ᶠm:ℕ in atTop, ∀k:K,∀j:J,(∫x,(londonTruncWeakSlope χ (f k) (D k j) (v j) m x-D k j x)^2 ∂ν)<ε/8:=by
    have hE:∀ᶠm:ℕ in atTop, ∀kj∈(Finset.univ:Finset (K×J)),(∫x,(londonTruncWeakSlope χ (f kj.1) (D kj.1 kj.2) (v kj.2) m x-D kj.1 kj.2 x)^2 ∂ν)<ε/8:=by
      apply (eventually_all_finset _).2
      intro kj _
      have he' := Metric.tendsto_nhds.mp (H kj.1 kj.2).2.2 (ε/8) (by positivity)
      filter_upwards [he'] with m hm
      rwa [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _=>sq_nonneg _))] at hm
    filter_upwards [hE] with m hm
    exact fun k j=>hm (k,j) (Finset.mem_univ _)
  obtain ⟨m,hmF,hmD⟩:= (hEF.and hEG).exists
  let F:=fun k x=>londonTruncCutoff χ m x*f k x
  let G:=fun k j=>londonTruncWeakSlope χ (f k) (D k j) (v j) m
  have hF:∀k,MemLp (F k) 2 ν:=fun k=>((H k j0).1 m).1
  have hG:∀k j,MemLp (G k j) 2 ν:=fun k j=>((H k j).1 m).2.1
  have hFS:∀k,HasCompactSupport (F k):=fun k=>((H k j0).1 m).2.2.1
  have hWc:∀k j,londonWeakDirectional ν (v j) (F k) (G k j):=fun k j=>((H k j).1 m).2.2.2.2
  have hCut:ContDiff ℝ 1 (londonTruncCutoff χ m):=(london_trunc_cutoff_properties χ hχ hχS m).1
  have hFm(k:K):Measurable (F k):=hCut.continuous.measurable.mul (hfm k)
  have hGm(k:K)(j:J):Measurable (G k j):=
    (hCut.continuous.measurable.mul (hDm k j)).add
      (((hCut.continuous_fderiv le_rfl).clm_apply continuous_const).measurable.mul (hfm k))
  have HF:=fun k=>actual_london_global_L2_approximate_identity ν (F k) (hF k) (hFm k) (ε:=ε/8) (by positivity)
  have HG:=fun k j=>actual_london_global_L2_approximate_identity ν (G k j) (hG k j) (hGm k j) (ε:=ε/8) (by positivity)
  classical
  choose δF hδF hNF using HF
  choose δG hδG hNG using HG
  let a:Option (K×Option J)→ℝ:=fun z=>z.elim 1 (fun t=>t.2.elim (δF t.1) (fun j=>δG t.1 j))
  let δ:=Finset.univ.inf' Finset.univ_nonempty a
  have hδ:0<δ:=by
    unfold δ;rw [Finset.lt_inf'_iff];intro z _
    cases z with
    | none => exact zero_lt_one
    | some t => cases h:t.2 with
      | none => simpa [a,h] using hδF t.1
      | some j => simpa [a,h] using hδG t.1 j
  refine ⟨m,δ,hδ,?_⟩
  intro φ hφ hφS hφp hMass hSupp g
  have hDGF:∀k,δ≤δF k:=fun k=>Finset.inf'_le _ (Finset.mem_univ (some (k,none)))
  have hDGG:∀k j,δ≤δG k j:=fun k j=>Finset.inf'_le _ (Finset.mem_univ (some (k,some j)))
  have hNF':∀k,MemLp (g k) 2 ν∧(∫x,(g k x-F k x)^2 ∂ν)≤ε/8:=
    fun k=>hNF k φ hφ hφS hφp hMass (fun x hx=>hSupp x ((hDGF k).trans hx))
  have hNG':∀k j,MemLp (londonScalarConvolution ν (G k j) φ) 2 ν∧
      (∫x,(londonScalarConvolution ν (G k j) φ x-G k j x)^2 ∂ν)≤ε/8:=
    fun k j=>hNG k j φ hφ hφS hφp hMass (fun x hx=>hSupp x ((hDGG k j).trans hx))
  have hSmooth(k:K)(j:J):=actual_london_weak_convolution_derivative ν (v j) (F k) (G k j) φ (hF k) (hG k j) (hWc k j) hφ hφS
  refine ⟨?_,?_⟩
  · intro k
    refine ⟨(hSmooth k j0).1,(hFS k).convolution (ContinuousLinearMap.mul ℝ ℝ) hφS,?_⟩
    have H1:=london_L2_triangle_squared ν (g k) (F k) (f k) (hNF' k).1 (hF k) (hf k)
    exact H1.trans_lt (by linarith only [(hNF' k).2,hmF k,he])
  · intro k j
    have Heq:∀x:X,fderiv ℝ (g k) x (v j)=londonScalarConvolution ν (G k j) φ x:=(hSmooth k j).2
    simp_rw [Heq]
    have H1:=london_L2_triangle_squared ν (londonScalarConvolution ν (G k j) φ) (G k j) (D k j)
      (hNG' k j).1 (hG k j) (hD k j)
    exact H1.trans_lt (by linarith only [(hNG' k j).2,hmD k j,he])

#print axioms actual_london_common_weak_H1_approx
end
end LondonLower
