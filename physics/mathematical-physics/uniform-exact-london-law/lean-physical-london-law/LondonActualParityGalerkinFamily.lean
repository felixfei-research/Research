import LondonActualAtomicParity
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 28000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J:Type*} [Fintype J]

/-- Actual parity-adapted local Galerkin families, with the exact
neutral vacuum and positive excitation gap, exhaust every finite
collection of actual local form-domain vectors by their spans. -/
theorem actual_london_parity_galerkin_family (hDim:Module.finrank ℝ E=3)
    (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x,0≤W x ∧ W x≤δ)(hRad:∀x:E,W (-x)=W x)
    (ℓ:ℝ)(g:LondonAtomicH1Graph μ)(hg:g∈londonAtomicDirichlet μ ℓ)(hMg:‖g.1‖=1)
    (hE:londonNeutralShellEnergy μ W g=londonNeutralDirichletInf μ W ℓ)(hGe:londonAtomicReflection μ g=g)
    {γ:ℝ}(hγ:0<γ)(hGap:∀v:LondonAtomicH1Graph μ,v∈londonAtomicDirichlet μ ℓ→
      ⟪v.1,g.1⟫_ℝ=0→γ*‖v.1‖^2≤londonNeutralShellEnergy μ W v-londonNeutralDirichletInf μ W ℓ*‖v.1‖^2)
    (f:J→LondonAtomicH1Graph μ)(hf:∀j,f j∈londonAtomicDirichlet μ ℓ):
    ∃(nE nO:ℕ)(u:Option (Fin nE)→LondonAtomicH1Graph μ)(v:Fin nO→LondonAtomicH1Graph μ)
        (a:Fin nE→ℝ)(b:Fin nO→ℝ),
      u none=g ∧ (∀i,u i∈londonAtomicDirichlet μ ℓ ∧ londonAtomicReflection μ (u i)=u i) ∧
      (∀i,v i∈londonAtomicDirichlet μ ℓ ∧ londonAtomicReflection μ (v i)= -v i) ∧
      (∀i,γ≤a i) ∧ (∀i,γ≤b i) ∧
      (∀i j,⟪(u i).1,(u j).1⟫_ℝ=if i=j then 1 else 0) ∧
      (∀i j,⟪(v i).1,(v j).1⟫_ℝ=if i=j then 1 else 0) ∧
      (∀i j,⟪(u i).1,(v j).1⟫_ℝ=0) ∧
      (∀i j,londonNeutralBilinear μ W hW hδ hB (u i) (u j)-londonNeutralDirichletInf μ W ℓ*⟪(u i).1,(u j).1⟫_ℝ=
        if i=j then i.elim 0 a else 0) ∧
      (∀i j,londonNeutralBilinear μ W hW hδ hB (v i) (v j)-londonNeutralDirichletInf μ W ℓ*⟪(v i).1,(v j).1⟫_ℝ=
        if i=j then b i else 0) ∧
      (∀i j,londonNeutralBilinear μ W hW hδ hB (u i) (v j)=0) ∧
      (∀j,∃(c:Option (Fin nE)→ℝ)(d:Fin nO→ℝ),f j=(∑i,c i•u i)+(∑i,d i•v i)):=by
  classical
  let D:=londonAtomicDirichlet μ ℓ
  let e:=londonNeutralDirichletInf μ W ℓ
  let R:=londonAtomicReflection μ
  let B:=londonNeutralBilinear μ W hW hδ hB
  let fE:=fun j:J=>londonAtomicParityProjection μ false (f j)
  let fO:=fun j:J=>londonAtomicParityProjection μ true (f j)
  have hSplit(j:J):fE j∈D ∧ fO j∈D ∧ R (fE j)=fE j ∧ R (fO j)= -fO j ∧ fE j+fO j=f j:=
    actual_london_atomic_parity_split μ ℓ (f j) (hf j)
  let m:=fun j:J=>⟪(fE j).1,g.1⟫_ℝ
  let t:=fun j:J=>fE j-m j•g
  let VE:=Submodule.span ℝ (range t)
  let VO:=Submodule.span ℝ (range fO)
  letI:FiniteDimensional ℝ VE:=FiniteDimensional.span_of_finite ℝ (Set.finite_range t)
  letI:FiniteDimensional ℝ VO:=FiniteDimensional.span_of_finite ℝ (Set.finite_range fO)
  have hT(j:J):t j∈D:=D.sub_mem (hSplit j).1 (D.smul_mem _ hg)
  have hVE:VE≤D:=Submodule.span_le.mpr (range_subset_iff.mpr hT)
  have hVO:VO≤D:=Submodule.span_le.mpr (range_subset_iff.mpr (fun j=>(hSplit j).2.1))
  have hOrE(z:LondonAtomicH1Graph μ)(hz:z∈VE):⟪z.1,g.1⟫_ℝ=0:=by
    unfold VE at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩:=hz
      change ⟪(fE j).1-m j•g.1,g.1⟫_ℝ=0
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hMg,one_pow,mul_one]
      exact sub_self _
    | zero =>simp
    | add x y hx hy hx0 hy0 =>
      change ⟪x.1+y.1,g.1⟫_ℝ=0
      rw [inner_add_left,hx0,hy0,add_zero]
    | smul c x hx hx0 =>
      change ⟪c•x.1,g.1⟫_ℝ=0
      rw [real_inner_smul_left,hx0,mul_zero]
  have hEven(z:LondonAtomicH1Graph μ)(hz:z∈VE):R z=z:=by
    unfold VE at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩:=hz
      unfold t
      rw [map_sub,map_smul,(hSplit j).2.2.1,show R g=g from hGe]
    | zero =>exact map_zero _
    | add x y hx hy hx0 hy0 =>rw [map_add,hx0,hy0]
    | smul c x hx hx0 =>rw [map_smul,hx0]
  have hOdd(z:LondonAtomicH1Graph μ)(hz:z∈VO):R z= -z:=by
    unfold VO at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩:=hz
      exact (hSplit j).2.2.2.1
    | zero =>simp
    | add x y hx hy hx0 hy0 =>rw [map_add,hx0,hy0,neg_add]
    | smul c x hx hx0 =>rw [map_smul,hx0,smul_neg]
  have hCross(x y:LondonAtomicH1Graph μ)(hx:R x=x)(hy:R y= -y):⟪x.1,y.1⟫_ℝ=0 ∧ B x y=0:=
    actual_london_even_odd_form_orthogonal μ W hW hδ hB hRad x y hx hy
  have hOrO(z:LondonAtomicH1Graph μ)(hz:z∈VO):⟪z.1,g.1⟫_ℝ=0:=by
    rw [real_inner_comm]
    exact (hCross g z hGe (hOdd z hz)).1
  obtain ⟨w,a,hw,hOrw,hDw,hSw⟩:=actual_london_finite_neutral_diagonalization μ hDim W hW hδ hB ℓ e VE hVE
  obtain ⟨v,b,hv,hOrv,hDv,hSv⟩:=actual_london_finite_neutral_diagonalization μ hDim W hW hδ hB ℓ e VO hVO
  let nE:=Module.finrank ℝ VE
  let nO:=Module.finrank ℝ VO
  let u:Option (Fin nE)→LondonAtomicH1Graph μ:=fun i=>i.elim g w
  have hU(i:Option (Fin nE)):u i∈D ∧ R (u i)=u i:=by
    cases i with
    | none => exact ⟨hg,hGe⟩
    | some i => exact ⟨hVE (hw i),hEven _ (hw i)⟩
  have hV(i:Fin nO):v i∈D ∧ R (v i)= -v i:=⟨hVO (hv i),hOdd _ (hv i)⟩
  have hwg(j:Fin nE):⟪(w j).1,g.1⟫_ℝ=0:=hOrE _ (hw _)
  have hgw(j:Fin nE):⟪g.1,(w j).1⟫_ℝ=0:=by rw [real_inner_comm];exact hwg _
  have hgg:⟪g.1,g.1⟫_ℝ=1:=by rw [real_inner_self_eq_norm_sq,hMg,one_pow]
  have hPos{n:ℕ}(z:Fin n→LondonAtomicH1Graph μ)(a':Fin n→ℝ)(hz:∀i,z i∈D)
      (hzg:∀i,⟪(z i).1,g.1⟫_ℝ=0)(hM:∀i,⟪(z i).1,(z i).1⟫_ℝ=1)
      (hA:∀i,B (z i) (z i)-e*⟪(z i).1,(z i).1⟫_ℝ=a' i)(i:Fin n):γ≤a' i:=by
    have H:=hA i
    unfold B at H
    rw [london_neutral_bilinear_diag,real_inner_self_eq_norm_sq] at H
    have hNorm:‖(z i).1‖^2=1:=by rw [←real_inner_self_eq_norm_sq,hM]
    have L:=hGap (z i) (hz i) (hzg i)
    rw [hNorm,mul_one] at L
    rw [hNorm] at H
    exact L.trans_eq H
  have hA:∀i,γ≤a i:=hPos w a (fun i=>hVE (hw i)) hwg
    (fun i=>by simpa using hOrw i i) (fun i=>by simpa using hDw i i)
  have hB':∀i,γ≤b i:=hPos v b (fun i=>hVO (hv i)) (fun i=>hOrO _ (hv i))
    (fun i=>by simpa using hOrv i i) (fun i=>by simpa using hDv i i)
  have hWeak:=actual_london_neutral_dirichlet_weak_eigen μ hDim W hW hδ hB ℓ g hg hMg hE
  refine ⟨nE,nO,u,v,a,b,rfl,hU,hV,hA,hB',?_,hOrv,?_,?_,hDv,?_,?_⟩
  · intro i j
    cases i <;> cases j
    · exact hgg
    · exact hgw _
    · exact hwg _
    · simpa [u] using hOrw _ _
  · intro i j
    exact (hCross (u i) (v j) (hU i).2 (hV j).2).1
  · intro i j
    cases i <;> cases j
    · change B g g-e*⟪g.1,g.1⟫_ℝ=0
      exact sub_eq_zero.mpr (hWeak g hg)
    · rename_i j
      change B g (w j)-e*⟪g.1,(w j).1⟫_ℝ=0
      exact sub_eq_zero.mpr (hWeak (w j) (hVE (hw j)))
    · rename_i i
      change B (w i) g-e*⟪(w i).1,g.1⟫_ℝ=0
      unfold B
      rw [london_neutral_bilinear_symm,real_inner_comm g.1 (w i).1]
      exact sub_eq_zero.mpr (hWeak (w i) (hVE (hw i)))
    · simpa [u,e,B] using hDw _ _
  · intro i j
    exact (hCross (u i) (v j) (hU i).2 (hV j).2).2
  · intro j
    obtain ⟨c,hc⟩:=hSw (t j) (Submodule.subset_span (mem_range_self j))
    obtain ⟨d,hd⟩:=hSv (fO j) (Submodule.subset_span (mem_range_self j))
    refine ⟨fun i=>i.elim (m j) c,d,?_⟩
    rw [Fintype.sum_option]
    change f j=(m j•g+∑i,c i•w i)+(∑i,d i•v i)
    rw [←hc,←hd,←(hSplit j).2.2.2.2]
    unfold t
    abel
#print axioms actual_london_parity_galerkin_family
end
end LondonLower
