import LondonActualFiniteNeutralPhysicalLower
import Mathlib.Analysis.InnerProductSpace.Spectrum
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- A finite-dimensional subspace of the literal local H¹ graph admits
a complete mass-orthonormal basis diagonalizing the *actual* shifted
Coulomb form. We transport the finite subspace into its injective L²
image; this does not require an assumed infinite spectral resolution. -/
theorem actual_london_finite_neutral_diagonalization (hDim:Module.finrank ℝ E=3)
    (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x,0≤W x ∧ W x≤δ)
    (ℓ e:ℝ)(V:Submodule ℝ (LondonAtomicH1Graph μ))
    [FiniteDimensional ℝ V](hV:V≤londonAtomicDirichlet μ ℓ):
    ∃(u:Fin (Module.finrank ℝ V)→LondonAtomicH1Graph μ)(a:Fin (Module.finrank ℝ V)→ℝ),
      (∀i,u i∈V) ∧
      (∀i j,⟪(u i).1,(u j).1⟫_ℝ=if i=j then 1 else 0) ∧
      (∀i j,londonNeutralBilinear μ W hW hδ hB (u i) (u j)-e*⟪(u i).1,(u j).1⟫_ℝ=
        if i=j then a i else 0) ∧
      (∀z:LondonAtomicH1Graph μ,z∈V→∃c:Fin (Module.finrank ℝ V)→ℝ,z=∑i,c i•u i):=by
  classical
  let f:V→ₗ[ℝ] Lp ℝ 2 μ:=(LinearMap.fst ℝ (Lp ℝ 2 μ) (Lp E 2 μ)).comp V.subtype
  have hF:Function.Injective f:=by
    intro v w h
    apply Subtype.ext
    exact actual_london_atomic_graph_unique_gradient μ hDim v.val w.val
      (london_atomic_dirichlet_in_atomic μ ℓ v.val (hV v.property))
      (london_atomic_dirichlet_in_atomic μ ℓ w.val (hV w.property)) h
  let M:=LinearMap.range f
  let eqv:V≃ₗ[ℝ] M:=LinearEquiv.ofInjective f hF
  letI:FiniteDimensional ℝ M:=FiniteDimensional.of_surjective eqv.toLinearMap eqv.surjective
  let z:M→ₗ[ℝ] LondonAtomicH1Graph μ:=V.subtype.comp eqv.symm.toLinearMap
  have hz(x:M):(z x).1=x.val:=LinearEquiv.ofInjective_symm_apply (h:=hF) f x
  have hzV(x:M):z x∈V:=(eqv.symm x).property
  let B:=fun x y:M=>londonNeutralBilinear μ W hW hδ hB (z x) (z y)-e*⟪x,y⟫_ℝ
  have hAdd(x y w:M):B (x+y) w=B x w+B y w:=by
    unfold B
    rw [z.map_add,london_neutral_bilinear_add,inner_add_left]
    ring
  have hSmul(t:ℝ)(x w:M):B (t•x) w=t*B x w:=by
    unfold B
    rw [z.map_smul,london_neutral_bilinear_smul,real_inner_smul_left]
    ring
  have hSym(x y:M):B x y=B y x:=by
    unfold B
    rw [london_neutral_bilinear_symm μ W hW hδ hB (z x) (z y),real_inner_comm x y]
  let n:=Module.finrank ℝ V
  have hn:Module.finrank ℝ M=n:=eqv.finrank_eq.symm
  let b:OrthonormalBasis (Fin n) ℝ M:=(stdOrthonormalBasis ℝ M).reindex (finCongr hn)
  let T:M→ₗ[ℝ] M:=
    { toFun:=fun x=>∑i,B x (b i)•b i
      map_add':=by intro x y;simp only [hAdd,add_smul,Finset.sum_add_distrib]
      map_smul':=by intro t x;simp only [hSmul,RingHom.id_apply,Finset.smul_sum,mul_smul] }
  have hTB(x y:M):⟪T x,y⟫_ℝ=B x y:=by
    change ⟪∑i,B x (b i)•b i,y⟫_ℝ=B x y
    simp only [sum_inner,real_inner_smul_left]
    have H:∀w:M,B x w=∑i,(b.repr w i)*B x (b i):=by
      intro w
      have hSum:∀c:Fin n→ℝ,B (∑i,c i•b i) x=∑i,c i*B (b i) x:=by
        intro c
        have H':∀s:Finset (Fin n),B (∑i∈s,c i•b i) x=∑i∈s,c i*B (b i) x:=by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            have HH:=hSmul 0 (0:M) x
            simpa using HH
          | @insert i s hi ih =>
            rw [Finset.sum_insert hi,Finset.sum_insert hi,hAdd,hSmul,ih]
        exact H' Finset.univ
      calc
        B x w = B w x := hSym x w
        _ = B (∑i,b.repr w i•b i) x := by rw [b.sum_repr]
        _ = ∑i,b.repr w i*B (b i) x := hSum _
        _ = ∑i,b.repr w i*B x (b i) := by simp_rw [hSym (b _) x]
    rw [H y]
    apply Finset.sum_congr rfl
    intro i _
    rw [b.repr_apply_apply]
    ring
  have hT: T.IsSymmetric:=by
    intro x y
    calc
      ⟪T x,y⟫_ℝ=B x y:=hTB x y
      _=B y x:=hSym x y
      _=⟪T y,x⟫_ℝ:=(hTB y x).symm
      _=⟪x,T y⟫_ℝ:=real_inner_comm _ _
  let B' := hT.eigenvectorBasis hn
  let a := hT.eigenvalues hn
  let u:=fun i:Fin n=>z (B' i)
  refine ⟨u,a,fun i=>hzV _,?_,?_,?_⟩
  · intro i j
    change ⟪(z (B' i)).1,(z (B' j)).1⟫_ℝ=_
    rw [hz,hz]
    exact B'.inner_eq_ite i j
  · intro i j
    have H:=hTB (B' i) (B' j)
    rw [show T (B' i)=a i•B' i by exact hT.apply_eigenvectorBasis hn i,real_inner_smul_left] at H
    change londonNeutralBilinear μ W hW hδ hB (z (B' i)) (z (B' j))-e*⟪(z (B' i)).1,(z (B' j)).1⟫_ℝ=_
    rw [hz,hz]
    change B (B' i) (B' j)=_
    rw [←H,B'.inner_eq_ite]
    by_cases hij:i=j <;> simp [hij]
  · intro w hw
    let x:M:=eqv ⟨w,hw⟩
    refine ⟨fun i=>B'.repr x i,?_⟩
    have hZ:z x=w:=by change (eqv.symm (eqv ⟨w,hw⟩)).val=w;rw [eqv.symm_apply_apply]
    calc
      w=z x:=hZ.symm
      _=z (∑i,B'.repr x i•B' i):=congrArg z (B'.sum_repr x).symm
      _=∑i,B'.repr x i•u i:=by rw [_root_.map_sum];simp only [z.map_smul,u]
#print axioms actual_london_finite_neutral_diagonalization
end
end LondonLower
