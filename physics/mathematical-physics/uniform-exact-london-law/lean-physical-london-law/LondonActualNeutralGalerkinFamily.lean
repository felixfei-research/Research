import LondonActualFiniteNeutralDiagonalization
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J:Type*} [Fintype J]

/-- Every finite family in the genuine local H¹ domain is contained
in a mass-orthonormal form-diagonal Galerkin family containing the
actual neutral ground state as its vacuum. This includes arbitrarily
chosen literal compact-core test functions. No local diagonalizing
family is required as an external premise. -/
theorem actual_london_neutral_galerkin_family (hDim:Module.finrank ℝ E=3)
    (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x,0≤W x ∧ W x≤δ)
    (ℓ:ℝ)(g:LondonAtomicH1Graph μ)(hg:g∈londonAtomicDirichlet μ ℓ)(hMg:‖g.1‖=1)
    (hE:londonNeutralShellEnergy μ W g=londonNeutralDirichletInf μ W ℓ)
    {γ:ℝ}(hγ:0<γ)(hGap:∀v:LondonAtomicH1Graph μ,v∈londonAtomicDirichlet μ ℓ→
      ⟪v.1,g.1⟫_ℝ=0→γ*‖v.1‖^2≤londonNeutralShellEnergy μ W v-londonNeutralDirichletInf μ W ℓ*‖v.1‖^2)
    (f:J→LondonAtomicH1Graph μ)(hf:∀j,f j∈londonAtomicDirichlet μ ℓ):
    ∃(n:ℕ)(u:Option (Fin n)→LondonAtomicH1Graph μ)(a:Fin n→ℝ),
      u none=g ∧ (∀i,u i∈londonAtomicDirichlet μ ℓ) ∧ (∀i,γ≤a i) ∧
      (∀i j,⟪(u i).1,(u j).1⟫_ℝ=if i=j then 1 else 0) ∧
      (∀i j,londonNeutralBilinear μ W hW hδ hB (u i) (u j)-londonNeutralDirichletInf μ W ℓ*⟪(u i).1,(u j).1⟫_ℝ=
        if i=j then i.elim 0 a else 0) ∧
      (∀j,∃c:Option (Fin n)→ℝ,f j=∑i,c i•u i):=by
  classical
  let D:=londonAtomicDirichlet μ ℓ
  let e:=londonNeutralDirichletInf μ W ℓ
  let B:=londonNeutralBilinear μ W hW hδ hB
  let m:=fun j:J=>⟪(f j).1,g.1⟫_ℝ
  let v:=fun j:J=>f j-m j•g
  let V:=Submodule.span ℝ (range v)
  letI:FiniteDimensional ℝ V:=FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have hv(j:J):v j∈D:=D.sub_mem (hf j) (D.smul_mem _ hg)
  have hV:V≤D:=Submodule.span_le.mpr (range_subset_iff.mpr hv)
  have hOrV(w:LondonAtomicH1Graph μ)(hw:w∈V):⟪w.1,g.1⟫_ℝ=0:=by
    unfold V at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j,rfl⟩:=hw
      change ⟪(f j).1-m j•g.1,g.1⟫_ℝ=0
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hMg,one_pow,mul_one]
      exact sub_self _
    | zero =>simp
    | add x y hx hy hx0 hy0 =>
      change ⟪x.1+y.1,g.1⟫_ℝ=0
      rw [inner_add_left,hx0,hy0,add_zero]
    | smul t x hx hx0 =>
      change ⟪t•x.1,g.1⟫_ℝ=0
      rw [real_inner_smul_left,hx0,mul_zero]
  obtain ⟨w,a,hw,hOrt,hDiag,hSpan⟩:=actual_london_finite_neutral_diagonalization μ hDim W hW hδ hB ℓ e V hV
  let n:=Module.finrank ℝ V
  let u:Option (Fin n)→LondonAtomicH1Graph μ:=fun i=>i.elim g w
  have hU(i:Option (Fin n)):u i∈D:=by
    cases i with
    | none => exact hg
    | some i => exact hV (hw i)
  have hWg(j:Fin n):⟪(w j).1,g.1⟫_ℝ=0:=hOrV _ (hw _)
  have hgW(j:Fin n):⟪g.1,(w j).1⟫_ℝ=0:=by rw [real_inner_comm,hWg]
  have hgg:⟪g.1,g.1⟫_ℝ=1:=by rw [real_inner_self_eq_norm_sq,hMg,one_pow]
  have hA(j:Fin n):γ≤a j:=by
    have H:=hDiag j j
    simp only [if_pos rfl] at H
    rw [london_neutral_bilinear_diag] at H
    have hM:‖(w j).1‖^2=1:=by rw [←real_inner_self_eq_norm_sq,hOrt,if_pos rfl]
    rw [real_inner_self_eq_norm_sq,hM] at H
    have L:=hGap (w j) (hV (hw j)) (hWg j)
    rw [hM,mul_one] at L
    exact L.trans_eq H
  have hWeak:=actual_london_neutral_dirichlet_weak_eigen μ hDim W hW hδ hB ℓ g hg hMg hE
  refine ⟨n,u,a,rfl,hU,hA,?_,?_,?_⟩
  · intro i j
    cases i <;> cases j
    · exact hgg
    · simpa [u] using hgW _
    · simpa [u] using hWg _
    · simpa [u] using hOrt _ _
  · intro i j
    cases i <;> cases j
    · change B g g-e*⟪g.1,g.1⟫_ℝ=0
      exact sub_eq_zero.mpr (hWeak g hg)
    · rename_i j
      change B g (w j)-e*⟪g.1,(w j).1⟫_ℝ=0
      exact sub_eq_zero.mpr (hWeak (w j) (hV (hw j)))
    · rename_i i
      change B (w i) g-e*⟪(w i).1,g.1⟫_ℝ=0
      unfold B
      rw [london_neutral_bilinear_symm,real_inner_comm g.1 (w i).1]
      exact sub_eq_zero.mpr (hWeak (w i) (hV (hw i)))
    · rename_i i j
      simpa [u,e,B] using hDiag i j
  · intro j
    obtain ⟨c,hc⟩:=hSpan (v j) (Submodule.subset_span (mem_range_self j))
    refine ⟨fun i=>i.elim (m j) c,?_⟩
    rw [Fintype.sum_option]
    change f j=m j•g+∑i,c i•w i
    rw [←hc]
    unfold v
    abel
#print axioms actual_london_neutral_galerkin_family
end
end LondonLower
