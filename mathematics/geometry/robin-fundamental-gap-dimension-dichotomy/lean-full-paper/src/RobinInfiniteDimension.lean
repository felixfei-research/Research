import RobinInteriorBumps
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 500000

def H1SmoothValue (K : Region dim) (f : Point dim→ℝ) (hf : ContDiff ℝ 1 f) : H1 K :=
  ⟨regionJet K f hf,Submodule.le_topologicalClosure _ ⟨f,hf,rfl⟩⟩

theorem H1_smooth_mass_ae (K : Region dim) (f : Point dim→ℝ) (hf : ContDiff ℝ 1 f) :
    (fun x=>H1Mass K (H1SmoothValue K f hf) x) =ᵐ[BulkMeasure K.carrier] f :=
  (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hf.continuous).coeFn_toLp

theorem H1_bump_independent (K : Region dim) {c e : Point dim} (he : ‖e‖=1) {r : ℝ}
    (hr : 0<r) (hBall : ball c r⊆K.carrier) (N : ℕ) :
    LinearIndependent ℝ (fun i : Fin N=>H1SmoothValue K (robinBump c e r hr i) (robinBump c e r hr i).contDiff) := by
  let V := fun i : Fin N=>H1SmoothValue K (robinBump c e r hr i) (robinBump c e r hr i).contDiff
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have H := congrArg (H1Mass K) ha
  rw [map_sum,map_zero] at H
  simp_rw [map_smul] at H
  let F : Point dim→ℝ := fun x=>∑ j : Fin N,a j*robinBump c e r hr j x
  have heqS (s : Finset (Fin N)) : (fun x=> (∑ j ∈ s,a j • H1Mass K (V j)) x) =ᵐ[BulkMeasure K.carrier]
      (fun x=>∑ j ∈ s,a j*robinBump c e r hr j x) := by
    have hh (j : Fin N) : (fun x=>(a j • H1Mass K (V j)) x)=ᵐ[BulkMeasure K.carrier]
      fun x=>a j*robinBump c e r hr j x :=
      (Lp.coeFn_smul _ _).trans ((H1_smooth_mass_ae K _ _).const_smul _)
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty,Pi.zero_apply] using (Lp.coeFn_zero ℝ 2 (BulkMeasure K.carrier))
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (Lp.coeFn_add _ _).trans ((hh j).add ih)
  have heq := heqS Finset.univ
  change (fun x=> (∑ j : Fin N,a j • H1Mass K (V j)) x) =ᵐ[BulkMeasure K.carrier] F at heq
  change (∑ j : Fin N,a j • H1Mass K (V j))=0 at H
  rw [H] at heq
  have h0 : F =ᵐ[BulkMeasure K.carrier] (0:Point dim→ℝ) :=
    heq.symm.trans (Lp.coeFn_zero ℝ 2 _)
  have hglobal : F =ᵐ[volume] (0:Point dim→ℝ) := by
    have hh := (ae_restrict_iff' K.open_carrier.measurableSet).mp h0
    filter_upwards [hh] with x hx
    by_cases h : x∈K.carrier
    · exact hx h
    · change (∑ j : Fin N,a j*robinBump c e r hr j x)=0
      apply Finset.sum_eq_zero
      intro j hj
      have hn : x∉tsupport (robinBump c e r hr j) := fun hmem=>h (robin_bump_support K he hr hBall j hmem)
      rw [show robinBump c e r hr j x=0 from (Function.notMem_support.mp (fun hmem=>hn (subset_tsupport _ hmem))),mul_zero]
  have hC : Continuous F:=continuous_finset_sum _ (fun j _=>continuous_const.mul (robinBump c e r hr j).continuous)
  have hE:=Measure.eq_of_ae_eq hglobal hC continuous_const
  have hI:=congrFun hE (robinBumpCenter c e r i)
  change (∑ j : Fin N,a j*robinBump c e r hr j (robinBumpCenter c e r i))=0 at hI
  simpa only [robin_bump_kronecker _ _ he _ _,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] using hI

theorem H1_infinite_dimensional (K : Region dim) : ¬FiniteDimensional ℝ (H1 K) := by
  intro hfin
  letI : FiniteDimensional ℝ (H1 K) := hfin
  obtain ⟨c,hc⟩:=K.nonempty
  obtain ⟨r,hr,hBall⟩:=Metric.isOpen_iff.mp K.open_carrier c hc
  obtain ⟨e,he⟩:=(NormedSpace.sphere_nonempty.mpr (by norm_num : (0:ℝ)≤1) : (sphere (0:Point dim) 1).Nonempty)
  have he' : ‖e‖=1:=by simpa [Metric.mem_sphere,dist_eq_norm] using he
  let N := Module.finrank ℝ (H1 K)+1
  have H := (H1_bump_independent K he' hr hBall N).fintype_card_le_finrank
  simp only [Fintype.card_fin,N] at H
  omega

#print axioms H1_bump_independent
#print axioms H1_infinite_dimensional
end RobinFull
