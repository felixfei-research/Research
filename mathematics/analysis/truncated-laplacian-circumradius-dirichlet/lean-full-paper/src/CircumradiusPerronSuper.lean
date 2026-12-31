import CircumradiusPerronEnvelope

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

set_option maxHeartbeats 1600000 in
theorem physicalPerron_envelope_super (D : Set E) (hO : IsOpen D) (hC : Convex ℝ D)
    (μ b : ℝ) (hμ : 0≤μ) (hb : 0<b)
    (hN : (physicalPerronFamily D μ b).Nonempty) :
    LargestHessianViscositySuper D μ (physicalPerronEnvelope D μ b) := by
  classical
  let v := physicalPerronEnvelope D μ b
  intro x hx φ hφ hT e he
  let ε := fun n : ℕ=>((n:ℝ)+1)⁻¹
  have hε (n : ℕ) : 0<ε n := by dsimp [ε]; positivity
  choose U hU hUx using (fun n=>physicalPerron_exists_near_value D μ b hN x (ε n) (hε n))
  have hBd (n : ℕ) (y : E) : U n y∈Icc (0:ℝ) 1 :=
    ⟨hb.le.trans ((hU n).2.1 y).1,((hU n).2.1 y).2⟩
  have hConc (n : ℕ) : ConcaveOn ℝ D (U n) :=
    physicalPerron_member_concave D hO hC μ b hμ hb _ (hU n)
  obtain ⟨L,w,hL,hLt,hwBd,hlim⟩ := bounded_pointwise_cluster U hBd
  letI : L.NeBot := hL
  have hloc0 := eventual_local_lipschitz_from_concavity D hO (fun _=>D) U hBd hConc
    (fun K _ hsub=>.of_forall (fun _=>hsub))
  have hloc (y : E) (hy : y∈D) : ∃ r : ℝ, ∃ C : ℝ≥0, 0<r ∧ ball y r⊆D ∧
      ∀ᶠ i in L, LipschitzOnWith C (U i) (ball y r) := by
    obtain ⟨r,C,hr,hsub,hLx⟩ := hloc0 y hy
    exact ⟨r,C,hr,hsub,hLx.filter_mono hLt⟩
  obtain ⟨hwC,huniform⟩ := uniform_compact_limit_of_eventual_local_lipschitz L D U w
    (fun y _=>hlim y) hloc
  have hDC (K : Set E) (hKC : IsCompact K) (hKD : K⊆D) :
      ∀ᶠ i in L, K⊆D ∧ ContinuousOn (U i) K :=
    .of_forall fun i=>⟨hKD, (hU i).1.mono (hKD.trans subset_closure)⟩
  have hwS : LargestHessianViscositySuper D μ w :=
    actual_viscosity_super_stable L D hO (fun _=>D) U w (fun _=>μ) μ
      tendsto_const_nhds hwC hDC huniform (.of_forall fun i=>(hU i).2.2)
  have hle (y : E) : v y≤w y :=
    ge_of_tendsto (hlim y) (.of_forall fun i=>physicalPerron_le_member D μ b _ (hU i) y)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hUpper : w x≤v x := by
    have ht : Tendsto (fun i=>v x+ε i) L (𝓝 (v x)) := by
      simpa using tendsto_const_nhds.add (hεlim.mono_left hLt)
    exact le_of_tendsto_of_tendsto (hlim x) ht (.of_forall fun i=>(hUx i).le)
  have hEq : w x=v x := le_antisymm hUpper (hle x)
  change _+μ*v x≤0
  rw [←hEq]
  exact hwS x hx φ hφ ⟨hT.1.trans hEq.symm,
    hT.2.mono fun y hy=>hy.trans (hle y)⟩ e he

#print axioms physicalPerron_envelope_super
end
end Circumradius
