import RobinEigenPrefixFirst
import RobinThinGroundEven
import RobinQEigenAlgebra
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
set_option maxHeartbeats 1300000
section Generic
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
theorem prefix_mass_normalized_vectors {J : H→L[ℝ]F} {d : ℕ} (P : EndoEigenPrefix J d) :
    ∃ u : Fin d→H,Orthonormal ℝ (J∘u) ∧ ∀ i,endoGram J (u i)=P.μ i•u i := by
  let C (i : Fin d) := (Real.sqrt (P.μ i))⁻¹
  let u (i : Fin d) := C i • P.v i
  have hC (i : Fin d) : C i^2=(P.μ i)⁻¹ := by
    dsimp [C]
    rw [inv_pow,Real.sq_sqrt (P.pos i).le]
  refine ⟨u,?_,?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    change ⟪J (C i • P.v i),J (C j • P.v j)⟫_ℝ=_
    rw [←endo_gram_inner,map_smul,real_inner_smul_left,real_inner_smul_right,P.eigen,
      real_inner_smul_right,orthonormal_iff_ite.mp P.orthonormal i j]
    by_cases h:i=j
    · subst j
      simp only [if_true,mul_one]
      rw [show C i*(C i*(P.μ i))=C i^2*P.μ i by ring,hC,inv_mul_cancel₀ (P.pos i).ne']
    · simp [h]
  · intro i
    change endoGram J (C i•P.v i)=P.μ i•(C i•P.v i)
    rw [map_smul,P.eigen,smul_comm]
end Generic
variable {dim : ℕ} [Nontrivial (Point dim)]
theorem robin_physical_eigenpair (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β) :
    ∃ u v : H1 K.region,‖H1Mass K.region u‖=1 ∧ ‖H1Mass K.region v‖=1 ∧
      ⟪H1Mass K.region u,H1Mass K.region v⟫_ℝ=0 ∧
      WeakRobinEigen K β (robinEigenvalue K β 0) u ∧ WeakRobinEigen K β (robinEigenvalue K β 1) v := by
  let P:=robinEigenPrefix K β 1
  let Q:=robinEigenPrefix K β 2
  let J:=robinEnergyMass K β
  obtain ⟨w,hw,he⟩:=prefix_mass_normalized_vectors (H:=RobinEnergySpace K β) (F:=BulkL2 K.region.carrier) Q
  let u:=(robinEnergyEquiv K β).symm (w 0)
  let v:=(robinEnergyEquiv K β).symm (w 1)
  have hμ:=prefix_top_unique (H:=RobinEnergySpace K β) (F:=BulkL2 K.region.carrier) J P Q
  have hu : WeakRobinEigen K β (robinEigenvalue K β 0) u := by
    change WeakRobinEigen K β ((P.μ 0)⁻¹-1) u
    rw [hμ]
    exact fun y=>robin_gram_weak_equation K hβ (w 0) (Q.pos 0) (he 0) y
  have hv : WeakRobinEigen K β (robinEigenvalue K β 1) v :=
    fun y=>robin_gram_weak_equation K hβ (w 1) (Q.pos 1) (he 1) y
  exact ⟨u,v,hw.norm_eq_one 0,hw.norm_eq_one 1,hw.inner_eq_zero (by decide : (0:Fin 2)≠1),hu,hv⟩
#print axioms prefix_mass_normalized_vectors
#print axioms robin_physical_eigenpair
end RobinFull
