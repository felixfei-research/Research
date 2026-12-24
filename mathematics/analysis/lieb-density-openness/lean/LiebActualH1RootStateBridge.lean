import LiebActualH1Representatives

/-! A nonnegative scalar H¹₀ class on the one-particle space
is exactly an admissible physical root graph. Its strong topology
is preserved by the true measure-preserving singleton equivalence. -/
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X1" => (Fin 1→E)
local notation "J" => Fin (d+1)
local notation "Z" => ActualH1Ambient 0 d ℝ

theorem actual_H1_nonnegative_root_rep_exists (Ω : Set E) (z:Z)
    (hz : z∈actualH1ZeroSet (H:=ℝ) (actualPhysicalProductDomain 0 Ω))
    (hNN : ∀ᵐ x ∂volume,0≤z.1 x) :
    ∃ A : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω A ∧
      (∀ x,0≤A.f x) ∧ A.singletonConfig.ambient=z := by
  let G := actualH1GraphRep (actualPhysicalProductDomain 0 Ω) z hz
  have hG := actual_H1_graph_rep_spec (actualPhysicalProductDomain 0 Ω) z hz
  have hGA := actual_H1_graph_rep_ambient (actualPhysicalProductDomain 0 Ω) z hz
  obtain ⟨R,hR,hRf,hRj⟩ := actual_singleton_Dirichlet_root Ω G hG.2.2
  let e := actualSingletonParticleEquiv d
  have hp := actual_singleton_particle_measure (d:=d)
  have hNN' := (hp.symm e).quasiMeasurePreserving.ae hNN
  have ha : ∀ᵐ x ∂volume,0≤R.f x := by
    filter_upwards [hNN',hRf] with x hx hy
    rw [hy,hG.1]
    exact hx
  let A := actualNonnegativeRootRepresentative R ha
  have hA := actual_nonnegative_root_rep_spec R ha
  have hEq : A.singletonConfig.ambient=G.ambient := by
    apply actual_H1_ambient_eq_of_classes
    · have h := hp.quasiMeasurePreserving.ae (hA.2.1.trans hRf)
      filter_upwards [h] with x hx
      change A.f (e x)=G.value x
      simpa only [e,MeasurableEquiv.symm_apply_apply] using hx
    · intro i
      have h := hp.quasiMeasurePreserving.ae (hRj i.2)
      filter_upwards [h] with x hx
      change A.df i.2 (e x)=G.jet i x
      rw [hA.2.2]
      have hi : i.1=0 := by omega
      simpa only [e,MeasurableEquiv.symm_apply_apply,←hi,Prod.eta] using hx
  exact ⟨A,actual_nonnegative_root_rep_supported Ω R ha hR,hA.1,hEq.trans hGA⟩

theorem actual_root_singleton_ambient_mass (A : ActualPhysicalRootApprox d) (z:Z) (hz : A.singletonConfig.ambient=z) :
    (∫ x,(A.f x)^2)=∫ x:X1,(z.1 x)^2 := by
  let e := actualSingletonParticleEquiv d
  have hp := actual_singleton_particle_measure (d:=d)
  have h := hp.integral_comp e.measurableEmbedding (fun x=>A.f x^2)
  rw [←h]
  apply integral_congr_ae
  filter_upwards [(actual_H1_ambient_class_ae A.singletonConfig z hz).1] with x hx
  change A.f (e x)=z.1 x at hx
  rw [hx]

theorem actual_root_singleton_ambient_nonnegative (A : ActualPhysicalRootApprox d) (z:Z)
    (hz : A.singletonConfig.ambient=z) (hA : ∀ x,0≤A.f x) :
    ∀ᵐ x ∂volume,0≤z.1 x := by
  filter_upwards [(actual_H1_ambient_class_ae A.singletonConfig z hz).1] with x hx
  rw [←hx]
  exact hA _

theorem actual_root_singleton_strong_iff (A : ℕ→ActualPhysicalRootApprox d) (A0 : ActualPhysicalRootApprox d) :
    Tendsto (fun n=>(A n).singletonConfig.ambient) atTop (𝓝 A0.singletonConfig.ambient) ↔
    Tendsto (fun n=>∫ x,((A n).f x-A0.f x)^2) atTop (𝓝 0) ∧
      ∀ j,Tendsto (fun n=>∫ x,((A n).df j x-A0.df j x)^2) atTop (𝓝 0) := by
  let e := actualSingletonParticleEquiv d
  have hp := actual_singleton_particle_measure (d:=d)
  have heV n : (∫ x,‖(A n).singletonConfig.value x-A0.singletonConfig.value x‖^2)=∫ x,((A n).f x-A0.f x)^2 := by
    simpa only [ActualPhysicalRootApprox.singletonConfig,Real.norm_eq_abs,sq_abs] using
      hp.integral_comp e.measurableEmbedding (fun x=>((A n).f x-A0.f x)^2)
  have heJ n i : (∫ x,‖(A n).singletonConfig.jet i x-A0.singletonConfig.jet i x‖^2)=∫ x,((A n).df i.2 x-A0.df i.2 x)^2 := by
    simpa only [ActualPhysicalRootApprox.singletonConfig,Real.norm_eq_abs,sq_abs] using
      hp.integral_comp e.measurableEmbedding (fun x=>((A n).df i.2 x-A0.df i.2 x)^2)
  rw [actual_H1_ambient_strong_iff]
  simp_rw [heV,heJ]
  constructor
  · rintro ⟨hV,hD⟩
    exact ⟨hV,fun j=>hD (0,j)⟩
  · rintro ⟨hV,hD⟩
    exact ⟨hV,fun i=>hD i.2⟩

#print axioms actual_H1_nonnegative_root_rep_exists
#print axioms actual_root_singleton_ambient_mass
#print axioms actual_root_singleton_ambient_nonnegative
#print axioms actual_root_singleton_strong_iff
end LiebFiniteSpinSewing
