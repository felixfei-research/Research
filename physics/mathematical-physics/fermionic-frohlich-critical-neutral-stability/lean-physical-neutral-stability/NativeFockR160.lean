import NativeFockR159
noncomputable section
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure ι n):=physical_sector_measure_haar n
local instance (n:ℕ):(physicalSectorMeasure ι n).Regular:=physical_sector_measure_regular n

theorem physical_joint_graph_weak_forward {q n:ℕ}(g:PhysicalSectorGraph ι q n)
    (h:g∈physicalSectorKineticDomain ι q n):physicalWeakJointGraph g:=by
  intro j L f hf hc
  have H:=physical_sector_graph_distributional_readout g h j L f hf hc
  have h1:(∫ x,(physicalReadoutLp L (g.2 j)) x*f x ∂physicalSectorMeasure ι n)=
      (∫ x,L ((g.2 j) x)*f x ∂physicalSectorMeasure ι n):=by
    apply integral_congr_ae
    filter_upwards [ContinuousLinearMap.coeFn_compLpL L (g.2 j)] with x hx
    change physicalReadoutLp L (g.2 j) x=L ((g.2 j) x) at hx
    rw [hx]
  have h2:(∫ x,(physicalReadoutLp L g.1) x*deriv (fun t:ℝ=>f (x+t•(electronicDirection j.1 (physBasis j.2),(0:Sector n)))) 0 ∂physicalSectorMeasure ι n)=
      (∫ x,L (g.1 x)*deriv (fun t:ℝ=>f (x+t•(electronicDirection j.1 (physBasis j.2),(0:Sector n)))) 0 ∂physicalSectorMeasure ι n):=by
    apply integral_congr_ae
    filter_upwards [ContinuousLinearMap.coeFn_compLpL L g.1] with x hx
    change physicalReadoutLp L g.1 x=L (g.1 x) at hx
    rw [hx]
  rw [h1,h2] at H
  exact H

def physicalSpinLp {q n:ℕ}(s:ι→Fin q):PhysicalSectorL2 ι q n→L[ℂ]Lp ℂ 2 (physicalSectorMeasure ι n):=
  (EuclideanSpace.proj s).compLpL 2 (physicalSectorMeasure ι n)

def physicalPullbackLp {q n:ℕ}(π:Equiv.Perm ι)(τ:Equiv.Perm (Fin n)):
    PhysicalSectorL2 ι q n→ₗᵢ[ℂ]PhysicalSectorL2 ι q n:=
  Lp.compMeasurePreservingₗᵢ ℂ (physicalJointPermEquiv π τ) (physical_joint_perm_preserving π τ)

theorem physical_spin_pullback_ae {q n:ℕ}(s:ι→Fin q)(π:Equiv.Perm ι)(τ:Equiv.Perm (Fin n))
    (g:PhysicalSectorL2 ι q n):
    ∀ᵐ x ∂physicalSectorMeasure ι n,physicalSpinLp s (physicalPullbackLp π τ g) x=g (physicalJointPerm π τ x) s:=by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (EuclideanSpace.proj s : ComplexSpinTensor ι q→L[ℂ]ℂ) (physicalPullbackLp π τ g),
    Lp.coeFn_compMeasurePreserving g (physical_joint_perm_preserving π τ)] with x h1 h2
  change physicalSpinLp s (physicalPullbackLp π τ g) x=(physicalPullbackLp π τ g) x s at h1
  change (physicalPullbackLp π τ g) x=g (physicalJointPermEquiv π τ x) at h2
  rw [h1,h2,physical_joint_perm_equiv_apply]

theorem physical_spin_Lp_ae {q n:ℕ}(s:ι→Fin q)(g:PhysicalSectorL2 ι q n):
    ∀ᵐ x ∂physicalSectorMeasure ι n,physicalSpinLp s g x=g x s:=
by
  have H:=ContinuousLinearMap.coeFn_compLpL (EuclideanSpace.proj s : ComplexSpinTensor ι q→L[ℂ]ℂ) g
  exact H

theorem physical_AE_fermion_iff_Lp {q n:ℕ}(g:PhysicalSectorL2 ι q n):
    physicalAEFermionic g ↔ ∀ i j:ι,i≠j→∀s:ι→Fin q,
      physicalSpinLp (s∘Equiv.swap i j) (physicalPullbackLp (Equiv.swap i j) 1 g)=-physicalSpinLp s g:=by
  constructor
  · intro h i j hij s
    apply Lp.ext
    filter_upwards [h i j hij s,physical_spin_pullback_ae (s∘Equiv.swap i j) (Equiv.swap i j) 1 g,
      physical_spin_Lp_ae s g,Lp.coeFn_neg (physicalSpinLp s g)] with x h0 h1 h2 h3
    rw [h1,h0,h3]
    change -g x s= -(physicalSpinLp s g x)
    rw [h2]
  · intro h i j hij s
    filter_upwards [physical_spin_pullback_ae (s∘Equiv.swap i j) (Equiv.swap i j) 1 g,
      physical_spin_Lp_ae s g,Lp.coeFn_neg (physicalSpinLp s g)] with x h1 h2 h3
    rw [h i j hij s,h3] at h1
    change -(physicalSpinLp s g x)=_ at h1
    rw [h2] at h1
    exact h1.symm

theorem physical_AE_boson_iff_Lp {q n:ℕ}(g:PhysicalSectorL2 ι q n):
    physicalAEBosonic g ↔ ∀ τ:Equiv.Perm (Fin n),∀s:ι→Fin q,
      physicalSpinLp s (physicalPullbackLp 1 τ g)=physicalSpinLp s g:=by
  constructor
  · intro h τ s
    apply Lp.ext
    filter_upwards [h τ s,physical_spin_pullback_ae s 1 τ g,physical_spin_Lp_ae s g] with x h0 h1 h2
    rw [h1,h0,h2]
  · intro h τ s
    filter_upwards [physical_spin_pullback_ae s 1 τ g,physical_spin_Lp_ae s g] with x h1 h2
    rw [h τ s,h2] at h1
    exact h1.symm

theorem physical_ae_fermionic_closed {q n:ℕ}:IsClosed {g:PhysicalSectorL2 ι q n|physicalAEFermionic g}:=by
  have H:{g:PhysicalSectorL2 ι q n|physicalAEFermionic g}=
      ⋂i:ι,⋂j:ι,⋂_h:i≠j,⋂s:ι→Fin q,
        {g|physicalSpinLp (s∘Equiv.swap i j) (physicalPullbackLp (Equiv.swap i j) 1 g)=-physicalSpinLp s g}:=by
    ext g
    simp only [mem_setOf_eq,mem_iInter]
    exact physical_AE_fermion_iff_Lp g
  rw [H]
  apply isClosed_iInter;intro i
  apply isClosed_iInter;intro j
  apply isClosed_iInter;intro h
  apply isClosed_iInter;intro s
  exact isClosed_eq ((physicalSpinLp (s∘Equiv.swap i j)).continuous.comp (physicalPullbackLp (Equiv.swap i j) 1).continuous)
    (physicalSpinLp s).continuous.neg

theorem physical_ae_bosonic_closed {q n:ℕ}:IsClosed {g:PhysicalSectorL2 ι q n|physicalAEBosonic g}:=by
  have H:{g:PhysicalSectorL2 ι q n|physicalAEBosonic g}=
      ⋂τ:Equiv.Perm (Fin n),⋂s:ι→Fin q,
        {g|physicalSpinLp s (physicalPullbackLp 1 τ g)=physicalSpinLp s g}:=by
    ext g
    simp only [mem_setOf_eq,mem_iInter]
    exact physical_AE_boson_iff_Lp g
  rw [H]
  apply isClosed_iInter;intro τ
  apply isClosed_iInter;intro s
  exact isClosed_eq ((physicalSpinLp s).continuous.comp (physicalPullbackLp 1 τ).continuous) (physicalSpinLp s).continuous

end NeutralFrohlichFock
