import KlingerZeroDensityTree
noncomputable section
open Set MeasureTheory Classical Filter
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe
variable {b k : ℕ} {σ : Type*} [MeasurableSpace σ]

theorem allVacant_site_ae :
    ∀ᵐ ω ∂siteVacancyLaw (Address ⊕ ℕ) 1 (by norm_num),∀ x : Address,ω (Sum.inl x)=true := by
  rw [ae_all_iff]
  intro x
  have he : {ω : SiteField | ω (Sum.inl x)=true}=
      (↑({Sum.inl x} : Finset (Address ⊕ ℕ)) : Set (Address ⊕ ℕ)).pi (fun _=>{true}) := by ext ω; simp [Set.pi]
  have hm : MeasurableSet {ω : SiteField | ω (Sum.inl x)=true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply _)
  apply (ae_iff_measure_eq hm.nullMeasurableSet).mpr
  rw [he,measure_univ,siteVacancyLaw,Measure.infinitePi_pi]
  · simp [vacancy_bernoulli_singleton]
  · intro i hi; exact measurableSet_singleton _

theorem original_endpoint_stays_root (hb : 2≤b) (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (μ : Measure σ) [IsProbabilityMeasure μ]
    (c : WalkConvention) :
    ∀ᵐ q ∂densityWalkerLaw b μ 1,∀ n,actualWalker (by omega) (R q.1) c n q.2=[] := by
  filter_upwards [original_endpoint_full_density hb R hR μ c] with q hq
  obtain ⟨S,hS,he⟩:=hq
  obtain ⟨x,hx⟩:=Finset.card_eq_one.mp hS
  have hr : []∈actualRange (by omega : 0<b) (R q.1) c q.2 := ⟨0,rfl⟩
  rw [he,hx] at hr
  have hroot : x=[] := (Finset.mem_singleton.mp hr).symm
  intro n
  have hh : actualWalker (by omega : 0<b) (R q.1) c n q.2∈actualRange (by omega : 0<b) (R q.1) c q.2 := ⟨n,rfl⟩
  rw [he,hx,hroot] at hh
  exact Finset.mem_singleton.mp hh

#print axioms allVacant_site_ae
#print axioms original_endpoint_stays_root
end PushyBethe
