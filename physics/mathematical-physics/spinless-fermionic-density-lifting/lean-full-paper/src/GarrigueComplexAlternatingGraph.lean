import GarrigueComplexGraphHilbert

noncomputable section
open scoped ENNReal
open MeasureTheory Filter Set Topology
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {N d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "L" => Lp ℂ 2 (volume:Measure X)

def complexAlternatingClass (v:L) : Prop :=
  ∀ σ:Equiv.Perm (Fin (N+1)),∀ᵐ x ∂volume,
    v (actualPhysicalPermute σ x)=actualRealPermutationSign σ • v x

def complexAlternatingSubmodule : Submodule ℂ L where
  carrier:={v|complexAlternatingClass v}
  zero_mem':=by
    intro σ
    have h:=Lp.coeFn_zero ℂ 2 (volume:Measure X)
    filter_upwards [h,(actual_physical_permute_measure (d:=d) σ).quasiMeasurePreserving.ae h] with x hx hy
    change (0:L) (actualPhysicalPermute σ x)=_
    rw [hy,hx]
    simp
  add_mem':=by
    intro v w hv hw σ
    have h:=Lp.coeFn_add v w
    filter_upwards [h,(actual_physical_permute_measure (d:=d) σ).quasiMeasurePreserving.ae h,hv σ,hw σ] with x hx hy ha hb
    change (v+w) (actualPhysicalPermute σ x)=_
    rw [hy,hx]
    simp only [Pi.add_apply,ha,hb,smul_add]
  smul_mem':=by
    intro a v hv σ
    have h:=Lp.coeFn_smul a v
    filter_upwards [h,(actual_physical_permute_measure (d:=d) σ).quasiMeasurePreserving.ae h,hv σ] with x hx hy hV
    change (a • v) (actualPhysicalPermute σ x)=_
    rw [hy,hx]
    simp only [Pi.smul_apply,hV,smul_comm a (actualRealPermutationSign σ)]

theorem complexAlternatingSubmodule_closed :
    IsClosed (complexAlternatingSubmodule (N:=N) (d:=d):Set L) := by
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨v,hv,hT⟩:=mem_closure_iff_seq_limit.mp hz
  obtain ⟨ns,hns,hAe⟩ := (tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
  change complexAlternatingClass z
  intro σ
  have hL:∀ᵐ x ∂volume,∀ n,v (ns n) (actualPhysicalPermute σ x)=
      actualRealPermutationSign σ • v (ns n) x := ae_all_iff.mpr fun n=>(hv (ns n)) σ
  have hPerm:=(actual_physical_permute_measure (d:=d) σ).quasiMeasurePreserving.ae hAe
  filter_upwards [hAe,hPerm,hL] with x hx hy hLaw
  exact tendsto_nhds_unique hy ((hx.const_smul (actualRealPermutationSign σ)).congr'
    (Eventually.of_forall fun n=>(hLaw n).symm))

def complexFermionGraph (Ω:Set X) : Submodule ℂ (complexH1HilbertSubspace Ω) :=
  complexAlternatingSubmodule.comap (complexH1ValueMap Ω).toLinearMap

instance (Ω:Set X) : CompleteSpace (complexFermionGraph Ω) := by
  letI : IsClosed (complexFermionGraph Ω : Set (complexH1HilbertSubspace Ω)) :=
    complexAlternatingSubmodule_closed.preimage (complexH1ValueMap Ω).continuous
  exact IsClosed.completeSpace_coe

def complexFermionValueMap (Ω:Set X) : complexFermionGraph Ω→L[ℂ] L :=
  (complexH1ValueMap Ω).comp (complexFermionGraph Ω).subtypeL

theorem complexFermionValueMap_injective (Ω:Set X) : Function.Injective (complexFermionValueMap Ω) := by
  intro x y he
  apply Subtype.ext
  exact complexH1ValueMap_injective Ω he

theorem complexFermionValueMap_alternating {Ω:Set X} (z:complexFermionGraph Ω) :
    complexAlternatingClass (complexFermionValueMap Ω z) := z.property

#print axioms complexAlternatingSubmodule_closed
#print axioms complexFermionValueMap_injective
#print axioms complexFermionValueMap_alternating
end GarrigueFull
