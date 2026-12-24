import LiebActualH1DensitySegment

/-! The actual full simultaneous position-spin alternating
Dirichlet H¹ graph classes form a closed real linear subspace. -/
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {m d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "V" => ActualSpinFibre (m+1) s K
local notation "B" => ActualSpinString (m+1) s
local notation "J" => Fin (m+2)
local notation "Z" => ActualH1Ambient (m+1) d V
local notation "L" => Lp V 2 (volume:Measure X)

def actualAlternatingClass (v:L) : Prop :=
  ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,∀ b:B,
    v (actualPhysicalPermute σ x) (fun j=>b (σ j))=actualRealPermutationSign σ • v x b

theorem actual_alternating_class_zero : actualAlternatingClass (0:L) := by
  intro σ
  have h:=Lp.coeFn_zero V 2 (volume:Measure X)
  have hp:=(actual_physical_permute_measure (d:=d) σ).quasiMeasurePreserving.ae h
  filter_upwards [h,hp] with x hx hy
  intro b
  change (0:L) (actualPhysicalPermute σ x) (fun j=>b (σ j))=_
  rw [hy,hx]
  simp

theorem actual_alternating_class_add (v w:L) (hv:actualAlternatingClass v) (hw:actualAlternatingClass w) :
    actualAlternatingClass (v+w) := by
  intro σ
  have h:=Lp.coeFn_add v w
  have hp:=(actual_physical_permute_measure (d:=d) σ).quasiMeasurePreserving.ae h
  filter_upwards [h,hp,hv σ,hw σ] with x hx hy ha hb
  intro b
  change (v+w) (actualPhysicalPermute σ x) (fun j=>b (σ j))=_
  rw [hy,hx]
  simp only [Pi.add_apply,PiLp.add_apply,ha b,hb b,smul_add]

theorem actual_alternating_class_scale (a:ℝ) (v:L) (hv:actualAlternatingClass v) :
    actualAlternatingClass (a • v) := by
  intro σ
  have h:=Lp.coeFn_smul a v
  have hp:=(actual_physical_permute_measure (d:=d) σ).quasiMeasurePreserving.ae h
  filter_upwards [h,hp,hv σ] with x hx hy hvx
  intro b
  change (a • v) (actualPhysicalPermute σ x) (fun j=>b (σ j))=_
  rw [hy,hx]
  simp only [Pi.smul_apply,PiLp.smul_apply,hvx b,smul_comm a (actualRealPermutationSign σ)]

def actualAlternatingSubmodule : Submodule ℝ L where
  carrier:= {v | actualAlternatingClass v}
  zero_mem':=actual_alternating_class_zero
  add_mem':=fun hv hw=>actual_alternating_class_add _ _ hv hw
  smul_mem':=actual_alternating_class_scale

theorem actual_alternating_submodule_closed :
    IsClosed (actualAlternatingSubmodule (m:=m) (d:=d) (s:=s) (K:=K) : Set L) := by
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨v,hv,hT⟩:=mem_closure_iff_seq_limit.mp hz
  obtain ⟨ns,hns,hAe⟩ := (tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
  change actualAlternatingClass z
  intro σ
  have hL:∀ᵐ x ∂volume,∀ n,∀ b:B,(v (ns n)) (actualPhysicalPermute σ x) (fun j=>b (σ j))=
      actualRealPermutationSign σ • (v (ns n)) x b := ae_all_iff.mpr fun n=>(hv (ns n)) σ
  have hPerm:=(actual_physical_permute_measure (d:=d) σ).quasiMeasurePreserving.ae hAe
  filter_upwards [hAe,hPerm,hL] with x hx hy hLaw
  intro b
  have h1 := ((PiLp.proj (𝕜:=ℝ) 2 (fun _ : B=>K) (fun j=>b (σ j))).continuous.tendsto _).comp hy
  have h2 := ((PiLp.proj (𝕜:=ℝ) 2 (fun _ : B=>K) b).continuous.tendsto _).comp hx
  have h3: Tendsto (fun n=>actualRealPermutationSign σ • (v (ns n)) x b) atTop
      (𝓝 (actualRealPermutationSign σ • z x b)) := h2.const_smul _
  exact tendsto_nhds_unique (show Tendsto (fun n=>(v (ns n)) (actualPhysicalPermute σ x) (fun j=>b (σ j))) atTop
      (𝓝 (z (actualPhysicalPermute σ x) (fun j=>b (σ j)))) from h1)
    (h3.congr' (Eventually.of_forall fun n=>(hLaw n b).symm))

def actualFermionLinearSubmodule (Ω : Set E) : Submodule ℝ Z :=
  actualH1ZeroSubmodule (actualPhysicalProductDomain (m+1) Ω) ⊓
    actualAlternatingSubmodule.comap (LinearMap.fst ℝ L ((J×Fin (d+1))→L))

theorem actual_fermion_linear_submodule_closed (Ω : Set E) :
    IsClosed (actualFermionLinearSubmodule (m:=m) (s:=s) (K:=K) Ω : Set Z) := by
  exact (actual_H1_zero_closed _).inter (actual_alternating_submodule_closed.preimage continuous_fst)

theorem actual_fermion_linear_submodule_member (Ω : Set E) (z:Z) :
    z∈actualFermionLinearSubmodule Ω ↔
      z∈actualH1ZeroSet (actualPhysicalProductDomain (m+1) Ω) ∧ actualAlternatingClass z.1 := by
  rw [actualFermionLinearSubmodule,Submodule.mem_inf,Submodule.mem_comap]
  rfl

#print axioms actual_alternating_class_zero
#print axioms actual_alternating_class_add
#print axioms actual_alternating_class_scale
#print axioms actual_alternating_submodule_closed
#print axioms actual_fermion_linear_submodule_closed
#print axioms actual_fermion_linear_submodule_member
end LiebFiniteSpinSewing
