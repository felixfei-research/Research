import ScottFermionicCompactAverage

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d N s M:ℕ}
local notation "L" => Lp (SpinSpace N s) 2 (volume:Measure (Space (d+3)))
local notation "G" => Equiv.Perm (Fin N)
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
local notation "A" => actualFreeKinetic (H:=SpinSpace N s) (d:=d+3)
set_option maxHeartbeats 2000000

def electronFreeDom (idx:Fin (d+3)≃Fin N×Fin 3)(σ:G)(u:(A).domain):
    electronExchange (s:=s) idx σ (u:L)∈(A).domain:=
  physical_symmetry_domain _ _ u

theorem electron_free_commute (idx:Fin (d+3)≃Fin N×Fin 3)(σ:G)(u:(A).domain):
    A ⟨electronExchange idx σ (u:L),electronFreeDom idx σ u⟩=electronExchange idx σ (A u):=
  physical_symmetry_free_commute _ _ _

structure FermionicCompactGraphSeq (idx:Fin (d+3)≃Fin N×Fin 3)(u:(A).domain) where
  field:ℕ→Space (d+3)→SpinSpace N s
  smooth:∀ n,ContDiff ℝ ∞s (field n)
  compact:∀ n,HasCompactSupport (field n)
  anti:∀ n,compactSmoothL2 (field n) ((contDiff_infty.mp (smooth n)) 0) (compact n) ∈ fermionicSector idx
  strongU:Tendsto (fun n=>compactSmoothL2 (field n) ((contDiff_infty.mp (smooth n)) 0) (compact n)) atTop (𝓝 (u:L))
  strongFree:Tendsto (fun n=>A (compactFreeDom (field n) ((contDiff_infty.mp (smooth n)) 2) (compact n))) atTop (𝓝 (A u))

/-- Compact smooth fermionic approximants in the full genuine H²
graph. The orthogonal average acts on the actual labeled smooth compact
core, rather than assuming density of antisymmetric test fields. -/
def fermionicCompactGraphSequence (idx:Fin (d+3)≃Fin N×Fin 3)(u:(A).domain)
    (hu:(u:L)∈fermionicSector idx):FermionicCompactGraphSeq idx u:=by
  let q:=smooth_compact_component_graph_sequence Finset.univ u
  let P:=characterAverage (electronExchange (s:=s) idx) electronSign
  let f:=fun n=>averagePhysicalField idx (q.seq n)
  have hC (n:ℕ):ContDiff ℝ ∞s (f n):=average_physical_smooth idx _ (q.smooth n)
  have hS (n:ℕ):HasCompactSupport (f n):=average_physical_compact idx _ (q.compact n)
  have hf (n:ℕ):compactSmoothL2 (f n) ((contDiff_infty.mp (hC n)) 0) (hS n)=
      P (compactSmoothL2 (q.seq n) ((contDiff_infty.mp (q.smooth n)) 0) (q.compact n)):=
    average_physical_l2_eq idx _ (q.smooth n) (q.compact n)
  let v:=fun n=>compactFreeDom (q.seq n) ((contDiff_infty.mp (q.smooth n)) 2) (q.compact n)
  let w:=fun n=>symmetryDomainAverage (electronExchange (s:=s) idx) electronSign A (electronFreeDom idx) (v n)
  have hw (n:ℕ):compactFreeDom (f n) ((contDiff_infty.mp (hC n)) 2) (hS n)=w n:=by
    apply Subtype.ext
    change compactSmoothL2 (f n) ((contDiff_infty.mp (hC n)) 0) (hS n)=(w n:L)
    rw [hf,symmetry_domain_average_coe]
    rfl
  have huP:P (u:L)=(u:L):=character_average_fixes _ _ electron_sign_square ⟨_,hu⟩
  have ha:(A u)∈fermionicSector idx:=character_sector_invariant _ _ _ (electronFreeDom idx) (electron_free_commute idx) u hu
  have haP:P (A u)=A u:=character_average_fixes _ _ electron_sign_square ⟨_,ha⟩
  refine ⟨f,hC,hS,?_,?_,?_⟩
  · intro n
    rw [hf]
    exact fermionic_projection idx _
  · have h:=P.continuous.continuousAt.tendsto.comp q.strongU
    rw [huP] at h
    exact h.congr (fun n=>(hf n).symm)
  · have h:=q.strongComponent
    rw [component_full_eq] at h
    have hv:Tendsto (fun n=>A (v n)) atTop (𝓝 (A u)):=h.congr (fun n=>(compact_free_map _ _ _).symm)
    have hp:=P.continuous.continuousAt.tendsto.comp hv
    rw [haP] at hp
    apply hp.congr
    intro n
    rw [hw,symmetry_average_commute _ _ _ _ (electron_free_commute idx)]
    rfl

end
end ScottKinetic
#print axioms ScottKinetic.fermionicCompactGraphSequence
