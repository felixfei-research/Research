import GarriguePhysicalColumnGrid

set_option maxHeartbeats 8000000
noncomputable section
open scoped ENNReal BigOperators
open MeasureTheory Set Filter Topology
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ} {ι:Type*} [Countable ι]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "Y" => PhysicalConfig d N
local notation "P" => PhysicalPoint d
local notation "I" => PhysicalAxis d N
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "V" => complexFermionGraph

theorem physicalGrid_covers_cube {s R:ℝ} (hs:0<s) (m:ℕ) (hm:2*R≤(m:ℝ)*s) :
    configurationCube d N (-R) R ⊆ ⋃ j,physicalGridSets (N:=N) (d:=d) s (-R) m j := by
  have hsub:= configurationCube_subset (d:=d) (n:=N) (a:=-R) (b:=R) (a':=-R) (b':=-R+(m:ℝ)*s)
    le_rfl (by linarith)
  intro y hy
  obtain ⟨k,hk⟩:=mem_iUnion.mp (configurationCube_covered d N m (-R) hs (hsub hy))
  refine mem_iUnion.mpr ⟨Fintype.equivFin (BoxIndex d N m) k,?_⟩
  simpa [physicalGridSets] using hk

theorem physicalColumnGrid_tight {Ω:Set X} (p:ℕ→lp (fun _:ι=>V Ω) 2)
    (a:ℕ→P→ℝ) (a₀:P→ℝ) (hMeas:∀ n,Measurable (a n)) (hMeas₀:Measurable a₀)
    (hI:∀ n,Integrable (fun x=>a n x^2) volume) (hI₀:Integrable (fun x=>a₀ x^2) volume)
    (hρ:∀ n,physicalColumnDensity (p n)=ᵐ[volume] fun x=>a n x^2)
    (hConv:Tendsto (fun n=>∫ x,(a n x-a₀ x)^2) atTop (𝓝 0))
    (B:ℝ) (hB:∀ n,(∑' j,physicalKinetic (p n j))≤B)
    {η:ℝ} (hη:0<η) :
    ∃ (s:ℝ) (hs:0<s) (o:ℝ) (m:ℕ),
      ∀ n,(∑' j,‖physicalGraphColumns (p n) j-(physicalGridSubspace (N:=N) (d:=d) hs o m).starProjection (physicalGraphColumns (p n) j)‖^2)≤η := by
  obtain ⟨R,hR,hTail⟩:=all_root_density_tails_uniform_from_L2 a a₀ hMeas hMeas₀ hI hI₀ hConv (show 0<η/2 by positivity)
  let c:ℝ := (2:ℝ)^(Fintype.card I)*(Fintype.card I:ℝ)
  let s:ℝ := min 1 (η/(2*(c*|B|+1)))
  have hc:0≤c := by dsimp [c];positivity
  have hd:0<2*(c*|B|+1) := by positivity
  have hs:0<s := by dsimp [s];positivity
  have hs1:s≤1 := min_le_left _ _
  have hs2:s≤η/(2*(c*|B|+1)) := min_le_right _ _
  have hcs:c*s^2*B≤η/2 := by
    have h1 : c*s^2*B≤c*s^2*|B| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have h2 : s^2≤s := by simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hs1 hs.le
    have h3 : s*(2*(c*|B|+1))≤η := (le_div_iff₀ hd).mp hs2
    have h4 : c*s^2*|B|≤c*s*|B| := by gcongr
    linarith [show 0≤s from hs.le]
  obtain ⟨m,hm⟩:=exists_nat_ge (2*R/s)
  have hm':2*R≤(m:ℝ)*s := (div_le_iff₀ hs).mp hm
  let S:=physicalGridSubspace (N:=N) (d:=d) hs (-R) m
  refine ⟨s,hs,-R,m,fun n=>?_⟩
  have hgrid := physicalColumnGrid_error (p n) hs (-R) m
  let U:=columnProbability (physicalGraphColumns (p n))
  have hsub := (physicalGrid_covers_cube (N:=N) (d:=d) hs m hm')
  have hcut : (∫ y in (⋃ j,physicalGridSets (N:=N) (d:=d) s (-R) m j)ᶜ,U y)≤
      ∫ y in (configurationCube d N (-R) R)ᶜ,U y :=
    integral_mono_measure (Measure.restrict_mono (compl_subset_compl.mpr hsub) le_rfl)
      (Eventually.of_forall fun _=>ENNReal.toReal_nonneg) (columnProbability_integrable _).integrableOn
  have htail := (physicalColumn_cubeTail (p n) (a n) (hρ n) R).trans (hTail n)
  have hkb : c*s^2*(∑' j,physicalKinetic (p n j))≤c*s^2*B :=
    mul_le_mul_of_nonneg_left (hB n) (by positivity)
  change (∑' j,‖physicalGraphColumns (p n) j-S.starProjection (physicalGraphColumns (p n) j)‖^2)≤
      (∫ y in (⋃ j,physicalGridSets (N:=N) (d:=d) s (-R) m j)ᶜ,U y)+c*s^2*(∑' j,physicalKinetic (p n j)) at hgrid
  change (∫ y in (configurationCube d N (-R) R)ᶜ,U y)≤η/2 at htail
  exact hgrid.trans (by linarith only [hcut,htail,hkb,hcs])

#print axioms physicalGrid_covers_cube
#print axioms physicalColumnGrid_tight
end GarrigueFull
