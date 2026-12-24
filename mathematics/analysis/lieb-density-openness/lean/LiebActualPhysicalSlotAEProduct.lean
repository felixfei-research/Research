import LiebActualDensityNodeLocality

/-! Literal transfer of almost-everywhere scalar coefficient limits to
all physical particle coordinates, and finite product convergence on
the nonzero support of an actual Hilbert-valued physical field. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)
local notation "J" => Fin (N+1)
local notation "V" => ActualSpinFibre N s K

theorem actual_particle_slot_quasiMeasurePreserving (j : J) :
    Measure.QuasiMeasurePreserving (fun x:X=>x j) volume volume := by
  let σ := Equiv.swap (0:J) j
  let p := actualPhysicalPermute (d:=d) σ
  let e := actualPhysicalConsSplit N d
  have hp := actual_physical_permute_measure (d:=d) σ
  have he := actual_physical_cons_split_measure N d
  have hf : Measure.QuasiMeasurePreserving (Prod.fst : E×Y→E)
      ((volume : Measure E).prod (volume : Measure Y)) volume := Measure.quasiMeasurePreserving_fst
  have h := hf.comp ((he.symm e).quasiMeasurePreserving.comp hp.quasiMeasurePreserving)
  exact h

def actualPhysicalFiniteFactor (S : Finset J) (a : J→E→ℝ) (x : X) :=
  ∏ j ∈ S,a j (x j)

theorem actual_physical_finite_factor_mem (S : Finset J) (a : J→E→ℝ)
    (ha : ∀ j,Measurable (a j)) (hb : ∀ j x,0≤a j x ∧ a j x≤1) :
    Measurable (actualPhysicalFiniteFactor S a) ∧ ∀ x,0≤actualPhysicalFiniteFactor S a x ∧ actualPhysicalFiniteFactor S a x≤1 := by
  refine ⟨?_,?_⟩
  · unfold actualPhysicalFiniteFactor
    exact Finset.measurable_prod S fun j _=>(ha j).comp (measurable_pi_apply j)
  · intro x
    exact ⟨Finset.prod_nonneg (fun j _=>(hb j (x j)).1),Finset.prod_le_one (fun j _=>(hb j (x j)).1) (fun j _=>(hb j (x j)).2)⟩

theorem actual_finite_physical_factor_ae_limit {H : Type*} [Zero H]
    (S : Finset J) (a : ℕ→J→E→ℝ) (a0 : J→E→ℝ) (r : E→ℝ) (f : X→H)
    (hPt : ∀ j,∀ᵐ x ∂volume,r x≠0→Tendsto (fun n=>a n j x) atTop (𝓝 (a0 j x)))
    (hZero : ∀ j,∀ᵐ x ∂volume,r (x j)=0→f x=0) :
    ∀ᵐ x ∂volume,f x=0 ∨ Tendsto (fun n=>actualPhysicalFiniteFactor S (a n) x) atTop
       (𝓝 (actualPhysicalFiniteFactor S a0 x)) := by
  have hA : ∀ᵐ x : X ∂volume,∀ j : J,r (x j)≠0→Tendsto (fun n=>a n j (x j)) atTop (𝓝 (a0 j (x j))) :=
    ae_all_iff.mpr fun j=>(actual_particle_slot_quasiMeasurePreserving j).ae (hPt j)
  have hZ : ∀ᵐ x : X ∂volume,∀ j : J,r (x j)=0→f x=0 := ae_all_iff.mpr hZero
  filter_upwards [hA,hZ] with x hx hz
  by_cases h : f x=0
  · exact Or.inl h
  · right
    exact tendsto_finset_prod S (fun j _=>hx j (fun hj=>h (hz j hj)))

#print axioms actual_particle_slot_quasiMeasurePreserving
#print axioms actual_physical_finite_factor_mem
#print axioms actual_finite_physical_factor_ae_limit
end LiebFiniteSpinSewing
