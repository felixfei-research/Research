import FrohlichActualUnconditionalNeutral
import Mathlib.Analysis.Normed.Lp.lpSpace
noncomputable section
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
set_option maxHeartbeats 900000

/-- The exact complex physical electronic-antisymmetric and
phonon-symmetric sector of the joint Lebesgue L² space. -/
def actualPhysicalSectorSubmodule (ι:Type*)[Fintype ι][DecidableEq ι](q n:ℕ):
    Submodule ℂ (PhysicalSectorL2 ι q n) where
  carrier:={g|physicalAEFermionic g∧physicalAEBosonic g}
  zero_mem':=by
    constructor
    · apply (physical_AE_fermion_iff_Lp _).2
      intro i j hij s
      simp
    · apply (physical_AE_boson_iff_Lp _).2
      intro τ s
      simp
  add_mem':=by
    intro x y hx hy
    change physicalAEFermionic x∧physicalAEBosonic x at hx
    change physicalAEFermionic y∧physicalAEBosonic y at hy
    constructor
    · apply (physical_AE_fermion_iff_Lp _).2
      intro i j hij s
      simp only [map_add]
      rw [(physical_AE_fermion_iff_Lp x).1 hx.1 i j hij s,(physical_AE_fermion_iff_Lp y).1 hy.1 i j hij s,neg_add]
    · apply (physical_AE_boson_iff_Lp _).2
      intro τ s
      simp only [map_add]
      rw [(physical_AE_boson_iff_Lp x).1 hx.2 τ s,(physical_AE_boson_iff_Lp y).1 hy.2 τ s]
  smul_mem':=by
    intro c x hx
    change physicalAEFermionic x∧physicalAEBosonic x at hx
    constructor
    · apply (physical_AE_fermion_iff_Lp _).2
      intro i j hij s
      simp only [map_smul]
      rw [(physical_AE_fermion_iff_Lp x).1 hx.1 i j hij s,smul_neg]
    · apply (physical_AE_boson_iff_Lp _).2
      intro τ s
      simp only [map_smul]
      rw [(physical_AE_boson_iff_Lp x).1 hx.2 τ s]

theorem actual_physical_sector_closed {q n:ℕ}:
    IsClosed (actualPhysicalSectorSubmodule ι q n:Set (PhysicalSectorL2 ι q n)):=
  physical_ae_fermionic_closed.inter physical_ae_bosonic_closed

instance actualPhysicalSectorComplete (q n:ℕ):
    CompleteSpace (actualPhysicalSectorSubmodule ι q n):=
  actual_physical_sector_closed.completeSpace_coe

abbrev ActualPhysicalFock (ι:Type*)[Fintype ι][DecidableEq ι](q:ℕ):=
  lp (fun n:ℕ=>actualPhysicalSectorSubmodule ι q n) 2

theorem actual_physical_fock_norm_sq {q:ℕ}(g:ActualPhysicalFock ι q):
    ‖g‖^2=∑' n:ℕ,‖(g n:PhysicalSectorL2 ι q n)‖^2:=by
  have H:=lp.norm_rpow_eq_tsum (p:=2) (by norm_num) g
  rw [show (2:ℝ≥0∞).toReal=(2:ℝ) by norm_num] at H
  rw [←Real.rpow_natCast (n:=2)]
  exact H.trans (by simp [Real.rpow_natCast])

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_physical_sector_closed
#print axioms NeutralFrohlichFock.actual_physical_fock_norm_sq
