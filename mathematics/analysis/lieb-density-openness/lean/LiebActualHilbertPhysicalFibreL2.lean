import LiebActualWavefunctionMarginalSobolev
import Mathlib.MeasureTheory.Integral.Prod

/-! Physical Hilbert-valued wavefunction fibre as the actual L² equivalence class,
with no assumed norm or density correspondence. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]

def actualHilbertFibreL2 (f : X×Y→V) (x : X) : Lp V 2 ν := by
  classical
  exact if h : MemLp (fun y=>f (x,y)) 2 ν then h.toLp _ else 0

theorem actual_Hilbert_fibre_L2_ae (f : X×Y→V) (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y=>f (x,y)) 2 ν := by
  have hI := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hI.prod_right_ae] with x hM hI'
  exact (memLp_two_iff_integrable_sq_norm hM).mpr hI'

theorem actual_Hilbert_fibre_L2_norm (f : X×Y→V) (x : X) (hf : MemLp (fun y=>f (x,y)) 2 ν) :
    ‖actualHilbertFibreL2 ν f x‖^2=∫ y,‖f (x,y)‖^2 ∂ν := by
  rw [actualHilbertFibreL2,dif_pos hf]
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy,real_inner_self_eq_norm_sq]

theorem actual_Hilbert_fibre_L2_difference (f g : X×Y→V) (x : X)
    (hf : MemLp (fun y=>f (x,y)) 2 ν) (hg : MemLp (fun y=>g (x,y)) 2 ν) :
    ‖actualHilbertFibreL2 ν f x-actualHilbertFibreL2 ν g x‖^2=∫ y,‖f (x,y)-g (x,y)‖^2 ∂ν := by
  rw [actualHilbertFibreL2,dif_pos hf,actualHilbertFibreL2,dif_pos hg]
  exact
    actual_toLp_squared_difference ν (fun y=>f (x,y)) (fun y=>g (x,y)) hf hg

theorem actual_Hilbert_fibre_L2_norm_square_integrable (f : X×Y→V) (hf : MemLp f 2 (μ.prod ν)) :
    Integrable (fun x=>‖actualHilbertFibreL2 ν f x‖^2) μ ∧
    (∫ x,‖actualHilbertFibreL2 ν f x‖^2 ∂μ)=∫ z,‖f z‖^2 ∂μ.prod ν := by
  have hI : Integrable (fun z=>‖f z‖^2) (μ.prod ν) := by
    exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hEq : (fun x=>∫ y,‖f (x,y)‖^2 ∂ν)=ᵐ[μ](fun x=>‖actualHilbertFibreL2 ν f x‖^2) := by
    filter_upwards [actual_Hilbert_fibre_L2_ae μ ν f hf] with x hx
    exact (actual_Hilbert_fibre_L2_norm ν f x hx).symm
  exact ⟨hI.integral_prod_left.congr hEq,(integral_congr_ae hEq).symm.trans (integral_prod _ hI).symm⟩

theorem actual_Hilbert_fibre_L2_difference_square_integrable (f g : X×Y→V)
    (hf : MemLp f 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν)) :
    Integrable (fun x=>‖actualHilbertFibreL2 ν f x-actualHilbertFibreL2 ν g x‖^2) μ ∧
    (∫ x,‖actualHilbertFibreL2 ν f x-actualHilbertFibreL2 ν g x‖^2 ∂μ)=∫ z,‖f z-g z‖^2 ∂μ.prod ν := by
  have hI : Integrable (fun z=>‖f z-g z‖^2) (μ.prod ν) := by
    exact
      (memLp_two_iff_integrable_sq_norm (hf.sub hg).aestronglyMeasurable).mp (hf.sub hg)
  have hEq : (fun x=>∫ y,‖f (x,y)-g (x,y)‖^2 ∂ν)=ᵐ[μ]
      (fun x=>‖actualHilbertFibreL2 ν f x-actualHilbertFibreL2 ν g x‖^2) := by
    filter_upwards [actual_Hilbert_fibre_L2_ae μ ν f hf,actual_Hilbert_fibre_L2_ae μ ν g hg] with x hx hy
    exact (actual_Hilbert_fibre_L2_difference ν f g x hx hy).symm
  exact ⟨hI.integral_prod_left.congr hEq,(integral_congr_ae hEq).symm.trans (integral_prod _ hI).symm⟩

#print axioms actual_Hilbert_fibre_L2_ae
#print axioms actual_Hilbert_fibre_L2_norm
#print axioms actual_Hilbert_fibre_L2_difference
#print axioms actual_Hilbert_fibre_L2_norm_square_integrable
#print axioms actual_Hilbert_fibre_L2_difference_square_integrable
end LiebFiniteSpinSewing

