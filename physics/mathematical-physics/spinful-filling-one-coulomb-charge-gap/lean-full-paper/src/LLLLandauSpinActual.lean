import LLLLandauEigenSpace
import LLLEigenspaceFinal
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set
open scoped BigOperators InnerProductSpace Topology
set_option maxHeartbeats 800000

theorem landau_square_chart_measure (L : ℝ) : landauSquareMeasure L=squareChartMeasure L := rfl

/-- Two physical spin components, each in the actual magnetic eigenvalue-one
space, without any restriction on total spin. -/
def landauSpinEigenOne (L : ℝ) (v : Fin 2 → LandauL2 L) : Prop :=
  ∀ s, landauOperatorGraph L (v s) (v s)

/-- The orbital index in the old physical spin chart is exactly the new
spectral family's residue, not an extra truncation. -/
def landauSpinOrbitalLp (m : ℕ) (a L : ℝ) (i : Fin (m+1)) : LandauL2 L :=
  landauThetaLp (M:=m+1) a L (i:ZMod (m+1))

theorem landau_spin_eigen_one_coefficients (m : ℕ) {a L : ℝ}
    (hL : 1≤L) (ha : 0<a) (hd : a*L=2*Real.pi) (hgrid : ((m+1:ℕ):ℝ)*a=L)
    (harea : ((m+1:ℕ):ℝ)*a^2=2*Real.pi) (v : Fin 2 → LandauL2 L) :
    landauSpinEigenOne L v ↔
      ∃ c : spinOrb m → ℂ, ∀ s, v s=∑ i : Fin (m+1), c (i,s) • landauSpinOrbitalLp m a L i := by
  let e : Fin (m+1) ≃ ZMod (m+1) := (ZMod.finEquiv (m+1)).toEquiv
  have he (i : Fin (m+1)) : e i = (i:ZMod (m+1)) := rfl
  have E : range (landauSpinOrbitalLp m a L) = range (landauThetaLp (M:=m+1) a L) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨e i,by rw [he]; rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨e.symm i,by unfold landauSpinOrbitalLp; rw [← he (e.symm i),e.apply_symm_apply]⟩
  have B (x : LandauL2 L) : landauOperatorGraph L x x ↔
      ∃ c : Fin (m+1) → ℂ, ∑ i, c i • landauSpinOrbitalLp m a L i=x := by
    rw [← Submodule.mem_span_range_iff_exists_fun ℂ,E]
    exact landau_eigen_one_iff_theta_span hL ha hd hgrid harea x
  constructor
  · intro h
    choose c hc using fun s => (B (v s)).mp (h s)
    exact ⟨fun i=>c i.2 i.1,fun s=>(hc s).symm⟩
  · rintro ⟨c,hc⟩ s
    exact (B (v s)).mpr ⟨fun i=>c (i,s),(hc s).symm⟩

theorem landau_spin_basis_ae (m : ℕ) {a L : ℝ} (hL : 1≤L)
    (u : spinOrb m) (s : Fin 2) :
    (fun p : ℝ × ℝ => thetaSpinBasis m a L u (p,s)) =ᵐ[landauSquareMeasure L]
      (fun p => (if u.2=s then landauSpinOrbitalLp m a L u.1 else 0 : LandauL2 L) p) := by
  by_cases h : u.2=s
  · have H := landau_ToLp_ae (landau_square_memLp (landau_theta_smooth (a:=a) hL (centeredResidue (M:=m+1) (u.1:ZMod (m+1)))).continuous L)
    filter_upwards [H] with p hp
    simp only [thetaSpinBasis,h,if_pos]
    exact hp.symm
  · filter_upwards [Lp.coeFn_zero (α:=ℝ × ℝ) (E:=ℂ) (p:=2) (μ:=landauSquareMeasure L)] with p hp
    simp only [thetaSpinBasis,h,if_false,hp,Pi.zero_apply]

#print axioms landau_spin_eigen_one_coefficients
#print axioms landau_spin_basis_ae
end
end LLLCharge
