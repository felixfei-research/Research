import LiebActualFiniteSpinTubeSewing

/-! Literal full finite-spin physical partial trace of the orthogonal sewn state.
Fubini is over the actual Cartesian particle variables. Exact scalar filler
density yields the target physical spin-summed density, and normalization
follows from the true marginal mass. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal BigOperators RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)
local notation "V" => ActualSpinFibre N s K

def actualSpinPhysicalDensity (v : X→V) (x : E) :=
  ((N+1:ℕ):ℝ)*(∫ y : Y,‖v (Fin.cons x y)‖^2)

theorem actual_spin_density_mass (v : X→V) (hv : MemLp v 2) :
    (∫ x,actualSpinPhysicalDensity v x)=((N+1:ℕ):ℝ)*(∫ x,‖v x‖^2) := by
  let e := actualPhysicalConsSplit N d
  have he (p : E×Y) : e p=Fin.cons p.1 p.2 := by
    rcases p with ⟨x,y⟩; exact actual_physical_cons_split_apply x y
  have hmp := actual_physical_cons_split_measure N d
  have hI := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hi := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hI
  have hEq := hmp.integral_comp e.measurableEmbedding (fun x=>‖v x‖^2)
  change Integrable (fun p : E×Y=>‖v (e p)‖^2) _ at hi
  change (∫ p : E×Y,‖v (e p)‖^2 ∂((volume : Measure E).prod (volume : Measure Y))) = _ at hEq
  simp_rw [he] at hi hEq
  unfold actualSpinPhysicalDensity
  rw [integral_const_mul,←integral_prod _ hi,hEq]

theorem actual_spin_density_slice (v : X→V) (hv : MemLp v 2) :
    ∀ᵐ x ∂volume,Integrable (fun y : Y=>‖v (Fin.cons x y)‖^2) := by
  let e := actualPhysicalConsSplit N d
  have he (p : E×Y) : e p=Fin.cons p.1 p.2 := by
    rcases p with ⟨x,y⟩; exact actual_physical_cons_split_apply x y
  have hmp := actual_physical_cons_split_measure N d
  have hI := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hi := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hI
  change Integrable (fun p : E×Y=>‖v (e p)‖^2) _ at hi
  simp_rw [he] at hi
  exact hi.prod_right_ae

theorem actual_scalar_density_slice (v : X→ℝ) (hv : MemLp v 2) :
    ∀ᵐ x ∂volume,Integrable (fun y : Y=>(v (Fin.cons x y))^2) := by
  let e := actualPhysicalConsSplit N d
  have he (p : E×Y) : e p=Fin.cons p.1 p.2 := by
    rcases p with ⟨x,y⟩; exact actual_physical_cons_split_apply x y
  have hmp := actual_physical_cons_split_measure N d
  have hI := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  have hi := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hI
  change Integrable (fun p : E×Y=>(v (e p))^2) _ at hi
  simp_rw [he] at hi
  exact hi.prod_right_ae

theorem actual_spin_sewn_density (g : X→V) (hg : MemLp g 2) (A : ActualPhysicalRootApprox d)
    (ell : ℝ) (hℓ : 0<ell) (u : K) (hu : ‖u‖=1)
    (hTube : ∀ x,actualPhysicalConfigRadius x≤ell→g x (actualAllOneSpin N s)=0 ) :
    let F := actualCanonicalLatticeFiller N A ell hℓ
    let T (x : X) := g x+actualSpinFillerInjection u (F x)
    MemLp T 2 ∧ ∀ᵐ x ∂volume, actualSpinPhysicalDensity T x=actualSpinPhysicalDensity g x+(A.f x)^2 := by
  obtain ⟨C,hC,h⟩ := actual_canonical_physical_lattice_filler_core (N:=N) (d:=d)
  let F := actualCanonicalLatticeFiller N A ell hℓ
  let T (x : X) := g x+actualSpinFillerInjection u (F x)
  have hF : MemLp F 2 := (h A ell hℓ).1
  have hD := (h A ell hℓ).2.2.2.1
  have hSupport := (h A ell hℓ).2.2.2.2.2.1
  have hT : MemLp T 2 := hg.add (hF.continuousLinearMap_comp (actualSpinFillerInjection u))
  refine ⟨hT,?_⟩
  have hEq (x : X) : ‖T x‖^2=‖g x‖^2+(F x)^2 := by
    apply actual_spin_sewing_no_interference _ u hu
    by_cases hx : actualPhysicalConfigRadius x≤ell
    · exact Or.inl (hTube x hx)
    · exact Or.inr (hSupport x (lt_of_not_ge hx))
  filter_upwards [actual_spin_density_slice g hg,actual_scalar_density_slice F hF,hD] with x hx hy hz
  change actualPhysicalScalarDensity F x=(A.f x)^2 at hz
  unfold actualPhysicalScalarDensity at hz
  unfold actualSpinPhysicalDensity
  change ((N+1:ℕ):ℝ)*(∫ y : Y,‖T (Fin.cons x y)‖^2)=((N+1:ℕ):ℝ)*(∫ y : Y,‖g (Fin.cons x y)‖^2)+(A.f x)^2
  simp_rw [hEq]
  rw [integral_add hx hy,mul_add,hz]

theorem actual_spin_sewn_normalized (g : X→V) (hg : MemLp g 2) (A : ActualPhysicalRootApprox d)
    (ell : ℝ) (hℓ : 0<ell) (u : K) (hu : ‖u‖=1)
    (hTube : ∀ x,actualPhysicalConfigRadius x≤ell→g x (actualAllOneSpin N s)=0)
    (target : E→ℝ) (hTarget : ∀ᵐ x ∂volume,actualSpinPhysicalDensity g x+(A.f x)^2=(target x)^2)
    (hMass : (∫ x,(target x)^2)=((N+1:ℕ):ℝ)) :
    let T (x : X) := g x+actualSpinFillerInjection u (actualCanonicalLatticeFiller N A ell hℓ x)
    (∀ᵐ x ∂volume,actualSpinPhysicalDensity T x=(target x)^2) ∧ (∫ x,‖T x‖^2)=1 := by
  let T (x : X) := g x+actualSpinFillerInjection u (actualCanonicalLatticeFiller N A ell hℓ x)
  have h := actual_spin_sewn_density g hg A ell hℓ u hu hTube
  have hd : ∀ᵐ x ∂volume,actualSpinPhysicalDensity T x=(target x)^2 := by
    filter_upwards [h.2,hTarget] with x hx ht
    exact hx.trans ht
  have hm := actual_spin_density_mass T h.1
  rw [integral_congr_ae hd,hMass] at hm
  refine ⟨hd,?_⟩
  have hn : 0<((N+1:ℕ):ℝ) := by positivity
  nlinarith only [hm,mul_pos hn hn]

#print axioms actual_spin_density_mass
#print axioms actual_spin_density_slice
#print axioms actual_scalar_density_slice
#print axioms actual_spin_sewn_density
#print axioms actual_spin_sewn_normalized
end LiebFiniteSpinSewing
