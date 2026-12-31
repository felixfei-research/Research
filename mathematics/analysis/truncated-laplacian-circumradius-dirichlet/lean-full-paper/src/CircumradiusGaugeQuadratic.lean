import CircumradiusPerronCosine
import Supergradient

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

def gaugeSupportingQuadratic (g : StrongDual ℝ E) (ε : ℝ) (y : E) (z : E) : ℝ :=
  g (z-y)+ε*(‖y‖^2-‖z‖^2)

theorem gaugeSupportingQuadratic_smooth (g : StrongDual ℝ E) (ε : ℝ) (y : E) :
    ContDiff ℝ 2 (gaugeSupportingQuadratic g ε y) := by
  unfold gaugeSupportingQuadratic
  exact (g.contDiff.comp (contDiff_id.sub contDiff_const)).add
    (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))

set_option maxHeartbeats 1500000 in
theorem gaugeSupportingQuadratic_axis (g : StrongDual ℝ E) (ε : ℝ) (y z e : E)
    (he : ‖e‖=1) :
    deriv (deriv (fun t : ℝ=>gaugeSupportingQuadratic g ε y (z+t • e))) 0= -(2*ε) := by
  let a := gaugeSupportingQuadratic g ε y z
  let L := g e-2*ε*⟪z,e⟫_ℝ
  have hEq : (fun t : ℝ=>gaugeSupportingQuadratic g ε y (z+t • e))=
      (fun t : ℝ=>a+L*t-ε*t^2) := by
    funext t
    unfold gaugeSupportingQuadratic
    rw [show z+t • e-y=(z-y)+t • e by abel,map_add,map_smul,smul_eq_mul,
      norm_add_sq_real,real_inner_smul_right,norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs]
    dsimp [a,L,gaugeSupportingQuadratic]
    ring
  rw [hEq]
  have hDer : deriv (fun t : ℝ=>a+L*t-ε*t^2)=(fun t=>L-2*ε*t) := by
    funext t
    have h1 := (hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul L)
    have h2 := (hasDerivAt_pow 2 t).const_mul ε
    have h3 := (h1.sub h2).deriv
    convert h3 using 1 <;> simp [id] <;> ring
  rw [hDer]
  have h := ((hasDerivAt_const (0:ℝ) L).sub ((hasDerivAt_id (0:ℝ)).const_mul (2*ε))).deriv
  simpa [id] using h

set_option maxHeartbeats 1700000 in
theorem gaugeExhaustion_quadratic_boundary {Ω : Set E} (hO : IsOpen Ω)
    (hC : Convex ℝ Ω) (h0 : (0:E)∈Ω) (n : ℕ) :
    HasPhysicalQuadraticBoundary (gaugeExhaustion Ω n) := by
  let ε := gaugeExhaustionParameter n
  let F := fun x : E=>gauge Ω x^2+ε*‖x‖^2
  let l := (1-ε)^2
  have hε : 0<ε := gaugeExhaustionParameter_pos n
  have hFc : Continuous F := ((continuous_gauge hC (hO.mem_nhds h0)).pow 2).add
    (continuous_const.mul (continuous_norm.pow 2))
  have hDom : gaugeExhaustion Ω n={x | F x<l} := rfl
  have hCl : closure (gaugeExhaustion Ω n)⊆{x | F x≤l} :=
    closure_minimal (fun x hx=>show F x≤l from le_of_lt (show F x<l from hx))
      (isClosed_le hFc continuous_const)
  intro y hy hyD
  have hFy : F y=l := le_antisymm (hCl hy) (le_of_not_gt hyD)
  have hNeg : ConcaveOn ℝ (univ : Set E) (fun x=> -(gauge Ω x^2)) :=
    (convexOn_gauge_square hC (hO.mem_nhds h0)).neg
  obtain ⟨g,hg⟩ := TruncatedCircumradius.concave_open_supergradient isOpen_univ hNeg (mem_univ y)
  let q := gaugeSupportingQuadratic g ε y
  refine ⟨q,2*ε,by positivity,gaugeSupportingQuadratic_smooth g ε y,?_,?_,
    gaugeSupportingQuadratic_axis g ε y⟩
  · simp [q,gaugeSupportingQuadratic]
  · intro z hz
    have hFz : F z≤l := hCl hz
    have hgz := hg z (mem_univ z)
    change -gauge Ω z^2≤ -gauge Ω y^2+g (z-y) at hgz
    dsimp [F] at hFy hFz
    dsimp [q,gaugeSupportingQuadratic]
    linarith only [hFz,hFy,hgz]

theorem physicalQuadraticBoundary_translate (D : Set E) (hQ : HasPhysicalQuadraticBoundary D) (a : E) :
    HasPhysicalQuadraticBoundary ((Homeomorph.addLeft a) '' D) := by
  let tr := Homeomorph.addLeft a
  intro y hy hyD
  have hC : closure (tr '' D)=tr '' closure D := (tr.image_closure D).symm
  rw [hC] at hy
  obtain ⟨y',hy',rfl⟩ := hy
  have hy'D : y'∉D := fun h=>hyD ⟨y',h,rfl⟩
  obtain ⟨q,c,hc,hq,hqy,hqP,hqD⟩ := hQ y' hy' hy'D
  let Q := fun z=>q (z-a)
  refine ⟨Q,c,hc,hq.comp (contDiff_id.sub contDiff_const),?_,?_,?_⟩
  · change q (a+y'-a)=0
    rw [show a+y'-a=y' by abel,hqy]
  · intro z hz
    rw [hC] at hz
    obtain ⟨z',hz',rfl⟩ := hz
    change 0≤q (a+z'-a)
    rw [show a+z'-a=z' by abel]
    exact hqP z' hz'
  · intro z e he
    rw [show (fun t : ℝ=>Q (z+t • e))=(fun t : ℝ=>q ((z-a)+t • e)) from
      funext fun t=>by change q (z+t • e-a)=_;congr 1;abel]
    exact hqD (z-a) e he

#print axioms gaugeSupportingQuadratic_axis
#print axioms gaugeExhaustion_quadratic_boundary
#print axioms physicalQuadraticBoundary_translate
end
end Circumradius
