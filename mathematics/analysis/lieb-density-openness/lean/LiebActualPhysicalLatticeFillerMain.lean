import LiebActualPhysicalLatticeCellHarriman

/-! The actual countable lattice-Harriman signed filler now has
the exact physical marginal, full weak Cartesian gradient, literal
alternation, pointwise thin-tube support and one uniform inverse-square
kinetic bound, from a compact-C1 approximable real root. The external
Dirichlet ideal identification and joint strong continuity of the
chosen filler family are not asserted here. -/
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d N : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_physical_Harriman_lattice_filler_weak :
    ∃ C : ℝ,0≤C ∧ ∀ (F : ActualPhysicalRootApprox d) (ell : ℝ),0<ell→
      ∃ V : X→ℝ,∃ W : I→X→ℝ,
        MemLp V 2 ∧ (∀ i,MemLp (W i) 2) ∧
        ActualConfigurationScalarPair volume (fun φ : ActualScalarSmoothTest X=>φ.value)
          (fun i φ x=>fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2)) V W ∧
        (∀ᵐ x ∂volume,actualPhysicalScalarDensity V x=(F.f x)^2) ∧
        (∀ (σ : Equiv.Perm (Fin (N+1))) x,V (fun i=>x (σ i))=actualRealPermutationSign σ*V x) ∧
        (∀ x,ell<actualPhysicalConfigRadius x→V x=0) ∧
        (∑ i : I,∫ x,(W i x)^2)≤C*((∑ j,∫ x,(F.df j x)^2)+ell⁻¹^2*(∫ x,(F.f x)^2)) := by
  obtain ⟨K,hK,hBudget⟩ := actual_physical_lattice_root_gradient_budget d
  let D : ℝ := actualHarrimanKineticConstant N
  let b := 4*Real.sqrt ((d+1:ℕ):ℝ)*Real.sqrt ((N+1:ℕ):ℝ)
  have hb : 0<b := by unfold b; positivity
  have hD : 0≤D := actual_Harriman_kinetic_constant_nonnegative N
  let C := (Fintype.card I:ℝ)*D*(2+2*K*(d+1:ℕ)*b^2)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro F ell hℓ
  let h := actualFillerScale (d+1) (N+1) ell
  have hh : 0<h := div_pos hℓ hb
  have hScale : h⁻¹=b*ell⁻¹ := by
    change (ell/b)⁻¹=b*ell⁻¹
    field_simp [hb.ne',hℓ.ne']
  let R k := actualPhysicalLatticeRoot F h hh k
  obtain ⟨H,hCore,hLocal,hM,hE⟩ := actual_lattice_Harriman_components (N:=N) F h hh
  let G k := actualHarrimanPhysicalConfigOption N (H k)
  let A : ℝ := ∑ j,∫ x,(F.df j x)^2
  let M : ℝ := ∫ x,(F.f x)^2
  have hA : 0≤A := Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _
  have hMass : 0≤M := integral_nonneg fun _=>sq_nonneg _
  have hN : 0<((N+1:ℕ):ℝ) := by positivity
  have hMB (S : Finset ℕ) : (∑ k∈S,∫ x,((G k).value x)^2)≤M/((N+1:ℕ):ℝ) := by
    change (∑ k∈S,∫ x,((actualHarrimanPhysicalConfigOption N (H k)).value x)^2)≤_
    simp_rw [hM,←Finset.sum_div]
    exact div_le_div_of_nonneg_right (actual_physical_lattice_finite_root_mass F h hh S) hN.le
  have hMS : Summable (fun k=>∫ x,((G k).value x)^2) :=
    summable_of_sum_le (fun k=>integral_nonneg fun _=>sq_nonneg _) hMB
  let B := D*(2*A+2*K*h⁻¹^2*((d+1:ℕ):ℝ)*M)
  have hB (i : I) (S : Finset ℕ) : (∑ k∈S,∫ x,((G k).jet i x)^2)≤B := by
    have hEach (k : ℕ) : (∫ x,((G k).jet i x)^2)≤D*(∑ j,∫ x,((R k).df j x)^2) := by
      apply (Finset.single_le_sum (f:=fun a : I=>∫ x,((G k).jet a x)^2)
        (fun a _=>integral_nonneg fun _=>sq_nonneg _) (Finset.mem_univ i)).trans
      exact hE k
    have hSum := Finset.sum_le_sum (s:=S) (fun k _=>hEach k)
    rw [←Finset.mul_sum,Finset.sum_comm] at hSum
    apply hSum.trans
    apply mul_le_mul_of_nonneg_left _ hD
    have hAll := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hBudget F h hh j S)
    change (∑ j : Fin (d+1),∑ k∈S,∫ x,((R k).df j x)^2)≤
      ∑ j,(2*(∫ x,(F.df j x)^2)+(2*K*h⁻¹^2)*M) at hAll
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at hAll
    apply hAll.trans_eq
    unfold A
    ring
  have hES (i : I) : Summable (fun k=>∫ x,((G k).jet i x)^2) :=
    summable_of_sum_le (fun k=>integral_nonneg fun _=>sq_nonneg _) (hB i)
  let ε (n : ℕ) := ((n:ℝ)+1)⁻¹
  have hε (n : ℕ) : 0<ε n := by unfold ε; positivity
  have hεL : Tendsto ε atTop (𝓝 0) := by
    unfold ε
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let V (x : X) := actualParticleChamberSign N d x*actualCountableRoot (fun k=>(G k).value) x
  let W (i : I) (x : X) := actualParticleChamberSign N d x*actualCountableRootJet (fun k=>(G k).value) (fun k=>(G k).jet i) x
  have hMain := actual_countable_Harriman_signed_filler_physical H hMS hES ε hε hεL
  have hMarg := fun k A he=>(hCore k A he).2
  have hDensity := actual_countable_Harriman_signed_filler_exact_density (N:=N) H
    (actualPhysicalLatticeEta h) F.f hMarg hLocal
    (Filter.Eventually.of_forall fun x=>(actual_physical_lattice_partition h x).2)
  refine ⟨V,W,hMain.1,hMain.2.1,hMain.2.2.1,hDensity,?_,?_,?_⟩
  · exact actual_countable_Harriman_signed_filler_alternating H
  · intro x hx
    apply actual_countable_Harriman_signed_filler_thin_tube H
      (fun k=>scaledLatticeCenter h (actualLatticeEnumeration d k)) ell hℓ _ x hx
    intro k U he y hy
    rw [(hCore k U he).1]
    have hn : actualPhysicalLatticeEta h k y=0 := by
      by_contra hne
      exact hy.not_ge (actual_filler_partition_radius (d+1) (N+1) (by omega) (by omega)
        ell hℓ (actualLatticeEnumeration d k) (actualCartesianEuclidean d y) hne)
    change actualPhysicalLatticeEta h k y*F.f y=0
    rw [hn,zero_mul]
  · have hEach (i : I) : (∫ x,(W i x)^2)≤B :=
      (hMain.2.2.2.2 i).trans ((hES i).tsum_le_of_sum_le (hB i))
    have hS := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hEach i)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hS
    apply hS.trans
    change (Fintype.card I:ℝ)*B≤C*(A+ell⁻¹^2*M)
    unfold B C
    rw [hScale]
    have h1 : 0≤K*((d+1:ℕ):ℝ)*b^2 := by positivity
    have h2 : 0≤ell⁻¹^2*M := by positivity
    have h3 : 2*A+2*K*(b*ell⁻¹)^2*((d+1:ℕ):ℝ)*M≤
        (2+2*K*((d+1:ℕ):ℝ)*b^2)*(A+ell⁻¹^2*M) := by
      nlinarith [mul_nonneg h1 hA,h2]
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (Nat.cast_nonneg (Fintype.card I)) hD)
    convert h4 using 1 <;> ring

#print axioms actual_physical_Harriman_lattice_filler_weak
end LiebFiniteSpinSewing
