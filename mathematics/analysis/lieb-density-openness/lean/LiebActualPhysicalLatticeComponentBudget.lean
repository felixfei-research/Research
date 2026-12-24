import LiebActualPhysicalLatticeUniformTail

/-! The chosen positive/zero-mass Harriman maps now inherit an
actual uniform tail-energy bound from the concrete Cartesian
partition. No per-cell continuity or total energy is postulated. -/
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d N : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))

def actualPhysicalLatticeHarriman (F : ActualPhysicalRootApprox d) (h : ℝ) (hh : 0<h) (k : ℕ) :=
  actualCanonicalOptionalHarriman (actualPhysicalLatticeRoot F h hh k)

def actualPhysicalLatticeConfig (N : ℕ) (F : ActualPhysicalRootApprox d) (h : ℝ) (hh : 0<h) (k : ℕ) :=
  actualHarrimanPhysicalConfigOption N (actualPhysicalLatticeHarriman F h hh k)

theorem actual_physical_lattice_config_energy_bound (F : ActualPhysicalRootApprox d) (h : ℝ) (hh : 0<h) (k : ℕ) :
    let G := actualPhysicalLatticeConfig N F h hh k
    let R := actualPhysicalLatticeRoot F h hh k
    (∫ x,(G.value x)^2)≤∫ x,(R.f x)^2 ∧
    (∑ i : I,∫ x,(G.jet i x)^2)≤actualHarrimanKineticConstant N*(∑ j,∫ x,(R.df j x)^2) := by
  let R := actualPhysicalLatticeRoot F h hh k
  have hs := actual_canonical_optional_Harriman_spec (N:=N) R
  refine ⟨?_,hs.2.2.2⟩
  change (∫ x,((actualHarrimanPhysicalConfigOption N (actualCanonicalOptionalHarriman R)).value x)^2)≤_
  rw [hs.2.2.1]
  exact div_le_self (integral_nonneg fun _=>sq_nonneg _) (by exact_mod_cast (by omega : 1≤N+1))

theorem actual_physical_lattice_component_tail_budget (a : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∀ (F : ActualPhysicalRootApprox d) (h : ℝ) (hh : a≤h) (k : ℕ) (B : Finset ℕ),
      (∀ i∈B,i∉actualPhysicalLatticeTailHead d a k)→
      let G i := actualPhysicalLatticeConfig N F h (ha.trans_le hh) i
      (∑ i∈B,((∫ x,((G i).value x)^2)+ ∑ j : I,∫ x,((G i).jet j x)^2))≤C*actualRootTailEnergy F k := by
  obtain ⟨K,hK,hB⟩ := actual_physical_lattice_eta_jet_budget (d:=d)
  let L := K*a⁻¹^2
  let D := actualHarrimanKineticConstant N
  have hD : 0≤D := actual_Harriman_kinetic_constant_nonnegative N
  have hL : 0≤L := by unfold L; positivity
  let C := (1+D)*(((d+1:ℕ):ℝ)*(1+2*L)+2)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro F h hh k B hOut
  let p := ha.trans_le hh
  let R i := actualPhysicalLatticeRoot F h p i
  let G i := actualPhysicalLatticeConfig N F h p i
  let S := actualPhysicalLatticeTailRegion d k
  have hSm := actual_physical_lattice_tail_region_measurable d k
  let M : ℝ := ∫ x in S,(F.f x)^2
  let A : ℝ := ∑ j,∫ x in S,(F.df j x)^2
  have hM : 0≤M := integral_nonneg fun _=>sq_nonneg _
  have hA : 0≤A := Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _
  have hMI := (memLp_two_iff_integrable_sq F.fMem.aestronglyMeasurable).mp F.fMem
  have hDI j := (memLp_two_iff_integrable_sq (F.dfMem j).aestronglyMeasurable).mp (F.dfMem j)
  have hInv := (inv_le_inv₀ p ha).2 hh
  have hInvSq := (sq_le_sq₀ (inv_nonneg.mpr p.le) (inv_nonneg.mpr ha.le)).mpr hInv
  have hEta (x : E) : (∑ i∈B,(actualPhysicalLatticeEta h i x)^2)≤1 := by
    have h := (actual_physical_lattice_partition h x).2
    rw [←h.2]
    exact h.1.sum_le_tsum B (fun _ _=>sq_nonneg _)
  have hJet (j : Fin (d+1)) (x : E) : (∑ i∈B,‖actualPhysicalLatticeEtaJet h i j x‖^2)≤L := by
    simp only [Real.norm_eq_abs,sq_abs]
    exact (hB h p x j B).trans (mul_le_mul_of_nonneg_left hInvSq hK)
  have hEach (j : Fin (d+1)) :
      (∑ i∈B,((∫ x,((R i).f x)^2)+(∫ x,((R i).df j x)^2)))≤(1+2*L)*M+2*(∫ x in S,(F.df j x)^2) := by
    have hRI i := (memLp_two_iff_integrable_sq (R i).fMem.aestronglyMeasurable).mp (R i).fMem
    have hRDI i := (memLp_two_iff_integrable_sq ((R i).dfMem j).aestronglyMeasurable).mp ((R i).dfMem j)
    have hR i := actual_physical_lattice_root_value_jet F h p i
    have hRm (i : ℕ) : Integrable (fun x=>(actualPhysicalLatticeEta h i x*F.f x)^2) := by simpa only [hR i |>.1] using hRI i
    have hRd (i : ℕ) : Integrable (fun x=>‖actualPhysicalLatticeEta h i x • F.df j x+F.f x • actualPhysicalLatticeEtaJet h i j x‖^2) := by
      have he := hRDI i
      rw [(hR i).2] at he
      simpa only [smul_eq_mul,Real.norm_eq_abs,sq_abs,mul_comm (F.f _)] using he
    have hSup (i : ℕ) (hi : i∈B) (x : E) (hx : x∉S) :
        actualPhysicalLatticeEta h i x=0 ∧ actualPhysicalLatticeEtaJet h i j x=0 := by
      have h := actual_physical_lattice_tail_support a h ha hh k i (hOut i hi) x hx
      exact ⟨h.1,h.2 j⟩
    have hTail := actual_partition_tail_energy volume B S hSm (actualPhysicalLatticeEta h)
      (fun i=>actualPhysicalLatticeEtaJet h i j) F.f (F.df j) L hL hEta (hJet j)
      hSup hMI (by simpa only [Real.norm_eq_abs,sq_abs] using hDI j)
      (fun i _=>hRm i) (fun i _=>hRd i)
    have he (i : ℕ) : ((∫ x,((R i).f x)^2)+(∫ x,((R i).df j x)^2))=
      ((∫ x,(actualPhysicalLatticeEta h i x*F.f x)^2)+
       (∫ x,‖actualPhysicalLatticeEta h i x • F.df j x+F.f x • actualPhysicalLatticeEtaJet h i j x‖^2)) := by
      rw [(hR i).1,(hR i).2]
      simp only [smul_eq_mul,Real.norm_eq_abs,sq_abs,mul_comm (F.f _)]
    simp_rw [he]
    simpa only [Real.norm_eq_abs,sq_abs] using hTail
  have hTotal := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hEach j)
  rw [Finset.sum_comm] at hTotal
  have hMbound (i : ℕ) : (∫ x,((R i).f x)^2)≤∑ j : Fin (d+1),((∫ x,((R i).f x)^2)+(∫ x,((R i).df j x)^2)) := by
    have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun j : Fin (d+1)=>((∫ x,((R i).f x)^2)+(∫ x,((R i).df j x)^2)))
      (fun j _=>add_nonneg (integral_nonneg fun _=>sq_nonneg _) (integral_nonneg fun _=>sq_nonneg _)) (Finset.mem_univ 0)
    linarith only [h,integral_nonneg (μ:=volume) (f:=fun x=>((R i).df 0 x)^2) fun _=>sq_nonneg _]
  have hDbound (i : ℕ) : (∑ j,∫ x,((R i).df j x)^2)≤∑ j : Fin (d+1),((∫ x,((R i).f x)^2)+(∫ x,((R i).df j x)^2)) :=
    Finset.sum_le_sum fun j _=>le_add_of_nonneg_left (integral_nonneg fun _=>sq_nonneg _)
  have hGC (i : ℕ) :
      (∫ x,((G i).value x)^2)+(∑ j : I,∫ x,((G i).jet j x)^2)≤
        (1+D)*(∑ j : Fin (d+1),((∫ x,((R i).f x)^2)+(∫ x,((R i).df j x)^2))) := by
    have hd := mul_le_mul_of_nonneg_left (hDbound i) hD
    -- use the full conjunction with definitional G and R
    have hVal := (actual_physical_lattice_config_energy_bound (N:=N) F h p i).1
    have hGrad := (actual_physical_lattice_config_energy_bound (N:=N) F h p i).2
    change (∫ x,((G i).value x)^2)≤∫ x,((R i).f x)^2 at hVal
    change (∑ j : I,∫ x,((G i).jet j x)^2)≤D*(∑ j,∫ x,((R i).df j x)^2) at hGrad
    linarith only [hVal,hGrad,hMbound i,hd]
  have hG := Finset.sum_le_sum (s:=B) (fun i _=>hGC i)
  rw [←Finset.mul_sum] at hG
  have hTot := mul_le_mul_of_nonneg_left hTotal (show 0≤1+D by positivity)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,←Finset.mul_sum] at hTot
  change _≤(1+D)*(((d+1:ℕ):ℝ)*((1+2*L)*M)+2*A) at hTot
  apply hG.trans (hTot.trans _)
  change (1+D)*(((d+1:ℕ):ℝ)*((1+2*L)*M)+2*A)≤C*(M+A)
  unfold C
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : 0≤((d+1:ℕ):ℝ)*(1+2*L)*A := by positivity
  nlinarith only [he,hM]

#print axioms actual_physical_lattice_config_energy_bound
#print axioms actual_physical_lattice_component_tail_budget
end LiebFiniteSpinSewing
