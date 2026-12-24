import LiebActualCanonicalLatticeFillerCore

/-! Full actual canonical lattice filler joint strong continuity,
including every Cartesian weak gradient, on positive-radius
strong root sequences. Combine the actual countable Hilbert norm
map and the literal fixed chamber sign. -/
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d N : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_canonical_physical_lattice_filler_joint_strong
    (F : ℕ→ActualPhysicalRootApprox d) (F0 : ActualPhysicalRootApprox d)
    (ell : ℕ→ℝ) (ell0 a : ℝ) (ha : 0<a) (hLower : ∀ n,a≤ell n) (hLower0 : a≤ell0)
    (hT : Tendsto ell atTop (𝓝 ell0))
    (hS : Tendsto (fun n=>∫ x,((F n).f x-F0.f x)^2) atTop (𝓝 0))
    (hSd : ∀ j,Tendsto (fun n=>∫ x,((F n).df j x-F0.df j x)^2) atTop (𝓝 0)) :
    let V n := actualCanonicalLatticeFiller N (F n) (ell n) (ha.trans_le (hLower n))
    let v := actualCanonicalLatticeFiller N F0 ell0 (ha.trans_le hLower0)
    let W n := actualCanonicalLatticeFillerJet N (F n) (ell n) (ha.trans_le (hLower n))
    let w := actualCanonicalLatticeFillerJet N F0 ell0 (ha.trans_le hLower0)
    Tendsto (fun n=>∫ x,(V n x-v x)^2) atTop (𝓝 0) ∧
      ∀ i : I,Tendsto (fun n=>∫ x,(W n i x-w i x)^2) atTop (𝓝 0) := by
  let b := 4*Real.sqrt ((d+1:ℕ):ℝ)*Real.sqrt ((N+1:ℕ):ℝ)
  have hb : 0<b := by unfold b; positivity
  let h n := actualFillerScale (d+1) (N+1) (ell n)
  let h0 := actualFillerScale (d+1) (N+1) ell0
  let c := a/b
  have hc : 0<c := div_pos ha hb
  have hLb n : c≤h n := div_le_div_of_nonneg_right (hLower n) hb.le
  have hLb0 : c≤h0 := div_le_div_of_nonneg_right hLower0 hb.le
  have hTS : Tendsto h atTop (𝓝 h0) := hT.div_const b
  let G n k := actualPhysicalLatticeConfig N (F n) (h n) (hc.trans_le (hLb n)) k
  let G0 k := actualPhysicalLatticeConfig N F0 h0 (hc.trans_le hLb0) k
  have hStrong := actual_physical_lattice_config_joint_strong (N:=N) F F0 h h0 c hc hLb hLb0 hTS hS hSd
  let v n k := (G n k).value
  let v0 k := (G0 k).value
  let w n k (i : I) := (G n k).jet i
  let w0 k (i : I) := (G0 k).jet i
  have hMeas n k := actual_physical_lattice_config_measurable (N:=N) (F n) (h n) (hc.trans_le (hLb n)) k
  have hMeas0 k := actual_physical_lattice_config_measurable (N:=N) F0 h0 (hc.trans_le hLb0) k
  have hSum n := actual_physical_lattice_config_summable (N:=N) (F n) (h n) (hc.trans_le (hLb n))
  have hSum0 := actual_physical_lattice_config_summable (N:=N) F0 h0 (hc.trans_le hLb0)
  have hVI n k := (memLp_two_iff_integrable_sq (G n k).valueMem.aestronglyMeasurable).mp (G n k).valueMem
  have hvI k := (memLp_two_iff_integrable_sq (G0 k).valueMem.aestronglyMeasurable).mp (G0 k).valueMem
  have hWI n k i := (memLp_two_iff_integrable_sq ((G n k).jetMem i).aestronglyMeasurable).mp ((G n k).jetMem i)
  have hwI k i := (memLp_two_iff_integrable_sq ((G0 k).jetMem i).aestronglyMeasurable).mp ((G0 k).jetMem i)
  have hJoint (i : I) := actual_countable_root_joint_strong volume v (fun n k=>w n k i) v0 (fun k=>w0 k i)
    (fun n k=>(hMeas n k).1) (fun n k=>(hMeas n k).2 i) (fun k=>(hMeas0 k).1) (fun k=>(hMeas0 k).2 i)
    hVI (fun n k=>hWI n k i) hvI (fun k=>hwI k i) (fun n=>(hSum n).1) (fun n=>(hSum n).2 i)
    hSum0.1 (hSum0.2 i) hStrong.1 (hStrong.2 i)
    (fun k=>actual_configuration_Hilbert_jet_locality (G0 k) i)
  have hMem n i := actual_countable_norm_and_jet_strong volume (v n) (fun k=>w n k i)
    (fun k=>(hMeas n k).1) (fun k=>(hMeas n k).2 i) (hVI n) (fun k=>hWI n k i) (hSum n).1 ((hSum n).2 i)
  have hMem0 i := actual_countable_norm_and_jet_strong volume v0 (fun k=>w0 k i)
    (fun k=>(hMeas0 k).1) (fun k=>(hMeas0 k).2 i) hvI (fun k=>hwI k i) hSum0.1 (hSum0.2 i)
  let χ := actualParticleChamberSign N d
  let i0 : I := (0,0)
  have hVal := actual_fixed_real_sign_strong volume χ (fun n=>actualCountableRoot (v n)) (actualCountableRoot v0)
    actual_particle_chamber_sign_measurable actual_particle_chamber_sign_bound (fun n=>(hMem n i0).1) (hMem0 i0).1 (hJoint i0).1
  have hGrad i := actual_fixed_real_sign_strong volume χ (fun n=>actualCountableRootJet (v n) (fun k=>w n k i))
    (actualCountableRootJet v0 (fun k=>w0 k i)) actual_particle_chamber_sign_measurable actual_particle_chamber_sign_bound
    (fun n=>(hMem n i).2.1) (hMem0 i).2.1 (hJoint i).2
  exact ⟨hVal.2.2,fun i=>(hGrad i).2.2⟩

#print axioms actual_canonical_physical_lattice_filler_joint_strong
end LiebFiniteSpinSewing
