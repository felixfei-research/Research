import LiebActualDirichletFiniteFiller

/-! The same actual canonical countable lattice-Harriman filler
is in the compact-domain Dirichlet strong graph whenever the
input root admits its actual compact-C1 approximation in Ω.
The finite head and literal wall sign preserve the ideal; the
actual countable norm/gradient strong limit closes it on Ω^N. -/
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d N : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_canonical_filler_Dirichlet_graph (Ω : Set E) (F : ActualPhysicalRootApprox d)
    (hF : ActualRootDirichletSupported Ω F) (ell : ℝ) (hℓ : 0<ell) :
    ActualConfigDirichletGraph (actualPhysicalProductDomain N Ω)
      (actualCanonicalLatticeFiller N F ell hℓ) (actualCanonicalLatticeFillerJet N F ell hℓ) := by
  let h := actualFillerScale (d+1) (N+1) ell
  have hh : 0<h := div_pos hℓ (by positivity : 0<4*Real.sqrt ((d+1:ℕ):ℝ)*Real.sqrt ((N+1:ℕ):ℝ))
  let A k := actualPhysicalLatticeHarriman F h hh k
  let G k := actualPhysicalLatticeConfig N F h hh k
  let v k := (G k).value
  let w (i : I) k := (G k).jet i
  let χ := actualParticleChamberSign N d
  let V n x := χ x*actualFiniteHeadRoot v n x
  let W n i x := χ x*actualFiniteHeadRootJet v (w i) n x
  let V0 x := χ x*actualCountableRoot v x
  let W0 i x := χ x*actualCountableRootJet v (w i) x
  have hDom k := actual_physical_lattice_Harriman_Dirichlet_graph (N:=N) Ω F hF h hh k
  have hFinite (n : ℕ) : ActualConfigDirichletGraph (actualPhysicalProductDomain N Ω) (V n) (W n) := by
    have h := actual_finite_Harriman_signed_Dirichlet_graph (N:=N) (M:=n)
      (actualPhysicalProductDomain N Ω) (fun k=>A k) (fun k=>hDom k)
    change ActualConfigDirichletGraph _ (fun x=>χ x*(actualFiniteConfigApprox (fun k : Fin n=>G k)).root x)
      (fun i x=>χ x*(actualFiniteConfigApprox (fun k : Fin n=>G k)).rootJet i x) at h
    simp_rw [actual_finite_head_root_matches G n,actual_finite_head_root_jet_matches G n] at h
    exact h
  have hMeas k := actual_physical_lattice_config_measurable (N:=N) F h hh k
  have hSum := actual_physical_lattice_config_summable (N:=N) F h hh
  have hI k := (memLp_two_iff_integrable_sq (G k).valueMem.aestronglyMeasurable).mp (G k).valueMem
  have hJI k i := (memLp_two_iff_integrable_sq ((G k).jetMem i).aestronglyMeasurable).mp ((G k).jetMem i)
  have hNorm (i : I) := actual_countable_norm_and_jet_strong volume v (w i) (fun k=>(hMeas k).1)
    (fun k=>(hMeas k).2 i) hI (fun k=>hJI k i) hSum.1 (hSum.2 i)
  let i0 : I := (0,0)
  have hV := actual_fixed_real_sign_strong volume χ (actualFiniteHeadRoot v) (actualCountableRoot v)
    actual_particle_chamber_sign_measurable actual_particle_chamber_sign_bound (hNorm i0).2.2.1 (hNorm i0).1 (hNorm i0).2.2.2.2.1
  have hW (i : I) := actual_fixed_real_sign_strong volume χ (actualFiniteHeadRootJet v (w i)) (actualCountableRootJet v (w i))
    actual_particle_chamber_sign_measurable actual_particle_chamber_sign_bound (hNorm i).2.2.2.1 (hNorm i).2.1 (hNorm i).2.2.2.2.2.1
  have hClosed := actual_config_Dirichlet_graph_strong_closed (actualPhysicalProductDomain N Ω) V W V0 W0 hFinite hV.1
    (fun i=>(hW i).1) (by simpa only [Real.norm_eq_abs,sq_abs] using hV.2.2)
    (fun i=>by simpa only [Real.norm_eq_abs,sq_abs] using (hW i).2.2)
  exact hClosed

#print axioms actual_canonical_filler_Dirichlet_graph
end LiebFiniteSpinSewing
