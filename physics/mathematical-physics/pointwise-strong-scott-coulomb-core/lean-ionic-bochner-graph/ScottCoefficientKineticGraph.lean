import ScottIonicSpinFiber

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace FourierTransform Topology LinearPMap
variable {d:ℕ}{H K:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
  [NormedAddCommGroup K][InnerProductSpace ℂ K][CompleteSpace K]
local notation "L" => Lp H 2 (volume:Measure (Space d))
local notation "F" => Lp K 2 (volume:Measure (Space d))
local notation "A" => actualFreeKinetic (H:=H) (d:=d)
local notation "B" => actualFreeKinetic (H:=K) (d:=d)
set_option maxHeartbeats 1800000

/-- Bounded complex-linear coefficient extraction commutes with the
actual Fourier unitary between arbitrary complete Hilbert fibres. -/
theorem actual_coefficient_fourier_commute (S:H→L[ℂ] K)(u:L):
    actualFourierUnitary (S.compLpL 2 volume u)=S.compLpL 2 volume (actualFourierUnitary u):=by
  let U:=S.compLpL 2 (volume:Measure (Space d))
  let FH:=actualFourierUnitary (H:=H) (d:=d)
  let FK:=actualFourierUnitary (H:=K) (d:=d)
  refine DenseRange.induction_on (e:=fun v:l1l2Domain (H:=H) (d:=d)=>(v:L))
    l1l2_dense.denseRange_val (p:=fun v:L=>FK (U v)=U (FH v)) u ?_ ?_
  · exact isClosed_eq (FK.continuous.comp U.continuous) (U.continuous.comp FH.continuous)
  · intro v
    have hv:Integrable ((v:L):Space d→H) volume:=v.prop
    have h1:Integrable (U (v:L):Space d→K) volume:=
      (S.integrable_comp hv).congr (S.coeFn_compLpL (v:L)).symm
    apply Lp.ext
    filter_upwards [full_fourier_integrable_ae (U (v:L)) h1,S.coeFn_compLpL (FH (v:L)),
      full_fourier_integrable_ae (v:L) hv] with k ha hb hc
    change FK (U (v:L)) k=U (FH (v:L)) k
    rw [ha,hb,hc]
    refine (fourier_ae_congr (S.coeFn_compLpL (v:L)) k).trans ?_
    rw [canonicalFourier_eq,canonicalFourier_eq]
    simp_rw [←S.map_smul]
    exact S.integral_comp_comm (phase_density_integrable _ hv k)

theorem coefficient_free_domain (S:H→L[ℂ] K)(u:(A).domain):
    S.compLpL 2 volume (u:L)∈(B).domain:=by
  let P:=S.compLpL 2 (volume:Measure (Space d))
  let FH:=actualFourierUnitary (H:=H) (d:=d)
  rw [actual_free_kinetic_domain,actual_coefficient_fourier_commute]
  have hm:MemLp (fun k=>kineticWeight k • FH (u:L) k) 2 volume:=u.prop
  have h:=S.comp_memLp' hm
  apply h.ae_eq
  filter_upwards [S.coeFn_compLpL (FH (u:L))] with k hk
  change S (kineticWeight k • FH (u:L) k)=kineticWeight k • P (FH (u:L)) k
  rw [hk]
  exact S.toLinearMap.map_smul_of_tower _ _

/-- Selecting any bounded spin coefficient takes the genuine
spectator free H² graph into the genuine free H² graph of the
corresponding spin component. -/
theorem coefficient_free_graph (S:H→L[ℂ] K)(u:(A).domain):
    let P:=S.compLpL 2 (volume:Measure (Space d))
    (P (u:L),P (A u))∈(B).graph:=by
  intro P
  let v:(B).domain:=⟨P (u:L),coefficient_free_domain S u⟩
  refine (B).mem_graph_iff.mpr ⟨v,rfl,?_⟩
  let FH:=actualFourierUnitary (H:=H) (d:=d)
  let FK:=actualFourierUnitary (H:=K) (d:=d)
  apply FK.injective
  rw [show P (A u)=S.compLpL 2 volume (A u) from rfl,actual_coefficient_fourier_commute]
  apply Lp.ext
  filter_upwards [actual_free_kinetic_fourier_graph v,actual_free_kinetic_fourier_graph u,
      S.coeFn_compLpL (FH (A u)),S.coeFn_compLpL (FH (u:L))] with k h1 h2 h3 h4
  change FK (B v) k=P (FH (A u)) k
  rw [h1,h3,h2]
  change kineticWeight k • FK (P (u:L)) k=S (kineticWeight k • FH (u:L) k)
  rw [show P (u:L)=S.compLpL 2 volume (u:L) from rfl,actual_coefficient_fourier_commute,h4]
  exact (S.toLinearMap.map_smul_of_tower _ _).symm

theorem coefficient_comp_toLp (S:H→L[ℂ] K){g:Space d→H}(hg:MemLp g 2 volume):
    S.compLpL 2 volume (hg.toLp g)=(S.comp_memLp' hg).toLp (S ∘ g):=by
  apply Lp.ext
  filter_upwards [S.coeFn_compLpL (hg.toLp g),hg.coeFn_toLp,(S.comp_memLp' hg).coeFn_toLp] with x h1 h2 h3
  rw [h1,h2,h3]
  rfl

end
end ScottKinetic
#print axioms ScottKinetic.actual_coefficient_fourier_commute
#print axioms ScottKinetic.coefficient_free_graph
#print axioms ScottKinetic.coefficient_comp_toLp
