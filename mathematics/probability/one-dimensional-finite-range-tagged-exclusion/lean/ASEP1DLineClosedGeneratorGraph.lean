import ASEP1DLineGeneratorEnergyIdentity
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
def lineGeneratorGraph (m:Bool) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):Submodule ℝ (LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1):=
  LinearMap.range ((lineCylinderToLp ρ hρ hρ1).prod ((lineCylinderToLp ρ hρ hρ1).comp (lineGeneratorLinear m S hS p hp L hL hZ)))
theorem lineGeneratorGraph_dissipative (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1)
    (ha:a∈lineGeneratorGraph m S hS p hp L hL hZ ρ hρ hρ1):
    inner ℝ a.1 a.2≤0:=by
  obtain ⟨F,rfl⟩:=ha
  have H:=lineGenerator_energyIdentity m S hS ρ hρ hρ1 p hp hpos L _ hL (physicalCylinderRadius_spec F).1 hZ F (physicalCylinderRadius_spec F).2
  have H0:0≤∫η,lineArrowSquare m S p (physicalCylinderRadius F) L F.1 η ∂palmMeasure ρ hρ hρ1:=by
    apply integral_nonneg
    intro η
    exact Finset.sum_nonneg fun z hz=>mul_nonneg (hp z) (Finset.sum_nonneg fun u hu=>sq_nonneg _)
  change inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ F))≤0
  linarith
theorem lineClosedGraph_dissipative (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1)
    (ha:a∈(lineGeneratorGraph m S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure):
    inner ℝ a.1 a.2≤0:=by
  let C: Set (LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1):={a|inner ℝ a.1 a.2≤0}
  have hC:IsClosed C:=isClosed_le (continuous_fst.inner continuous_snd) continuous_const
  exact closure_minimal (fun a ha=>lineGeneratorGraph_dissipative m S hS ρ hρ hρ1 p hp hpos L hL hZ a ha) hC ha
def realGraphResolventMap (H:Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] (lam:ℝ):(H×H)→L[ℝ]H:=
  lam • ContinuousLinearMap.fst ℝ H H-ContinuousLinearMap.snd ℝ H H
theorem realGraphResolvent_coercivity {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (lam:ℝ) (hlam:0<lam) (u v:H)
    (hd:inner ℝ u v≤0):lam*‖u‖≤‖lam•u-v‖:=by
  by_cases hu:‖u‖=0
  · simp [hu]
  have hup:0<‖u‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
  have HI:lam*‖u‖^2≤ inner ℝ u (lam•u-v):=by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    linarith
  have HH:lam*‖u‖^2≤‖u‖*‖lam•u-v‖:=HI.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  apply le_of_mul_le_mul_left _ hup
  nlinarith
theorem realGraphResolvent_pairCoercivity {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (lam:ℝ) (hlam:0<lam) (z:H×H)
    (hd:inner ℝ z.1 z.2≤0):‖z‖≤(max (1/lam) 2)*‖realGraphResolventMap H lam z‖:=by
  let w:=realGraphResolventMap H lam z
  have h1:lam*‖z.1‖≤‖w‖:=realGraphResolvent_coercivity lam hlam z.1 z.2 hd
  have h2:‖z.2‖≤2*‖w‖:=by
    have he:z.2=lam•z.1-w:=by change _=lam•z.1-(lam•z.1-z.2);abel
    calc
      ‖z.2‖=‖lam•z.1-w‖:=congrArg norm he
      _≤‖lam•z.1‖+‖w‖:=norm_sub_le _ _
      _=lam*‖z.1‖+‖w‖:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hlam]
      _≤_:=by linarith
  rw [Prod.norm_def,max_le_iff]
  constructor
  · have hh:‖z.1‖≤(1/lam)*‖w‖:=by rw [one_div,mul_comm,←div_eq_mul_inv,le_div_iff₀ hlam];nlinarith
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
theorem realGraphResolvent_antilipschitz {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (lam:ℝ) (hlam:0<lam)
    (G:Submodule ℝ (H×H)) (hd:∀z∈G,inner ℝ z.1 z.2≤0):
    AntilipschitzWith (⟨max (1/lam) 2,le_trans (by norm_num:0≤(2:ℝ)) (le_max_right _ _)⟩:NNReal)
      (fun z:G=>realGraphResolventMap H lam z.1):=by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  change dist x.1 y.1≤_ * dist _ _
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact realGraphResolvent_pairCoercivity lam hlam (x.1-y.1) (hd _ (G.sub_mem x.2 y.2))
#print axioms lineGeneratorGraph_dissipative
#print axioms lineClosedGraph_dissipative
#print axioms realGraphResolvent_coercivity
#print axioms realGraphResolvent_pairCoercivity
#print axioms realGraphResolvent_antilipschitz
end
end ASEP1D
