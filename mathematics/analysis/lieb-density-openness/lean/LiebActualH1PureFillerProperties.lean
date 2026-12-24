import LiebActualH1PureFillerClass

/-! Literal density, support, exchange and uniform kinetic estimate
of Lemma 3 for the actual H¹₀ classes, including arbitrary total
nonnegative root mass. The absolute-value symmetric filler has
no greater kinetic energy than the signed filler. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "R" => ActualNonnegativeH1Root d
local notation "S" => ActualScalarH1Zero N d

theorem actual_pure_filler_graph_properties :
    ∃ C:ℝ,0≤C ∧ ∀ (bos:Bool) (A:ActualPhysicalRootApprox d) (ell:ℝ) (hℓ:0<ell),
      let v:=actualPureFillerGraphValue bos N A ell hℓ
      let w:=actualPureFillerGraphJet bos N A ell hℓ
      (∀ᵐ x ∂volume,actualPhysicalScalarDensity v x=(A.f x)^2) ∧
      (∀ (σ:Equiv.Perm (Fin (N+1))) x,v (actualPhysicalPermute σ x)=(if bos then 1 else actualRealPermutationSign σ)*v x) ∧
      (∀ x,ell<actualPhysicalConfigRadius x→v x=0) ∧
      (∑ i:I,∫ x,(w i x)^2)≤C*((∑ j,∫ x,(A.df j x)^2)+ell⁻¹^2*(∫ x,(A.f x)^2)) := by
  obtain ⟨C,hC,hCore⟩:=actual_canonical_physical_lattice_filler_core (N:=N) (d:=d)
  refine ⟨C,hC,?_⟩
  intro bos A ell hℓ
  have h:=hCore A ell hℓ
  cases bos
  · refine ⟨h.2.2.2.1,?_,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
    intro σ x
    have he:actualPhysicalPermute σ x=(fun i=>x (σ i)):=by funext i;exact actual_physical_permute_apply σ x i
    simpa only [actualPureFillerGraphValue, Bool.false_eq_true, ↓reduceIte,he] using h.2.2.2.2.1 σ x
  · have hSym:=actual_bosonic_filler_density_support_symmetry (N:=N) A ell hℓ
    refine ⟨hSym.1,?_,hSym.2.2,?_⟩
    · intro σ x
      simpa only [actualPureFillerGraphValue,↓reduceIte,one_mul] using hSym.2.1 σ x
    · apply le_trans _ h.2.2.2.2.2.2
      apply Finset.sum_le_sum
      intro i _
      have hJ:=h.2.1 i
      have hB:MemLp (actualBosonicLatticeFillerJet N A ell hℓ i) 2 :=
        actual_Hilbert_unit_slot_memLp volume _ _
          (actual_Hilbert_direction_measurable volume _ h.1.aestronglyMeasurable)
          (fun x=>actual_Hilbert_direction_bound _) hJ
      apply integral_mono ((memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mp hB)
        ((memLp_two_iff_integrable_sq hJ.aestronglyMeasurable).mp hJ)
      intro x
      simpa only [actualPureFillerGraphJet,↓reduceIte,sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (actual_bosonic_filler_jet_bound (N:=N) A ell hℓ i x)

theorem actual_scalar_physical_density_ae_congr (v w:X→ℝ) (h:v=ᵐ[volume] w) :
    actualPhysicalScalarDensity v=ᵐ[volume] actualPhysicalScalarDensity w := by
  let e:=actualPhysicalConsSplit N d
  have hp:=actual_physical_cons_split_measure N d
  have h' := hp.quasiMeasurePreserving.ae h
  have h'' : ∀ᵐ p ∂(volume : Measure E).prod (volume : Measure Y),
      v (Fin.cons p.1 p.2)=w (Fin.cons p.1 p.2) := by
    filter_upwards [h'] with p hq
    rcases p with ⟨x,y⟩
    change v (e (x,y))=w (e (x,y)) at hq
    rwa [actual_physical_cons_split_apply] at hq
  filter_upwards [Measure.ae_ae_of_ae_prod h''] with x hx
  unfold actualPhysicalScalarDensity
  congr 1
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  rw [hy]

def actualH1RootConeValue {Ω:Set E} (w:R Ω) (x:E) : ℝ :=
  w.1.1 ((actualSingletonParticleEquiv d).symm x)

theorem actual_H1_root_cone_rep_value {Ω:Set E} (w:R Ω) :
    (actualPureFillerRootRep w).f=ᵐ[volume] actualH1RootConeValue w := by
  let A:=actualPureFillerRootRep w
  have hA:=actual_pure_filler_root_rep_spec w
  have h: A.singletonConfig.value=ᵐ[volume] w.1.1 :=
    (actual_H1_ambient_class_ae A.singletonConfig w.1 hA.2.2).1
  let e:=actualSingletonParticleEquiv d
  have hh:=((actual_singleton_particle_measure (d:=d)).symm e).quasiMeasurePreserving.ae h
  filter_upwards [hh] with x hx
  change A.f (e (e.symm x))=actualH1RootConeValue w x at hx
  simpa only [MeasurableEquiv.apply_symm_apply] using hx

theorem actual_H1_root_cone_kinetic {Ω:Set E} (w:R Ω) :
    (∑ j:Fin (d+1),∫ x,((actualPureFillerRootRep w).df j x)^2)=
      ∑ j:Fin (d+1),‖w.1.2 (0,j)‖^2 := by
  let A:=actualPureFillerRootRep w
  have hA:=actual_pure_filler_root_rep_spec w
  apply Finset.sum_congr rfl
  intro j _
  rw [actual_L2_class_norm_squared volume,←(actual_singleton_particle_measure (d:=d)).integral_comp
    (actualSingletonParticleEquiv d).measurableEmbedding (fun x=>A.df j x^2)]
  apply integral_congr_ae
  filter_upwards [(actual_H1_ambient_class_ae A.singletonConfig w.1 hA.2.2).2 (0,j)] with x hx
  change A.df j ((actualSingletonParticleEquiv d) x)=w.1.2 (0,j) x at hx
  simp only [hx,Real.norm_eq_abs,sq_abs]

theorem actual_H1_pure_filler_Lemma3 {Ω:Set E} (hΩ:IsOpen Ω) :
    ∃ C:ℝ,0≤C ∧ ∀ (bos:Bool) (ell:{r:ℝ // 0<r}) (w:R Ω),
      let F:=actualPureFillerClass (N:=N) hΩ bos ell w
      (∀ᵐ x ∂volume,actualPhysicalScalarDensity F.1.1 x=(actualH1RootConeValue w x)^2) ∧
      (∀ σ:Equiv.Perm (Fin (N+1)),∀ᵐ x ∂volume,
        F.1.1 (actualPhysicalPermute σ x)=(if bos then 1 else actualRealPermutationSign σ)*F.1.1 x) ∧
      (∀ᵐ x ∂volume,ell.1<actualPhysicalConfigRadius x→F.1.1 x=0) ∧
      (∑ i:I,‖F.1.2 i‖^2)≤C*((∑ j:Fin (d+1),‖w.1.2 (0,j)‖^2)+ell.1⁻¹^2*‖w.1.1‖^2) := by
  obtain ⟨C,hC,hAll⟩:=actual_pure_filler_graph_properties (N:=N) (d:=d)
  refine ⟨C,hC,?_⟩
  intro bos ell w
  let A:=actualPureFillerRootRep w
  let G:=actualPureFillerGraph (N:=N) hΩ bos w ell.1 ell.2
  let F:=actualPureFillerClass (N:=N) hΩ bos ell w
  have hG:=actual_pure_filler_graph_spec (N:=N) hΩ bos w ell.1 ell.2
  have hV := (actual_H1_ambient_class_ae G F.1 rfl).1
  have hJ := (actual_H1_ambient_class_ae G F.1 rfl).2
  have h:=hAll bos A ell.1 ell.2
  have hDen:=actual_scalar_physical_density_ae_congr G.value F.1.1 hV
  have hR:=actual_H1_root_cone_rep_value w
  refine ⟨?_,?_,?_,?_⟩
  · have hD:∀ᵐ x ∂volume,actualPhysicalScalarDensity G.value x=(A.f x)^2 := by rw [show G.value=_ from hG.1];exact h.1
    filter_upwards [hD,hDen,hR] with x hx hy hz
    rw [←hy,hx,hz]
  · intro σ
    have hp:=(actual_physical_permute_measure (d:=d) σ).quasiMeasurePreserving.ae hV
    filter_upwards [hp,hV] with x hx hy
    rw [←hx,←hy,show G.value=_ from hG.1]
    exact h.2.1 σ x
  · filter_upwards [hV] with x hx
    intro he
    rw [←hx,show G.value=_ from hG.1]
    exact h.2.2.1 x he
  · have hOut:(∑ i:I,‖F.1.2 i‖^2)=∑ i:I,∫ x,(G.jet i x)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [actual_L2_class_norm_squared volume]
      apply integral_congr_ae
      filter_upwards [hJ i] with x hx
      simp only [hx,Real.norm_eq_abs,sq_abs]
    have hIn:‖w.1.1‖^2=∫ x,(A.f x)^2 := by
      rw [actual_L2_class_norm_squared volume,actual_root_singleton_ambient_mass A w.1 (actual_pure_filler_root_rep_spec w).2.2]
      simp only [Real.norm_eq_abs,sq_abs]
    change (∑ i:I,‖F.1.2 i‖^2)≤C*((∑ j:Fin (d+1),‖w.1.2 (0,j)‖^2)+ell.1⁻¹^2*‖w.1.1‖^2)
    rw [hOut,hIn,←actual_H1_root_cone_kinetic w,show G.jet=_ from hG.2.1]
    exact h.2.2.2

#print axioms actual_pure_filler_graph_properties
#print axioms actual_scalar_physical_density_ae_congr
#print axioms actual_H1_root_cone_rep_value
#print axioms actual_H1_root_cone_kinetic
#print axioms actual_H1_pure_filler_Lemma3
end LiebFiniteSpinSewing
