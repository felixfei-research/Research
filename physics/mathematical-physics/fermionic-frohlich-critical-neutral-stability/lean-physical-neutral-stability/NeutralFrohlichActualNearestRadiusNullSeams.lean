import NeutralFrohlichActualNearestRadiusLipschitz

/-! The actual distance ties and cap-equality seams in configuration
space are null. With one particle coordinate held free, each seam is
a literal sphere; product Lebesgue Fubini handles all configurations. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem particleVolume_ae_distance_ne_other_radius (i k:ι) (hik:i≠k)
    (ρ:({j:ι // j≠k}→PhysSpace)→ℝ) (hρ:Measurable ρ):
    ∀ᵐ X ∂particleVolume ι,dist (X i) (X k)≠ρ (fun j=>X j.1) := by
  let ik:{j:ι // j≠k}:=⟨i,hik⟩
  let Ω := {j:ι // j≠k}→PhysSpace
  let p (a:PhysSpace) (z:Ω):Prop:=dist (z ik) a≠ρ z
  have hm:MeasurableSet {z:PhysSpace×Ω|p z.1 z.2} := by
    have hA:Measurable (fun z:PhysSpace×Ω=>dist (z.2 ik) z.1):=
      (measurable_pi_apply ik).comp measurable_snd |>.dist measurable_fst
    exact (measurableSet_eq_fun hA (hρ.comp measurable_snd)).compl
  have hz:∀ᵐ z ∂particleVolume {j:ι // j≠k},∀ᵐ a:PhysSpace ∂volume,p a z:=by
    apply Eventually.of_forall
    intro z
    have h := Measure.addHaar_sphere (volume : Measure PhysSpace) (z ik) (ρ z)
    rw [ae_iff]
    have he : {a:PhysSpace|¬p a z}=Metric.sphere (z ik) (ρ z) := by
      ext a
      simp [p,dist_comm,dist_eq_norm]
    rw [he]
    exact h
  have h : ∀ᵐ q ∂(volume : Measure PhysSpace).prod (particleVolume {j:ι // j≠k}),p q.1 q.2 :=
    (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 hz)
  have h' := (splitOne_volume k).quasiMeasurePreserving.ae h
  exact h'.mono fun X hX=>hX

theorem particleVolume_ae_distinct_distance (i j k:ι)(hij:i≠j)(hik:i≠k)(hjk:j≠k):
    ∀ᵐ X ∂particleVolume ι,dist (X i) (X k)≠dist (X i) (X j) :=
  particleVolume_ae_distance_ne_other_radius i k hik
    (fun z=>dist (z ⟨i,hik⟩) (z ⟨j,hjk⟩)) ((measurable_pi_apply _).dist (measurable_pi_apply _))

theorem particleVolume_ae_distance_ne_cap (i k:ι)(hik:i≠k)(c0 α:ℝ):
    ∀ᵐ X ∂particleVolume ι,dist (X i) (X k)≠4*globalRadius c0 α :=
  particleVolume_ae_distance_ne_other_radius i k hik (fun _=>4*globalRadius c0 α) measurable_const

theorem particleVolume_ae_regular_radii (c0 α:ℝ):
    ∀ᵐ X ∂particleVolume ι,Function.Injective X ∧
    (∀ i j k:ι,i≠j→i≠k→j≠k→dist (X i) (X k)≠dist (X i) (X j)) ∧
    (∀ i j:ι,i≠j→dist (X i) (X j)≠4*globalRadius c0 α) := by
  have h1:∀ᵐ X ∂particleVolume ι,∀ i j k:ι,i≠j→i≠k→j≠k→dist (X i) (X k)≠dist (X i) (X j) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro k
    by_cases hij:i=j
    · exact Eventually.of_forall fun _ h=>False.elim (h hij)
    by_cases hik:i=k
    · exact Eventually.of_forall fun _ _ h=>False.elim (h hik)
    by_cases hjk:j=k
    · exact Eventually.of_forall fun _ _ _ h=>False.elim (h hjk)
    exact (particleVolume_ae_distinct_distance i j k hij hik hjk).mono fun _ h _ _ _=>h
  have h2:∀ᵐ X ∂particleVolume ι,∀ i j:ι,i≠j→dist (X i) (X j)≠4*globalRadius c0 α := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij:i=j
    · exact Eventually.of_forall fun _ h=>False.elim (h hij)
    exact (particleVolume_ae_distance_ne_cap i j hij c0 α).mono fun _ h _=>h
  exact particleVolume_collision_free.and (h1.and h2)

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.particleVolume_ae_distinct_distance
#print axioms NeutralFrohlichGram.particleVolume_ae_distance_ne_cap
#print axioms NeutralFrohlichGram.particleVolume_ae_regular_radii
