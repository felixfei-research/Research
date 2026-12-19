import AABPoissonCountSquare
import AABGenuineJumpPaths
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace AABFluid
open OnlineTreeControl Classical
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem iid_atomless_clock_strict_order {X E : Type*} [MeasurableSpace X] [Fintype E]
    (ν : Measure X) [IsProbabilityMeasure ν] (T : X → ℝ) (hT : Measurable T)
    [NoAtoms (ν.map T)] :
    ∀ᵐ u ∂Measure.pi (fun _ : E => ν), Function.Injective (fun i => T (u i)) := by
  let m := Measure.pi (fun _ : E => ν)
  let μ := ν.map T
  have hD : iIndepFun (fun e (u : E → X) => T (u e)) m :=
    iIndepFun_pi (fun _ => hT.aemeasurable)
  have hM (i : E) : Measurable (fun u : E → X => T (u i)) :=
    hT.comp (measurable_pi_apply i)
  have hm (i : E) : m.map (fun u : E → X => T (u i)) = μ := by
    change m.map (T ∘ (fun u : E → X => u i)) = ν.map T
    rw [← Measure.map_map hT (measurable_pi_apply i : Measurable (fun u : E → X => u i)),
      (measurePreserving_eval (fun _ : E => ν) i).map_eq]
  have h (i j : E) (hij : i ≠ j) : ∀ᵐ u ∂m, T (u i) ≠ T (u j) := by
    have he := (indepFun_iff_map_prod_eq_prod_map_map (hM i).aemeasurable
      (hM j).aemeasurable).mp (hD.indepFun hij)
    rw [hm,hm] at he
    have hs : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hh : (μ.prod μ) {z | z.1 = z.2} = 0 := by
      rw [Measure.prod_apply hs]
      have hF : (fun x => μ (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2})) = fun _ => 0 := by
        funext x
        have hset : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := by
          ext y
          simp [eq_comm]
        rw [hset,measure_singleton]
      rw [hF,lintegral_zero]
    rw [← he,Measure.map_apply ((hM i).prodMk (hM j)) hs] at hh
    simpa [ae_iff] using hh
  have he : ∀ᵐ u ∂m, ∀ i j : E, i ≠ j → T (u i) ≠ T (u j) := by
    simp only [Filter.eventually_all]
    exact h
  filter_upwards [he] with u hu
  intro i j he
  exact not_ne_iff.mp (fun hij => hu i j hij he)

theorem cheapPoisson_clock_noAtoms (n : ℕ) (h M : ℝ) :
    NoAtoms ((cheapPoissonPointLaw n h M).map (fun x => x.2.1)) := by
  constructor
  intro t
  have hme : Measurable (fun x : PoissonMarkedOffer n => x.2.1) := measurable_fst.comp measurable_snd
  rw [Measure.map_apply hme (measurableSet_singleton t)]
  have hset : (fun x : PoissonMarkedOffer n => x.2.1) ⁻¹' {t} =
      Set.univ ×ˢ ({t} ×ˢ (Set.univ : Set ℝ)) := by
    ext x
    simp
  rw [hset, cheapPoissonPointLaw, Measure.smul_apply, cheapPoissonIntensity,
    Measure.prod_prod, Measure.prod_prod, Measure.restrict_apply (measurableSet_singleton _)]
  have hz : (volume : Measure ℝ) ({t} ∩ Ioc 0 h) = 0 := by
    exact measure_mono_null inter_subset_left (measure_singleton _)
  rw [hz,zero_mul,mul_zero,smul_zero]

theorem genuineCheapPoisson_clock_strict_order {n : ℕ} (hn : 2≤n)
    {h M : ℝ} (hh : 0<h) (hM : 0<M) (k : ℕ) :
    ∀ᵐ u ∂Measure.pi (fun _ : Fin k => cheapPoissonPointLaw n h M),
      Function.Injective (fun i => (u i).2.1) := by
  letI := cheapPoissonPointLaw_probability hn hh hM
  letI := cheapPoisson_clock_noAtoms n h M
  exact iid_atomless_clock_strict_order _ (fun x : PoissonMarkedOffer n => x.2.1)
    (measurable_fst.comp measurable_snd)

#print axioms genuineCheapPoisson_clock_strict_order
#print axioms iid_atomless_clock_strict_order
end AABFluid
