import KlingerAdaptiveStream

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PushyBethe
variable {ι : Type*}

theorem exposureStream_iid (R : FreshExposure ι) (p : ℝ≥0) (hp : p≤1) :
    (siteVacancyLaw ι p hp).map (exposureStream R)=vacancyStreamLaw p hp := by
  unfold vacancyStreamLaw
  apply Measure.eq_infinitePi
  intro s t ht
  let n := s.sup id+1
  have hn (i : ℕ) (hi : i∈s) : i<n := by
    have hh : i≤s.sup id := Finset.le_sup (f:=id) hi
    dsimp [n]; omega
  let E : Set (Fin n → Bool) := {w | ∀ j : ℕ, ∀ hj:j∈s, w ⟨j,hn j hj⟩∈t j}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have he : vacancyPrefix n ⁻¹' E=Set.pi (s:Set ℕ) t := by
    ext w
    simp [E,vacancyPrefix]
  have hm := exposureStream_measurable R
  have hpref := vacancyPrefix_measurable n
  calc
    _ = ((siteVacancyLaw ι p hp).map (exposureStream R)) (vacancyPrefix n ⁻¹' E) := by rw [he]
    _ = (((siteVacancyLaw ι p hp).map (exposureStream R)).map (vacancyPrefix n)) E := by
      rw [Measure.map_apply hpref hE]
    _ = (vacancyFiniteLaw n p hp) E := by
      rw [Measure.map_map hpref hm]
      exact congrArg (fun μ : Measure (Fin n → Bool) => μ E) (exposureStream_prefix_law R n p hp)
    _ = ((vacancyStreamLaw p hp).map (vacancyPrefix n)) E := by rw [vacancyPrefix_law]
    _ = vacancyStreamLaw p hp (vacancyPrefix n ⁻¹' E) := by rw [Measure.map_apply hpref hE]
    _ = ∏ i ∈ s, vacancyBernoulli p hp (t i) := by
      rw [he,vacancyStreamLaw]
      exact Measure.infinitePi_pi (μ:=fun _ : ℕ => vacancyBernoulli p hp) ht

theorem adaptive_first_stop_probability (R : FreshExposure ι) {D C m : ℕ}
    (hD : 0<D) (hC : 0<C) (p : ℝ≥0) (hp : p≤1) :
    (siteVacancyLaw ι p hp ((exposureStream R) ⁻¹' streamFirstStop D C (C+D*m))).toReal =
       (C:ℝ)/(C+D*m:ℕ)*((C+D*m).choose m:ℝ)*(p:ℝ)^m*(1-(p:ℝ))^(C+(D-1)*m) := by
  have hmeas : MeasurableSet (streamFirstStop D C (C+D*m)) := by
    rw [stream_first_stop_iff hD,streamQueueEvent]
    exact (vacancyQueueEvent_measurable D C (C+D*m) m).preimage (vacancyPrefix_measurable _)
  rw [←Measure.map_apply (exposureStream_measurable R) hmeas,exposureStream_iid]
  exact stream_first_stop_probability hD hC p hp

#print axioms exposureStream_iid
#print axioms adaptive_first_stop_probability
end PushyBethe
