import KlingerBernoulliMass

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace PushyBethe

def vacancyStreamLaw (p : ℝ≥0) (hp : p≤1) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ => vacancyBernoulli p hp

instance vacancyStreamLaw_prob (p : ℝ≥0) (hp : p≤1) :
    IsProbabilityMeasure (vacancyStreamLaw p hp) := by
  unfold vacancyStreamLaw
  infer_instance

def vacancyPrefix (L : ℕ) (w : ℕ → Bool) : Fin L → Bool :=
  fun j => w j.val

theorem vacancyPrefix_measurable (L : ℕ) : Measurable (vacancyPrefix L) := by
  unfold vacancyPrefix
  fun_prop

theorem vacancyPrefix_law (L : ℕ) (p : ℝ≥0) (hp : p≤1) :
    (vacancyStreamLaw p hp).map (vacancyPrefix L)=vacancyFiniteLaw L p hp := by
  unfold vacancyFiniteLaw
  symm
  apply Measure.pi_eq
  intro t ht
  rw [Measure.map_apply (vacancyPrefix_measurable L) (.univ_pi ht)]
  let T : ℕ → Set Bool := fun j => if h:j<L then t ⟨j,h⟩ else Set.univ
  have he : vacancyPrefix L ⁻¹' (Set.univ.pi t)=Set.pi (Finset.range L) T := by
    ext w
    constructor
    · intro hw j hj
      have hj' : j<L := Finset.mem_range.mp hj
      have hh : w j∈t ⟨j,hj'⟩ := hw ⟨j,hj'⟩ (Set.mem_univ _)
      simpa [T,hj'] using hh
    · intro hw j hj
      have hh := hw j.val (Finset.mem_range.mpr j.isLt)
      simpa [vacancyPrefix,T,j.isLt] using hh
  rw [he,vacancyStreamLaw]
  have hh := Measure.infinitePi_pi (μ:=fun (_:ℕ) => vacancyBernoulli p hp) (s:=Finset.range L) (t:=T) (fun j hj => by simpa [T,Finset.mem_range.mp hj] using ht ⟨j,Finset.mem_range.mp hj⟩)
  rw [hh,Finset.prod_range]
  simp [T]

theorem vacancyQueueEvent_measurable (D C L m : ℕ) :
    MeasurableSet (vacancyQueueEvent D C L m) := by
  exact Set.Finite.measurableSet (Set.toFinite _)

def streamQueueEvent (D C L m : ℕ) : Set (ℕ → Bool) :=
  vacancyPrefix L ⁻¹' vacancyQueueEvent D C L m

theorem stream_queue_mass {D C L m : ℕ} [NeZero L] (hC : 0<C)
    (hL : L=C+D*m) (p : ℝ≥0) (hp : p≤1) :
    (vacancyStreamLaw p hp (streamQueueEvent D C L m)).toReal =
      (C:ℝ)/L*(L.choose m:ℝ)*(p:ℝ)^m*(1-(p:ℝ))^(L-m) := by
  unfold streamQueueEvent
  rw [←Measure.map_apply (vacancyPrefix_measurable L) (vacancyQueueEvent_measurable D C L m),
    vacancyPrefix_law]
  exact vacancyQueueEvent_real_mass hC hL p hp

#print axioms vacancyPrefix_law
#print axioms stream_queue_mass
end PushyBethe
