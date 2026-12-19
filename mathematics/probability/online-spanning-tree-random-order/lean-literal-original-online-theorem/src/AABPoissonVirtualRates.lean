import AABPoissonPhysicalMaximal
import AABVirtualTypeRates
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem physical_poisson_normalized_pair_rates {n K : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (b : Fin n→P) (hn : 0<n) :
    (∀ i j : Fin K, i < j →
      ((cutEdges (smallClass b i) (smallClass b j)).card:ℝ)/(n:ℝ)^2 =
        pairRate (virtualState b K) i j) ∧
    (∀ i : Fin K, ((cutEdges (giantClass b K) (smallClass b i)).card:ℝ)/(n:ℝ)^2 =
      giantRate (virtualState b K) i) ∧
    (∀ i : Fin K, |((eligibleWithin b (smallClass b i)).card:ℝ)/(n:ℝ)^2 -
      pairRate (virtualState b K) i i| ≤ ((K:ℝ)+1/2)/(n:ℝ)) := by
  let u : OfferSample (CompleteEdge n) := fun _ => (1,0)
  have hcount (E : Finset (CompleteEdge n)) : unseenCount 0 E u = E.card := by
    simp [unseenCount,unseenIndicator,u]
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have H := virtual_normalized_eligible_rates (K:=K) b hn u
    (t:=0) (h:=0) (Δ:=0) (by simp) (by norm_num) (by intro U V; simp [hcount])
  rcases H with ⟨hc,hg,hd⟩
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      (by simpa [normalizedUnseen,hcount] using hc i j hij) (abs_nonneg _)))
  · intro i
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      (by simpa [normalizedUnseen,hcount] using hg i) (abs_nonneg _)))
  · intro i
    have he : ((n:ℝ)*((K:ℝ)+1/2))/(n:ℝ)^2 = ((K:ℝ)+1/2)/(n:ℝ) := by
      field_simp
    have H : |((eligibleWithin b (smallClass b i)).card:ℝ)/(n:ℝ)^2 -
        pairRate (virtualState b K) i i| ≤ ((n:ℝ)*((K:ℝ)+1/2))/(n:ℝ)^2 := by
      simpa [normalizedUnseen,hcount] using hd i
    rwa [he] at H

theorem actual_poisson_pair_rectangle_mass {n : ℕ} (hn : 0<n) {h M t s a b : ℝ}
    (ht : 0≤t) (hs : s≤h) (hts : t≤s) (ha : 0≤a) (hb : b≤M) (hab : a≤b)
    (U : Finset (CompleteEdge n)) :
    cheapPoissonIntensity n h M ((↑U : Set (CompleteEdge n)) ×ˢ
      ((Ioc t s) ×ˢ (Ioc (a/n) (b/n)))) =
      ENNReal.ofReal ((U.card:ℝ)*(s-t)*(b-a)/n) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have h1 : Ioc t s ⊆ Ioc 0 h := fun _ hz => ⟨ht.trans_lt hz.1,hz.2.trans hs⟩
  have h2 : Ioc (a/n) (b/n) ⊆ Ioc 0 (M/n) := fun _ hz =>
    ⟨(div_nonneg ha hn'.le).trans_lt hz.1,hz.2.trans (div_le_div_of_nonneg_right hb hn'.le)⟩
  rw [cheapPoissonIntensity,Measure.prod_prod,Measure.prod_prod,
    Measure.restrict_apply measurableSet_Ioc,Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr h1,Set.inter_eq_left.mpr h2,Real.volume_Ioc,Real.volume_Ioc,
    Measure.count_apply_finset]
  have hv : b/(n:ℝ)-a/n=(b-a)/n := by ring
  rw [hv,show (U.card:ℝ)*(s-t)*(b-a)/n = (U.card:ℝ)*(s-t)*((b-a)/n) by ring,
    ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hts)),
    ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp only [ENNReal.ofReal_natCast,mul_assoc]

#print axioms physical_poisson_normalized_pair_rates
#print axioms actual_poisson_pair_rectangle_mass
end AABFluid
