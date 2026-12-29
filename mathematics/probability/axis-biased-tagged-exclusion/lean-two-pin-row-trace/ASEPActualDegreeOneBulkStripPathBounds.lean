import ASEPActualDegreeOneBulkStripEnergyMarks
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualStripFiniteSquarePath (I:Finset ℕ) (a b c:ℕ→ℂ):
    (∑i∈I,‖a i-c i‖^2)≤2*((∑i∈I,‖a i-b i‖^2)+(∑i∈I,‖b i-c i‖^2)):=by
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h:=norm_add_le (a i-b i) (b i-c i)
  rw [show a i-b i+(b i-c i)=a i-c i by ring] at h
  have hh:‖a i-c i‖^2≤(‖a i-b i‖+‖b i-c i‖)^2:=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  nlinarith [sq_nonneg (‖a i-b i‖-‖b i-c i‖)]

theorem actualStripSingletonGradientReal (I:Finset ℕ) (u:JointOrbitSeq) (a b:ℕ→Site)
    (hi:Set.InjOn a I) (hn:∀i∈I,neighbor (a i) (b i))
    (hE:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤):
    (∑i∈I,‖u (actualPalmSiteIndex (a i))-u (actualPalmSiteIndex (b i))‖^2)≤
    (complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal:=by
  have h:=ENNReal.toReal_mono hE (actualFiniteSingletonGradientEnergy I u a b hi hn)
  simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _=>sq_nonneg _))] using h

theorem actualStripPinnedGradientReal (I:Finset ℕ) (g:Finset Site→ℂ) (a b c:ℕ→Site)
    (hi:Set.InjOn b I) (hn:∀i∈I,neighbor (b i) (c i))
    (hab:∀i∈I,a i≠b i) (hac:∀i∈I,a i≠c i) (hE:complexExchangeEnergy 2 g≠⊤):
    (∑i∈I,‖g {a i,b i}-g {a i,c i}‖^2)≤(complexExchangeEnergy 2 g).toReal:=by
  have h:=ENNReal.toReal_mono hE (actualFinitePinnedGradientEnergy I g a b c hi hn hab hac)
  simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _=>sq_nonneg _))] using h

#print axioms actualStripFiniteSquarePath
#print axioms actualStripSingletonGradientReal
#print axioms actualStripPinnedGradientReal
end
end ASEPTwoPin
