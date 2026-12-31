import OseenActualTimeJet
import OseenActualStabilityAlgebra
noncomputable section
namespace OseenStability

theorem jet_dot {f g:ℝ→V} {a b c d e z:V}
    (hf:∀ i,JetAtZero (fun t=>f t i) (a i) (b i) (c i))
    (hg:∀ i,JetAtZero (fun t=>g t i) (d i) (e i) (z i)) :
    JetAtZero (fun t=>dot (f t) (g t)) (dot a d) (dot b d+dot a e)
      (dot c d+2*dot b e+dot a z) := by
  have hh:=(((hf 0).mul (hg 0)).add ((hf 1).mul (hg 1))).add ((hf 2).mul (hg 2))
  convert hh using 1 <;> simp [dot] <;> ring

theorem jet_cross {f g:ℝ→V} {a b c d e z:V}
    (hf:∀ i,JetAtZero (fun t=>f t i) (a i) (b i) (c i))
    (hg:∀ i,JetAtZero (fun t=>g t i) (d i) (e i) (z i)) (i:Fin 3) :
    JetAtZero (fun t=>cross (f t) (g t) i) (cross a d i)
      (cross b d i+cross a e i) (cross c d i+2*cross b e i+cross a z i) := by
  fin_cases i
  · convert ((hf 1).mul (hg 2)).sub ((hf 2).mul (hg 1)) using 1 <;> simp [cross] <;> ring
  · convert ((hf 2).mul (hg 0)).sub ((hf 0).mul (hg 2)) using 1 <;> simp [cross] <;> ring
  · convert ((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0)) using 1 <;> simp [cross] <;> ring

theorem jet_trace {f:ℝ→M} {a b c:M}
    (hf:∀ i j,JetAtZero (fun t=>f t i j) (a i j) (b i j) (c i j)) :
    JetAtZero (fun t=>tr (f t)) (tr a) (tr b) (tr c) := by
  exact ((hf 0 0).add (hf 1 1)).add (hf 2 2)

theorem jet_curl {f:ℝ→M} {a b c:M}
    (hf:∀ i j,JetAtZero (fun t=>f t i j) (a i j) (b i j) (c i j)) (i:Fin 3) :
    JetAtZero (fun t=>curl (f t) i) (curl a i) (curl b i) (curl c i) := by
  fin_cases i
  · exact (hf 2 1).sub (hf 1 2)
  · exact (hf 0 2).sub (hf 2 0)
  · exact (hf 1 0).sub (hf 0 1)

theorem jet_dot_zero {f:ℝ→V} {b c:V}
    (hf:∀ i,JetAtZero (fun t=>f t i) 0 (b i) (c i)) :
    JetAtZero (fun t=>dot (f t) (f t)) 0 0 (2*dot b b) := by
  have hh:=jet_dot (a:=0) (d:=0) hf hf
  simpa [dot] using hh

#print axioms jet_dot
#print axioms jet_cross
end OseenStability
