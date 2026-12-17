import Mathlib.Algebra.MvPolynomial.Eval
import LeadingExtraction
import SupportingQuartic
import Mathlib.Order.Filter.Finite
import CompactMomentHull
import MomentSwitch
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Pi
import QuarticReduction
import SphereAffineCoordinates
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import MomentTensorMap
import BlochGroupedLift
import GroupedReconstruction
import AntiDiagonalSupport
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Complex.Module
import FourthPowerOperator
import Mathlib.Analysis.Matrix.Order
import GroupedAtoms
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Fin.Embedding




























namespace ChenDokovic
open scoped BigOperators

noncomputable def sphereSample (i : Fin 25) : ℝ × ℝ × ℝ :=
  ![(-1, -1, -1),
    (-1, -1, 1),
    (-1, 1, -1),
    (-1, 1, 1),
    (1, -1, -1),
    (1, -1, 1),
    (1, 1, -1),
    (1, 1, 1),
    (1/3, 1/3, 5/3),
    (1/3, 5/3, 1/3),
    (5/3, 1/3, 1/3),
    (-7/5, -1/5, 1),
    (-7/5, 1, -1/5),
    (1/5, 1, 7/5),
    (1/5, 7/5, 1),
    (-1/5, -7/5, 1),
    (-1/5, 1, -7/5),
    (7/5, 1, 1/5),
    (7/5, 1/5, 1),
    (1, -7/5, -1/5),
    (1, 1/5, 7/5),
    (1, -1/5, -7/5),
    (1, 7/5, 1/5),
    (-5/3, -1/3, -1/3),
    (-1/3, 1/3, 5/3)] i

noncomputable def sampleEval (C : Fin 8 → ℝ) (L M : Fin 7 → ℝ) (a b c : ℝ) (i : Fin 25) : ℝ :=
  let (x,y,z) := sphereSample i
  cubicEval C x y z + q x*lowEval L x y z + q y*lowEval M x y z +
    a*(q x)^2+b*q x*q y+c*(q y)^2

theorem sample_on_sphere (i : Fin 25) :
    (sphereSample i).1^2+(sphereSample i).2.1^2+(sphereSample i).2.2^2=3 := by
  fin_cases i <;> norm_num [sphereSample]

set_option maxHeartbeats 5000000 in
theorem sample_coordinates_unique
    (C : Fin 8 → ℝ) (L M : Fin 7 → ℝ) (a b c : ℝ)
    (h : ∀ i : Fin 25, sampleEval C L M a b c i = 0) :
    C=0 ∧ L=0 ∧ M=0 ∧ a=0 ∧ b=0 ∧ c=0 := by
  have h00 := h (0 : Fin 25)
  change cubicEval C (-1) (-1) (-1) + q (-1)*lowEval L (-1) (-1) (-1) + q (-1)*lowEval M (-1) (-1) (-1) + a*(q (-1))^2+b*q (-1)*q (-1)+c*(q (-1))^2 = 0 at h00
  have h01 := h (1 : Fin 25)
  change cubicEval C (-1) (-1) (1) + q (-1)*lowEval L (-1) (-1) (1) + q (-1)*lowEval M (-1) (-1) (1) + a*(q (-1))^2+b*q (-1)*q (-1)+c*(q (-1))^2 = 0 at h01
  have h02 := h (2 : Fin 25)
  change cubicEval C (-1) (1) (-1) + q (-1)*lowEval L (-1) (1) (-1) + q (1)*lowEval M (-1) (1) (-1) + a*(q (-1))^2+b*q (-1)*q (1)+c*(q (1))^2 = 0 at h02
  have h03 := h (3 : Fin 25)
  change cubicEval C (-1) (1) (1) + q (-1)*lowEval L (-1) (1) (1) + q (1)*lowEval M (-1) (1) (1) + a*(q (-1))^2+b*q (-1)*q (1)+c*(q (1))^2 = 0 at h03
  have h04 := h (4 : Fin 25)
  change cubicEval C (1) (-1) (-1) + q (1)*lowEval L (1) (-1) (-1) + q (-1)*lowEval M (1) (-1) (-1) + a*(q (1))^2+b*q (1)*q (-1)+c*(q (-1))^2 = 0 at h04
  have h05 := h (5 : Fin 25)
  change cubicEval C (1) (-1) (1) + q (1)*lowEval L (1) (-1) (1) + q (-1)*lowEval M (1) (-1) (1) + a*(q (1))^2+b*q (1)*q (-1)+c*(q (-1))^2 = 0 at h05
  have h06 := h (6 : Fin 25)
  change cubicEval C (1) (1) (-1) + q (1)*lowEval L (1) (1) (-1) + q (1)*lowEval M (1) (1) (-1) + a*(q (1))^2+b*q (1)*q (1)+c*(q (1))^2 = 0 at h06
  have h07 := h (7 : Fin 25)
  change cubicEval C (1) (1) (1) + q (1)*lowEval L (1) (1) (1) + q (1)*lowEval M (1) (1) (1) + a*(q (1))^2+b*q (1)*q (1)+c*(q (1))^2 = 0 at h07
  have h08 := h (8 : Fin 25)
  change cubicEval C (1/3) (1/3) (5/3) + q (1/3)*lowEval L (1/3) (1/3) (5/3) + q (1/3)*lowEval M (1/3) (1/3) (5/3) + a*(q (1/3))^2+b*q (1/3)*q (1/3)+c*(q (1/3))^2 = 0 at h08
  have h09 := h (9 : Fin 25)
  change cubicEval C (1/3) (5/3) (1/3) + q (1/3)*lowEval L (1/3) (5/3) (1/3) + q (5/3)*lowEval M (1/3) (5/3) (1/3) + a*(q (1/3))^2+b*q (1/3)*q (5/3)+c*(q (5/3))^2 = 0 at h09
  have h10 := h (10 : Fin 25)
  change cubicEval C (5/3) (1/3) (1/3) + q (5/3)*lowEval L (5/3) (1/3) (1/3) + q (1/3)*lowEval M (5/3) (1/3) (1/3) + a*(q (5/3))^2+b*q (5/3)*q (1/3)+c*(q (1/3))^2 = 0 at h10
  have h11 := h (11 : Fin 25)
  change cubicEval C (-7/5) (-1/5) (1) + q (-7/5)*lowEval L (-7/5) (-1/5) (1) + q (-1/5)*lowEval M (-7/5) (-1/5) (1) + a*(q (-7/5))^2+b*q (-7/5)*q (-1/5)+c*(q (-1/5))^2 = 0 at h11
  have h12 := h (12 : Fin 25)
  change cubicEval C (-7/5) (1) (-1/5) + q (-7/5)*lowEval L (-7/5) (1) (-1/5) + q (1)*lowEval M (-7/5) (1) (-1/5) + a*(q (-7/5))^2+b*q (-7/5)*q (1)+c*(q (1))^2 = 0 at h12
  have h13 := h (13 : Fin 25)
  change cubicEval C (1/5) (1) (7/5) + q (1/5)*lowEval L (1/5) (1) (7/5) + q (1)*lowEval M (1/5) (1) (7/5) + a*(q (1/5))^2+b*q (1/5)*q (1)+c*(q (1))^2 = 0 at h13
  have h14 := h (14 : Fin 25)
  change cubicEval C (1/5) (7/5) (1) + q (1/5)*lowEval L (1/5) (7/5) (1) + q (7/5)*lowEval M (1/5) (7/5) (1) + a*(q (1/5))^2+b*q (1/5)*q (7/5)+c*(q (7/5))^2 = 0 at h14
  have h15 := h (15 : Fin 25)
  change cubicEval C (-1/5) (-7/5) (1) + q (-1/5)*lowEval L (-1/5) (-7/5) (1) + q (-7/5)*lowEval M (-1/5) (-7/5) (1) + a*(q (-1/5))^2+b*q (-1/5)*q (-7/5)+c*(q (-7/5))^2 = 0 at h15
  have h16 := h (16 : Fin 25)
  change cubicEval C (-1/5) (1) (-7/5) + q (-1/5)*lowEval L (-1/5) (1) (-7/5) + q (1)*lowEval M (-1/5) (1) (-7/5) + a*(q (-1/5))^2+b*q (-1/5)*q (1)+c*(q (1))^2 = 0 at h16
  have h17 := h (17 : Fin 25)
  change cubicEval C (7/5) (1) (1/5) + q (7/5)*lowEval L (7/5) (1) (1/5) + q (1)*lowEval M (7/5) (1) (1/5) + a*(q (7/5))^2+b*q (7/5)*q (1)+c*(q (1))^2 = 0 at h17
  have h18 := h (18 : Fin 25)
  change cubicEval C (7/5) (1/5) (1) + q (7/5)*lowEval L (7/5) (1/5) (1) + q (1/5)*lowEval M (7/5) (1/5) (1) + a*(q (7/5))^2+b*q (7/5)*q (1/5)+c*(q (1/5))^2 = 0 at h18
  have h19 := h (19 : Fin 25)
  change cubicEval C (1) (-7/5) (-1/5) + q (1)*lowEval L (1) (-7/5) (-1/5) + q (-7/5)*lowEval M (1) (-7/5) (-1/5) + a*(q (1))^2+b*q (1)*q (-7/5)+c*(q (-7/5))^2 = 0 at h19
  have h20 := h (20 : Fin 25)
  change cubicEval C (1) (1/5) (7/5) + q (1)*lowEval L (1) (1/5) (7/5) + q (1/5)*lowEval M (1) (1/5) (7/5) + a*(q (1))^2+b*q (1)*q (1/5)+c*(q (1/5))^2 = 0 at h20
  have h21 := h (21 : Fin 25)
  change cubicEval C (1) (-1/5) (-7/5) + q (1)*lowEval L (1) (-1/5) (-7/5) + q (-1/5)*lowEval M (1) (-1/5) (-7/5) + a*(q (1))^2+b*q (1)*q (-1/5)+c*(q (-1/5))^2 = 0 at h21
  have h22 := h (22 : Fin 25)
  change cubicEval C (1) (7/5) (1/5) + q (1)*lowEval L (1) (7/5) (1/5) + q (7/5)*lowEval M (1) (7/5) (1/5) + a*(q (1))^2+b*q (1)*q (7/5)+c*(q (7/5))^2 = 0 at h22
  have h23 := h (23 : Fin 25)
  change cubicEval C (-5/3) (-1/3) (-1/3) + q (-5/3)*lowEval L (-5/3) (-1/3) (-1/3) + q (-1/3)*lowEval M (-5/3) (-1/3) (-1/3) + a*(q (-5/3))^2+b*q (-5/3)*q (-1/3)+c*(q (-1/3))^2 = 0 at h23
  have h24 := h (24 : Fin 25)
  change cubicEval C (-1/3) (1/3) (5/3) + q (-1/3)*lowEval L (-1/3) (1/3) (5/3) + q (1/3)*lowEval M (-1/3) (1/3) (5/3) + a*(q (-1/3))^2+b*q (-1/3)*q (1/3)+c*(q (1/3))^2 = 0 at h24
  norm_num [cubicEval, lowEval, multi8, multi7, q] at h00 h01 h02 h03 h04 h05 h06 h07 h08 h09 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  have z00 : C 0 = 0 := by linear_combination (1/8) * h00 + (1/8) * h01 + (1/8) * h02 + (1/8) * h03 + (1/8) * h04 + (1/8) * h05 + (1/8) * h06 + (1/8) * h07
  have z01 : C 1 = 0 := by linear_combination (-1/8) * h00 + (-1/8) * h01 + (-1/8) * h02 + (-1/8) * h03 + (1/8) * h04 + (1/8) * h05 + (1/8) * h06 + (1/8) * h07
  have z02 : C 2 = 0 := by linear_combination (-1/8) * h00 + (-1/8) * h01 + (1/8) * h02 + (1/8) * h03 + (-1/8) * h04 + (-1/8) * h05 + (1/8) * h06 + (1/8) * h07
  have z03 : C 3 = 0 := by linear_combination (-1/8) * h00 + (1/8) * h01 + (-1/8) * h02 + (1/8) * h03 + (-1/8) * h04 + (1/8) * h05 + (-1/8) * h06 + (1/8) * h07
  have z04 : C 4 = 0 := by linear_combination (1/8) * h00 + (1/8) * h01 + (-1/8) * h02 + (-1/8) * h03 + (-1/8) * h04 + (-1/8) * h05 + (1/8) * h06 + (1/8) * h07
  have z05 : C 5 = 0 := by linear_combination (1/8) * h00 + (-1/8) * h01 + (1/8) * h02 + (-1/8) * h03 + (-1/8) * h04 + (1/8) * h05 + (-1/8) * h06 + (1/8) * h07
  have z06 : C 6 = 0 := by linear_combination (1/8) * h00 + (-1/8) * h01 + (-1/8) * h02 + (1/8) * h03 + (1/8) * h04 + (-1/8) * h05 + (-1/8) * h06 + (1/8) * h07
  have z07 : C 7 = 0 := by linear_combination (-1/8) * h00 + (1/8) * h01 + (1/8) * h02 + (-1/8) * h03 + (1/8) * h04 + (-1/8) * h05 + (-1/8) * h06 + (1/8) * h07
  have z08 : L 0 = 0 := by linear_combination (-4221/39184) * h00 + (17087/22041) * h01 + (-21973/14694) * h02 + (-47441/39184) * h03 + (-33593/88164) * h04 + (-3213/39184) * h05 + (-32443/39184) * h06 + (-6825/9796) * h07 + (-868563/78368) * h08 + (23247/39184) * h09 + (240327/78368) * h10 + (-4579625/4231872) * h11 + (1518875/1057968) * h12 + (858875/235104) * h13 + (-2717125/1410624) * h14 + (-2249875/4231872) * h15 + (1931375/2115936) * h16 + (-125/1488) * h17 + (-157375/17856) * h18 + (1887625/4231872) * h19 + (17183875/1410624) * h20 + (248375/4231872) * h21 + (475375/1410624) * h22 + (2835/9796) * h23 + (567/124) * h24
  have z09 : L 1 = 0 := by linear_combination (143261/1567360) * h00 + (-75971/176328) * h01 + (352051/176328) * h02 + (277539/156736) * h03 + (51353/587760) * h04 + (89889/783680) * h05 + (1401513/1567360) * h06 + (2249467/1763280) * h07 + (18380277/1567360) * h08 + (-1115343/1567360) * h09 + (-674811/313472) * h10 + (467975/528984) * h11 + (-1917925/1057968) * h12 + (-2852375/705312) * h13 + (1117375/705312) * h14 + (4104875/16927488) * h15 + (-22281125/16927488) * h16 + (-70225/71424) * h17 + (598775/71424) * h18 + (-3079175/16927488) * h19 + (-23716175/1880832) * h20 + (-181775/8463744) * h21 + (362225/940416) * h22 + (-43011/195920) * h23 + (-2457/496) * h24
  have z10 : L 2 = 0 := by linear_combination (18291/156736) * h00 + (-142373/176328) * h01 + (285649/176328) * h02 + (420135/313472) * h03 + (134141/352656) * h04 + (13923/156736) * h05 + (272193/313472) * h06 + (29575/39184) * h07 + (1848825/156736) * h08 + (-100737/156736) * h09 + (-487647/156736) * h10 + (822625/705312) * h11 + (-7313125/5642496) * h12 + (-23249125/5642496) * h13 + (44000/22041) * h14 + (1539875/2821248) * h15 + (-2347375/1880832) * h16 + (18125/71424) * h17 + (326125/35712) * h18 + (-639125/1410624) * h19 + (-18029125/1410624) * h20 + (-54125/940416) * h21 + (-774875/2821248) * h22 + (-12285/39184) * h23 + (-2457/496) * h24
  have z11 : L 3 = 0 := by linear_combination (89899/1567360) * h00 + (-707/4898) * h01 + (12073/176328) * h02 + (71307/313472) * h03 + (-11081/195920) * h04 + (-1149/783680) * h05 + (-60399/783680) * h06 + (-552967/1763280) * h07 + (4097223/1567360) * h08 + (-168777/1567360) * h09 + (-350433/313472) * h10 + (1851575/4231872) * h11 + (-2537825/16927488) * h12 + (-1841875/5642496) * h13 + (107375/470208) * h14 + (1092625/16927488) * h15 + (304375/8463744) * h16 + (15175/35712) * h17 + (65575/23808) * h18 + (-117325/16927488) * h19 + (-5980325/1880832) * h20 + (953525/8463744) * h21 + (-2975/940416) * h22 + (-35289/195920) * h23 + (-675/496) * h24
  have z12 : L 4 = 0 := by linear_combination (-143261/1567360) * h00 + (75971/176328) * h01 + (-16157/9796) * h02 + (-493853/313472) * h03 + (-51353/587760) * h04 + (-89889/783680) * h05 + (-853819/783680) * h06 + (-2861717/1763280) * h07 + (-18380277/1567360) * h08 + (1115343/1567360) * h09 + (674811/313472) * h10 + (-467975/528984) * h11 + (24258175/16927488) * h12 + (7708375/1880832) * h13 + (-1117375/705312) * h14 + (-4104875/16927488) * h15 + (10681375/8463744) * h16 + (16225/11904) * h17 + (-598775/71424) * h18 + (3079175/16927488) * h19 + (23716175/1880832) * h20 + (181775/8463744) * h21 + (-362225/940416) * h22 + (43011/195920) * h23 + (2457/496) * h24
  have z13 : L 5 = 0 := by linear_combination (-5025/156736) * h00 + (20275/176328) * h01 + (-78475/176328) * h02 + (-145025/313472) * h03 + (275/117552) * h04 + (-3825/156736) * h05 + (-45175/313472) * h06 + (-8125/39184) * h07 + (-398925/156736) * h08 + (27675/156736) * h09 + (24975/156736) * h10 + (-1271875/4231872) * h11 + (7305625/16927488) * h12 + (4166875/5642496) * h13 + (-353125/1410624) * h14 + (-428125/8463744) * h15 + (4525625/16927488) * h16 + (23125/71424) * h17 + (-40625/35712) * h18 + (53125/2115936) * h19 + (503125/235104) * h20 + (-34375/8463744) * h21 + (-209375/940416) * h22 + (3375/39184) * h23 + (675/496) * h24
  have z14 : L 6 = 0 := by linear_combination (-89899/1567360) * h00 + (707/4898) * h01 + (-36649/88164) * h02 + (-5041/156736) * h03 + (11081/195920) * h04 + (1149/783680) * h05 + (-185327/1567360) * h06 + (1165217/1763280) * h07 + (-4097223/1567360) * h08 + (168777/1567360) * h09 + (350433/313472) * h10 + (-1851575/4231872) * h11 + (432025/2115936) * h12 + (-37625/705312) * h13 + (-107375/470208) * h14 + (-1092625/16927488) * h15 + (5819875/16927488) * h16 + (-34225/71424) * h17 + (-65575/23808) * h18 + (117325/16927488) * h19 + (5980325/1880832) * h20 + (-953525/8463744) * h21 + (2975/940416) * h22 + (35289/195920) * h23 + (675/496) * h24
  have z15 : M 0 = 0 := by linear_combination (-2877/97960) * h00 + (48601/44082) * h01 + (-151585/44082) * h02 + (-7329/2449) * h03 + (-21847/73470) * h04 + (-42577/195920) * h05 + (-334877/195920) * h06 + (-317807/146940) * h07 + (-8537481/391840) * h08 + (613089/391840) * h09 + (91287/19592) * h10 + (-7864225/4231872) * h11 + (13446025/4231872) * h12 + (10883875/1410624) * h13 + (-4856875/1410624) * h14 + (-2395625/4231872) * h15 + (9829625/4231872) * h16 + (25675/17856) * h17 + (-286075/17856) * h18 + (157775/264492) * h19 + (5460325/235104) * h20 + (-188525/1057968) * h21 + (-109175/235104) * h22 + (10773/48980) * h23 + (567/62) * h24
  have z16 : M 1 = 0 := by linear_combination (12467/391840) * h00 + (-102445/88164) * h01 + (325577/88164) * h02 + (31759/9796) * h03 + (284011/881640) * h04 + (413899/1567360) * h05 + (2857369/1567360) * h06 + (4131491/1763280) * h07 + (2291571/97960) * h08 + (-290763/195920) * h09 + (-395577/78368) * h10 + (8392025/4231872) * h11 + (-14438975/4231872) * h12 + (-11204125/1410624) * h13 + (4674875/1410624) * h14 + (1284875/2115936) * h15 + (-5311625/2115936) * h16 + (-3275/2232) * h17 + (77075/4464) * h18 + (-6551275/16927488) * h19 + (-142886825/5642496) * h20 + (-1120025/16927488) * h21 + (3756925/5642496) * h22 + (-46683/195920) * h23 + (-2457/248) * h24
  have z17 : M 2 = 0 := by linear_combination (106711/1567360) * h00 + (-46573/88164) * h01 + (372401/176328) * h02 + (157007/78368) * h03 + (77207/146940) * h04 + (354689/783680) * h05 + (1812613/1567360) * h06 + (1006289/587760) * h07 + (23373927/1567360) * h08 + (-387693/1567360) * h09 + (-1059561/313472) * h10 + (18958325/16927488) * h11 + (-32668175/16927488) * h12 + (-28125125/5642496) * h13 + (9518375/5642496) * h14 + (1051375/4231872) * h15 + (-832625/528984) * h16 + (-1475/4464) * h17 + (194225/17856) * h18 + (-2657575/4231872) * h19 + (-7600825/470208) * h20 + (-1910675/16927488) * h21 + (-302225/626944) * h22 + (-38961/195920) * h23 + (-783/124) * h24
  have z18 : M 3 = 0 := by linear_combination (-43143/1567360) * h00 + (-29323/58776) * h01 + (188789/88164) * h02 + (166865/78368) * h03 + (-50603/440820) * h04 + (272371/1567360) * h05 + (687803/783680) * h06 + (2247649/1763280) * h07 + (22274109/1567360) * h08 + (-1487511/1567360) * h09 + (-957447/313472) * h10 + (17251775/16927488) * h11 + (-34374725/16927488) * h12 + (-26164375/5642496) * h13 + (3826375/1880832) * h14 + (23875/66123) * h15 + (-6184375/4231872) * h16 + (-14425/17856) * h17 + (15475/1488) * h18 + (-2978725/16927488) * h19 + (-85956175/5642496) * h20 + (1435225/4231872) * h21 + (633425/1410624) * h22 + (-20547/195920) * h23 + (-783/124) * h24
  have z19 : M 4 = 0 := by linear_combination (-106711/1567360) * h00 + (46573/88164) * h01 + (-372401/176328) * h02 + (-157007/78368) * h03 + (-157117/881640) * h04 + (-403253/1567360) * h05 + (-1059369/783680) * h06 + (-3631117/1763280) * h07 + (-23373927/1567360) * h08 + (387693/1567360) * h09 + (1059561/313472) * h10 + (-18958325/16927488) * h11 + (32668175/16927488) * h12 + (28125125/5642496) * h13 + (-9518375/5642496) * h14 + (-1051375/4231872) * h15 + (832625/528984) * h16 + (1475/4464) * h17 + (-194225/17856) * h18 + (4201675/16927488) * h19 + (91516025/5642496) * h20 + (248075/4231872) * h21 + (1215725/1410624) * h22 + (38961/195920) * h23 + (783/124) * h24
  have z20 : M 5 = 0 := by linear_combination (43143/1567360) * h00 + (29323/58776) * h01 + (-188789/88164) * h02 + (-166865/78368) * h03 + (-204919/881640) * h04 + (16877/783680) * h05 + (-1681731/1567360) * h06 + (-181711/195920) * h07 + (-22274109/1567360) * h08 + (1487511/1567360) * h09 + (957447/313472) * h10 + (-17251775/16927488) * h11 + (34374725/16927488) * h12 + (26164375/5642496) * h13 + (-3826375/1880832) * h14 + (-23875/66123) * h15 + (6184375/4231872) * h16 + (14425/17856) * h17 + (-15475/1488) * h18 + (974275/4231872) * h19 + (20953325/1410624) * h20 + (687725/16927488) * h21 + (-2839825/5642496) * h22 + (20547/195920) * h23 + (783/124) * h24
  have z21 : M 6 = 0 := by linear_combination (-685/78368) * h00 + (18725/88164) * h01 + (-26675/29388) * h02 + (-8725/9796) * h03 + (-15605/176328) * h04 + (-52345/313472) * h05 + (-127395/313472) * h06 + (-227005/352656) * h07 + (-449145/78368) * h08 + (-22545/78368) * h09 + (108675/78368) * h10 + (-235625/528984) * h11 + (1773125/2115936) * h12 + (190625/235104) * h13 + (40625/88164) * h14 + (-621875/4231872) * h15 + (2834375/4231872) * h16 + (625/5952) * h17 + (-79375/17856) * h18 + (3078125/16927488) * h19 + (37034375/5642496) * h20 + (-970625/16927488) * h21 + (1188125/5642496) * h22 + (2565/39184) * h23 + (675/248) * h24
  have z22 : a = 0 := by linear_combination (-25/72) * h02 + (-25/128) * h03 + (-25/128) * h06 + (-25/72) * h07 + (625/2304) * h12 + (625/2304) * h13 + (625/2304) * h16 + (625/2304) * h17
  have z23 : b = 0 := by linear_combination (25/72) * h01 + (-25/72) * h02 + (-25/72) * h04 + (-25/64) * h06 + (-25/72) * h07 + (-625/2304) * h11 + (625/2304) * h12 + (625/2304) * h13 + (-625/2304) * h14 + (-625/2304) * h15 + (625/2304) * h16 + (625/2304) * h17 + (-625/2304) * h18 + (625/2304) * h19 + (625/2304) * h20 + (625/2304) * h21 + (625/2304) * h22
  have z24 : c = 0 := by linear_combination (-25/72) * h04 + (-25/128) * h05 + (-25/128) * h06 + (-25/72) * h07 + (625/2304) * h19 + (625/2304) * h20 + (625/2304) * h21 + (625/2304) * h22
  refine ⟨?_, ?_, ?_, z22, z23, z24⟩
  · funext i
    fin_cases i <;> assumption
  · funext i
    fin_cases i <;> assumption
  · funext i
    fin_cases i <;> assumption


theorem sample_positive_sum_coordinates_unique
    (C : Fin 8 → ℝ) (L M : Fin 7 → ℝ) (a b c : ℝ)
    (hp : ∀ i : Fin 25, 0 ≤ sampleEval C L M a b c i)
    (hz : (∑ i : Fin 25, sampleEval C L M a b c i) = 0) :
    C=0 ∧ L=0 ∧ M=0 ∧ a=0 ∧ b=0 ∧ c=0 := by
  apply sample_coordinates_unique
  intro i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp j)).mp hz i (Finset.mem_univ i)

#print axioms sample_coordinates_unique
#print axioms sample_positive_sum_coordinates_unique

/-- The concrete 25-point positive mixer strictly separates every nonzero
restricted quartic which is nonnegative on the sample, with equal weights. -/
theorem sample_mixer_strict_of_nonzero
    (C : Fin 8 → ℝ) (L M : Fin 7 → ℝ) (a b c : ℝ)
    (hp : ∀ i : Fin 25, 0 ≤ sampleEval C L M a b c i)
    (hne : ¬ (C=0 ∧ L=0 ∧ M=0 ∧ a=0 ∧ b=0 ∧ c=0)) :
    0 < (∑ i : Fin 25, sampleEval C L M a b c i) / 25 := by
  apply div_pos _ (by norm_num)
  have hnonneg : 0 ≤ ∑ i : Fin 25, sampleEval C L M a b c i :=
    Finset.sum_nonneg (fun i _ => hp i)
  exact lt_of_le_of_ne hnonneg (fun h => hne
    (sample_positive_sum_coordinates_unique C L M a b c hp h.symm))

#print axioms sample_mixer_strict_of_nonzero

/-- The explicit finite mixer is strictly interior against every reduced
quartic test nonnegative and nonzero on the physical sphere. -/
theorem sample_mixer_strict_reduced
    (F : ℝ → ℝ → ℝ → ℝ) (hF : IsReduced F)
    (hp : ∀ x y z : ℝ, x^2+y^2+z^2=3 → 0 ≤ F x y z)
    (hnz : ∃ x y z : ℝ, x^2+y^2+z^2=3 ∧ F x y z ≠ 0) :
    0 < (∑ i : Fin 25, F (sphereSample i).1 (sphereSample i).2.1 (sphereSample i).2.2) / 25 := by
  obtain ⟨C,L,M,a,b,c,hrep⟩ := hF
  have he (i : Fin 25) :
      F (sphereSample i).1 (sphereSample i).2.1 (sphereSample i).2.2 =
        sampleEval C L M a b c i := by
    have hi := hrep _ _ _ (sample_on_sphere i)
    cases h : sphereSample i with
    | mk x yz =>
      cases yz with
      | mk y z =>
        simpa [sampleEval, h] using hi
  simp only [he]
  apply sample_mixer_strict_of_nonzero
  · intro i
    rw [← he i]
    exact hp _ _ _ (sample_on_sphere i)
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨x,y,z,hxyz,hne⟩ := hnz
    apply hne
    simpa [cubicEval,lowEval,multi7,multi8] using hrep x y z hxyz

#print axioms sample_mixer_strict_reduced
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators
abbrev Moment24 := Fin 24 → ℝ

/-- The constant coefficient is omitted because these are normalized moments. -/
def atomMoment24 (x y z : ℝ) : Moment24 :=
  ![x,y,z,x*y,x*z,y*z,x*y*z,
     q x, q x*x, q x*y, q x*z, q x*x*y, q x*x*z, q x*y*z,
     q y, q y*x, q y*y, q y*z, q y*x*y, q y*x*z, q y*y*z,
     (q x)^2,q x*q y,(q y)^2]

noncomputable def momentMixer24 : Moment24 :=
  fun k => (∑ i : Fin 25, atomMoment24 (sphereSample i).1
    (sphereSample i).2.1 (sphereSample i).2.2 k) / 25

def coeffC (b : ℝ) (f : Moment24) : Fin 8 → ℝ :=
  ![b, -f 0, -f 1, -f 2, -f 3, -f 4, -f 5, -f 6]
def coeffL (f : Moment24) : Fin 7 → ℝ :=
  ![-f 7, -f 8, -f 9, -f 10, -f 11, -f 12, -f 13]
def coeffM (f : Moment24) : Fin 7 → ℝ :=
  ![-f 14, -f 15, -f 16, -f 17, -f 18, -f 19, -f 20]

set_option maxHeartbeats 8000000 in
theorem score24_reduced (b : ℝ) (f : Moment24) (x y z : ℝ) :
    b - (∑ k : Fin 24, f k * atomMoment24 x y z k) =
      cubicEval (coeffC b f) x y z + q x * lowEval (coeffL f) x y z +
      q y * lowEval (coeffM f) x y z - f 21 * (q x)^2 -
      f 22 * q x * q y - f 23 * (q y)^2 := by
  simp [Fin.sum_univ_succ,atomMoment24,coeffC,coeffL,coeffM,
    cubicEval,lowEval,multi8,multi7]
  ring

/-- Finite affine tests cannot vanish on all normalized moment atoms unless
both their affine constant and their covector vanish. -/
theorem nonzero_affine_score24_on_sphere (b : ℝ) (f : Moment24)
    (hne : b ≠ 0 ∨ f ≠ 0) :
    ∃ x y z : ℝ, x^2+y^2+z^2=3 ∧
      b-(∑ k : Fin 24, f k * atomMoment24 x y z k) ≠ 0 := by
  by_contra h
  push_neg at h
  have hz (i : Fin 25) :
      sampleEval (coeffC b f) (coeffL f) (coeffM f) (-f 21) (-f 22) (-f 23) i = 0 := by
    let p := sphereSample i
    have hp := h p.1 p.2.1 p.2.2 (sample_on_sphere i)
    rw [score24_reduced] at hp
    change cubicEval (coeffC b f) p.1 p.2.1 p.2.2 +
      q p.1 * lowEval (coeffL f) p.1 p.2.1 p.2.2 +
      q p.2.1 * lowEval (coeffM f) p.1 p.2.1 p.2.2 -
      f 21 * (q p.1)^2 - f 22*q p.1*q p.2.1 - f 23*(q p.2.1)^2 = 0 at hp
    change cubicEval (coeffC b f) p.1 p.2.1 p.2.2 +
      q p.1 * lowEval (coeffL f) p.1 p.2.1 p.2.2 +
      q p.2.1 * lowEval (coeffM f) p.1 p.2.1 p.2.2 +
      (-f 21) * (q p.1)^2 + (-f 22)*q p.1*q p.2.1 + (-f 23)*(q p.2.1)^2 = 0
    linear_combination hp
  obtain ⟨hC,hL,hM,h21,h22,h23⟩ := sample_coordinates_unique _ _ _ _ _ _ hz
  have hC' := fun k : Fin 8 => congrFun hC k
  have hL' := fun k : Fin 7 => congrFun hL k
  have hM' := fun k : Fin 7 => congrFun hM k
  have hb : b = 0 := by simpa [coeffC] using hC' 0
  have hf : f = 0 := by
    funext k
    fin_cases k
    all_goals first
      | exact neg_eq_zero.mp h21
      | exact neg_eq_zero.mp h22
      | exact neg_eq_zero.mp h23
      | first
        | simpa [coeffC] using hC' 1
        | simpa [coeffC] using hC' 2
        | simpa [coeffC] using hC' 3
        | simpa [coeffC] using hC' 4
        | simpa [coeffC] using hC' 5
        | simpa [coeffC] using hC' 6
        | simpa [coeffC] using hC' 7
        | simpa [coeffL] using hL' 0
        | simpa [coeffL] using hL' 1
        | simpa [coeffL] using hL' 2
        | simpa [coeffL] using hL' 3
        | simpa [coeffL] using hL' 4
        | simpa [coeffL] using hL' 5
        | simpa [coeffL] using hL' 6
        | simpa [coeffM] using hM' 0
        | simpa [coeffM] using hM' 1
        | simpa [coeffM] using hM' 2
        | simpa [coeffM] using hM' 3
        | simpa [coeffM] using hM' 4
        | simpa [coeffM] using hM' 5
        | simpa [coeffM] using hM' 6
  rcases hne with hne|hne
  · exact hne hb
  · exact hne hf

set_option maxHeartbeats 8000000 in
/-- This is the strict affine-test hypothesis for the actual normalized
24-coordinate moment hull, not an assumed interior mixer. -/
theorem momentMixer24_strict (b : ℝ) (f : Moment24)
    (hne : b ≠ 0 ∨ f ≠ 0)
    (hn : ∀ x y z : ℝ, x^2+y^2+z^2=3 →
       0 ≤ b-(∑ k : Fin 24, f k * atomMoment24 x y z k)) :
    0 < b-(∑ k : Fin 24, f k * momentMixer24 k) := by
  let F := fun x y z : ℝ => b-(∑ k : Fin 24, f k * atomMoment24 x y z k)
  have hF : IsReduced F := by
    refine ⟨coeffC b f, coeffL f, coeffM f, -f 21, -f 22, -f 23, ?_⟩
    intro x y z _
    dsimp [F]
    rw [score24_reduced]
    ring
  have hp := sample_mixer_strict_reduced F hF hn (nonzero_affine_score24_on_sphere b f hne)
  change 0 < (∑ i : Fin 25, (b -
    ∑ k : Fin 24, f k * atomMoment24 (sphereSample i).1
      (sphereSample i).2.1 (sphereSample i).2.2 k)) / 25 at hp
  rw [Finset.sum_sub_distrib] at hp
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hp
  convert hp using 1
  unfold momentMixer24
  simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  have hswap :
      (∑ i : Fin 25, ∑ k : Fin 24, f k * atomMoment24 (sphereSample i).1
        (sphereSample i).2.1 (sphereSample i).2.2 k) =
      ∑ k : Fin 24, f k * (∑ i : Fin 25, atomMoment24 (sphereSample i).1
        (sphereSample i).2.1 (sphereSample i).2.2 k) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  rw [hswap]
  ring

#print axioms momentMixer24_strict

theorem momentFunctional24_as_sum (L : Moment24 →L[ℝ] ℝ) (v : Moment24) :
    L v = ∑ i : Fin 24, L ((Pi.single i 1 : Moment24)) * v i := by
  have hsum : (∑ i : Fin 24, v i • (Pi.single i 1 : Moment24)) = v := by
    have hsingle (i : Fin 24) : v i • (Pi.single i 1 : Moment24) = (Pi.single i (v i) : Moment24) := by
      ext j
      by_cases h : j=i
      · subst j
        simp
      · simp [h]
    simp_rw [hsingle]
    ext i
    simp
  calc
    L v = L (∑ i : Fin 24, v i • (Pi.single i 1 : Moment24)) := by rw [hsum]
    _ = _ := by simp [map_sum, mul_comm]

#print axioms momentFunctional24_as_sum
theorem momentMixer24_strict_continuous (b : ℝ) (L : Moment24 →L[ℝ] ℝ)
    (hne : (b,L) ≠ (0 : ℝ × (Moment24 →L[ℝ] ℝ)))
    (hn : ∀ x y z : ℝ, x^2+y^2+z^2=3 → 0 ≤ b - L (atomMoment24 x y z)) :
    0 < b-L momentMixer24 := by
  let f : Moment24 := fun i => L (Pi.single i 1)
  have hneq : b ≠ 0 ∨ f ≠ 0 := by
    by_contra! hnz
    have hL : L = 0 := by
      ext v
      rw [momentFunctional24_as_sum]
      change (∑ i : Fin 24, f i * v i) = 0
      simp [hnz.2]
    exact hne (Prod.ext hnz.1 hL)
  rw [momentFunctional24_as_sum]
  apply momentMixer24_strict b f hneq
  intro x y z hs
  rw [← momentFunctional24_as_sum]
  exact hn x y z hs

#print axioms momentMixer24_strict_continuous

end ChenDokovic

namespace ChenDokovic
open scoped BigOperators

noncomputable def directionMoment24 (t s : ℝ) : Moment24 :=
  fun i => if i=6 then (-t+s)/2 else if i=21 then 1 else if i=22 then t else
    if i=23 then t^2 else 0

/-- The four exposed-jet coordinates are realized by a single actual
mass-zero vector in the normalized affine moment coordinates. -/
theorem directionMoment24_exact (B : ℝ) (L : Moment24 →L[ℝ] ℝ)
    (a b c d t s : ℝ)
    (hF : ∀ x y z : ℝ, x^2+y^2+z^2=3 →
      B - L (atomMoment24 x y z) = a*(q x)^2+b*q x*q y+c*(q y)^2+d*H x y z) :
    -L (directionMoment24 t s) = a+b*t+c*t^2+d*(-t+s) := by
  let f : Moment24 := fun i => L (Pi.single i 1)
  let v : ReducedSphereCoefficients :=
    ⟨coeffC B f, coeffL f, coeffM f, -f 21, -f 22, -f 23⟩
  let u : ReducedSphereCoefficients :=
    ⟨fun _ => 2*d, ![0,-d,0,d,-d,0,d], ![0,0,-d,d,-d,d,0], a,b,c⟩
  have hh : v = u := by
    apply sphereEval_coefficients_injective
    intro x y z hs
    have h := hF x y z hs
    rw [momentFunctional24_as_sum] at h
    change B-(∑ k : Fin 24, f k*atomMoment24 x y z k) = _ at h
    rw [score24_reduced, H_reduced _ _ _ hs] at h
    simp only [sphereEval,v,u,cubicEval,lowEval,multi8,multi7]
    simp only [cubicEval,lowEval,multi8,multi7] at h
    simp
    linear_combination h
  have h6 : f 6 = -2*d := by
    have h := congrArg (fun w : ReducedSphereCoefficients => w.C 7) hh
    simp [v,u,coeffC] at h
    linarith
  have h21 : f 21 = -a := by
    have h := congrArg ReducedSphereCoefficients.a hh
    simp [v,u] at h
    linarith
  have h22 : f 22 = -b := by
    have h := congrArg ReducedSphereCoefficients.b hh
    simp [v,u] at h
    linarith
  have h23 : f 23 = -c := by
    have h := congrArg ReducedSphereCoefficients.c hh
    simp [v,u] at h
    linarith
  rw [momentFunctional24_as_sum]
  change -(∑ k : Fin 24, f k * directionMoment24 t s k) = _
  simp [Fin.sum_univ_succ,directionMoment24,h6,h21,h22,h23]
  ring

#print axioms directionMoment24_exact
end ChenDokovic

namespace ChenDokovic
open Filter
open scoped Topology

private noncomputable def liftCoord (s a w : ℝ) : ℝ :=
  s * Real.sqrt (1 + w*a)

private theorem liftCont (s a : ℝ) : Continuous (liftCoord s a) :=
  continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_const.add (continuous_id.mul continuous_const)))

private theorem liftRate (s a : ℝ) : HasDerivAt (liftCoord s a) (s*(a/2)) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 1
  have hh := h.sqrt (by norm_num : (1 : ℝ)+id 0*a ≠ 0)
  simpa [liftCoord] using hh.const_mul s

private theorem lift_zero (s a : ℝ) : liftCoord s a 0 = s := by simp [liftCoord]

private theorem localRad (a : ℝ) : ∀ᶠ w : ℝ in 𝓝 0, 0 ≤ 1+w*a := by
  have h : Continuous (fun w : ℝ => 1+w*a) :=
    continuous_const.add (continuous_id.mul continuous_const)
  exact (continuousAt_const.eventually_lt (h.continuousAt (x := (0 : ℝ)))
    (by norm_num : (0 : ℝ) < 1+0*a)).mono fun _ h => h.le

private theorem liftSq (s a w : ℝ) (hs : s^2 = 1) (hr : 0 ≤ 1+w*a) :
    (liftCoord s a w)^2 = 1+w*a := by
  rw [liftCoord,mul_pow,hs,Real.sq_sqrt hr,one_mul]

private theorem Hderiv {x y z : ℝ → ℝ} {a b c : ℝ}
    (hx : HasDerivAt x a 0) (hy : HasDerivAt y b 0) (hz : HasDerivAt z c 0) :
    HasDerivAt (fun w => H (x w) (y w) (z w))
      (Hlinear (x 0) (y 0) (z 0) a b c) 0 := by
  have hd := (((hx.const_add 1).mul (hy.const_add 1)).mul (hz.const_add 1)).mul
    (((hx.add hy).add hz).sub_const 1)
  convert hd using 1 <;> simp only [H,Hlinear,Pi.mul_apply,Pi.add_apply] <;> ring

private theorem low_cont {x y z : ℝ → ℝ} (L : Fin 7 → ℝ)
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun w => lowEval L (x w) (y w) (z w)) := by
  unfold lowEval multi7
  fun_prop

/-- Both vanishing first-order coefficients are consequences, not hypotheses:
at an actual atom, a nonnegative sphere quartic with value zero has a local
minimum along each of the two sphere coordinates. -/
theorem actual_doubleZero_span
    (F : ℝ → ℝ → ℝ → ℝ) (hred : IsReduced F)
    (hn : ∀ x y z, x^2+y^2+z^2=3 → 0 ≤ F x y z)
    (hF : ∀ i, cornerValue F i = 0) :
    ∃ a b c d : ℝ, 0 ≤ d ∧
      ∀ x y z, x^2+y^2+z^2=3 →
        F x y z = a*(q x)^2+b*q x*q y+c*(q y)^2+d*H x y z := by
  let d := F 1 1 1 / 16
  obtain ⟨C,L,M,a,b,c,hr⟩ := reduced_subtract_H hred d
  have hC : ∀ i, cornerValue (cubicEval C) i = 0 := by
    intro i
    have hp : (cubeVertex i).1^2 = 1 ∧ (cubeVertex i).2.1^2 = 1 ∧
        (cubeVertex i).2.2^2 = 1 := by
      fin_cases i <;> norm_num [cubeVertex]
    have h := hr (cubeVertex i).1 (cubeVertex i).2.1 (cubeVertex i).2.2
      (by rw [hp.1,hp.2.1,hp.2.2]; norm_num)
    have hf := hF i
    have hH := (H_at_corners i 0 0 0).1
    unfold cornerValue at hf hH ⊢
    simpa [q,hp.1,hp.2.1,hf,hH] using h.symm
  have hlast : cubicEval C 1 1 1 = 0 := by
    have h := hr 1 1 1 (by norm_num)
    dsimp only at h
    rw [H_at_omitted] at h
    norm_num [q,d] at h
    linarith
  have hc := cubicEval_zero C hC hlast
  have hdirections (i : Fin 7) (u v : ℝ) :
      u*cornerValue (lowEval L) i + v*cornerValue (lowEval M) i = 0 := by
    let x := liftCoord (cubeVertex i).1 u
    let y := liftCoord (cubeVertex i).2.1 v
    let z := liftCoord (cubeVertex i).2.2 (-u-v)
    have hp : (cubeVertex i).1^2 = 1 ∧ (cubeVertex i).2.1^2 = 1 ∧
        (cubeVertex i).2.2^2 = 1 := by
      fin_cases i <;> norm_num [cubeVertex]
    have hx0 : x 0 = (cubeVertex i).1 := lift_zero _ _
    have hy0 : y 0 = (cubeVertex i).2.1 := lift_zero _ _
    have hz0 : z 0 = (cubeVertex i).2.2 := lift_zero _ _
    have hlocal : ∀ᶠ w : ℝ in 𝓝 0,
        (x w)^2+(y w)^2+(z w)^2=3 ∧ q (x w)=w*u ∧ q (y w)=w*v := by
      filter_upwards [localRad u,localRad v,localRad (-u-v)] with w hu hv hz
      have xx : (x w)^2 = 1+w*u := liftSq _ _ _ hp.1 hu
      have yy : (y w)^2 = 1+w*v := liftSq _ _ _ hp.2.1 hv
      have zz : (z w)^2 = 1+w*(-u-v) := liftSq _ _ _ hp.2.2 hz
      exact ⟨by rw [xx,yy,zz]; ring, by unfold q; linarith, by unfold q; linarith⟩
    have hH := Hderiv (liftRate (cubeVertex i).1 u) (liftRate (cubeVertex i).2.1 v)
                           (liftRate (cubeVertex i).2.2 (-u-v))
    change HasDerivAt (fun w => H (x w) (y w) (z w))
      (Hlinear (x 0) (y 0) (z 0) _ _ _) 0 at hH
    rw [hx0,hy0,hz0,(H_at_corners i _ _ _).2] at hH
    let T := fun w => u * lowEval L (x w) (y w) (z w) +
      v * lowEval M (x w) (y w) (z w) + w*(a*u^2+b*u*v+c*v^2)
    have hT : Continuous T :=
      ((continuous_const.mul (low_cont L (liftCont _ _) (liftCont _ _) (liftCont _ _))).add
      (continuous_const.mul (low_cont M (liftCont _ _) (liftCont _ _) (liftCont _ _)))).add
        (continuous_id.mul continuous_const)
    have hmul : HasDerivAt (fun w => w*T w) (T 0) 0 := by
      apply hasDerivAt_iff_tendsto_slope_zero.mpr
      apply (hT.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds |>.congr'
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hn : w ≠ 0 := by simpa using hw
      simp only [zero_add,zero_mul,sub_zero,smul_eq_mul]
      rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]
    have hder : HasDerivAt (fun w => F (x w) (y w) (z w)) (T 0) 0 := by
      have haux := hmul.add (hH.const_mul d)
      have haux' : HasDerivAt (fun w => w*T w + d*H (x w) (y w) (z w)) (T 0) 0 := by
        simpa only [mul_zero,add_zero] using haux
      apply haux'.congr_of_eventuallyEq
      filter_upwards [hlocal] with w hw
      have hh := hr (x w) (y w) (z w) hw.1
      dsimp only at hh
      rw [hc (x w) (y w) (z w),hw.2.1,hw.2.2] at hh
      dsimp [T]
      linear_combination hh
    have hmin : IsLocalMin (fun w => F (x w) (y w) (z w)) 0 := by
      show ∀ᶠ w : ℝ in 𝓝 0, F (x 0) (y 0) (z 0) ≤ F (x w) (y w) (z w)
      rw [hx0,hy0,hz0]
      have hfi := hF i
      unfold cornerValue at hfi
      rw [hfi]
      filter_upwards [hlocal] with w hw using hn (x w) (y w) (z w) hw.1
    have hzT : T 0 = 0 := hder.deriv.symm.trans hmin.deriv_eq_zero
    simpa [T,cornerValue,hx0,hy0,hz0] using hzT
  have hL : ∀ i, cornerValue (lowEval L) i = 0 := by
    intro i
    simpa using hdirections i 1 0
  have hM : ∀ i, cornerValue (lowEval M) i = 0 := by
    intro i
    simpa using hdirections i 0 1
  exact ⟨a,b,c,d,div_nonneg (hn 1 1 1 (by norm_num)) (by norm_num),
    doubleZero_span_from_reduced F C L M a b c d rfl (by simpa using hr) hF hL hM⟩

#print axioms actual_doubleZero_span
end ChenDokovic

namespace ChenDokovic
open Filter
open scoped Topology

noncomputable def rr (c w : ℝ) := Real.sqrt (1+w*c)
noncomputable def kk (c w : ℝ) := -c/(1+rr c w)

private theorem rr_cont (c : ℝ) : Continuous (rr c) :=
  Real.continuous_sqrt.comp (continuous_const.add (continuous_id.mul continuous_const))

private theorem kk_cont (c : ℝ) : Continuous (kk c) := by
  apply continuous_const.div (continuous_const.add (rr_cont c))
  intro w
  have := Real.sqrt_nonneg (1+w*c)
  unfold rr
  linarith

private theorem one_sub_rr (c w : ℝ) (h : 0 ≤ 1+w*c) :
    1-rr c w = w*kk c w := by
  have hs : rr c w^2 = 1+w*c := Real.sq_sqrt h
  have hp : 0 < 1+rr c w := by unfold rr; linarith [Real.sqrt_nonneg (1+w*c)]
  unfold kk
  field_simp [hp.ne']
  nlinarith

noncomputable def chartOne (t w : ℝ) :=
  kk 1 w * kk t w * (1+rr (-1-t) w) *
    (-rr 1 w-rr t w+rr (-1-t) w-1)

noncomputable def chartTwo (t w : ℝ) :=
  (1+rr 1 w) * kk t w * kk (-1-t) w *
    (rr 1 w-rr t w-rr (-1-t) w-1)

theorem chartOne_extension (t : ℝ) : Continuous (chartOne t) ∧ chartOne t 0 = -t := by
  constructor
  · unfold chartOne
    exact (((kk_cont 1).mul (kk_cont t)).mul
      (continuous_const.add (rr_cont (-1-t)))).mul
        ((((rr_cont 1).neg.sub (rr_cont t)).add (rr_cont (-1-t))).sub continuous_const)
  · simp [chartOne,kk,rr]
    ring

theorem chartTwo_extension (t : ℝ) :
    Continuous (chartTwo t) ∧ chartTwo t 0 = t*(1+t) := by
  constructor
  · unfold chartTwo
    exact (((continuous_const.add (rr_cont 1)).mul (kk_cont t)).mul
      (kk_cont (-1-t))).mul
        ((((rr_cont 1).sub (rr_cont t)).sub (rr_cont (-1-t))).sub continuous_const)
  · simp [chartTwo,kk,rr]
    ring

theorem H_two_charts (t w : ℝ)
    (h1 : 0 ≤ 1+w*1) (h2 : 0 ≤ 1+w*t) (h3 : 0 ≤ 1+w*(-1-t)) :
    H (-rr 1 w) (-rr t w) (rr (-1-t) w) = w^2*chartOne t w ∧
    H (rr 1 w) (-rr t w) (-rr (-1-t) w) = w^2*chartTwo t w := by
  unfold H chartOne chartTwo
  simp only [← sub_eq_add_neg]
  rw [one_sub_rr 1 w h1,one_sub_rr t w h2,one_sub_rr (-1-t) w h3]
  constructor <;> ring

#print axioms chartOne_extension
#print axioms chartTwo_extension
#print axioms H_two_charts
end ChenDokovic

namespace ChenDokovic
open Filter
open scoped Topology

private theorem nonnegative_limit_two_sided {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ᶠ x : ℝ in 𝓝 0, x ≠ 0 → 0 ≤ f x) : 0 ≤ f 0 := by
  by_contra! h
  have hneg : ∀ᶠ x : ℝ in 𝓝 0, f x < 0 :=
    hf.continuousAt.eventually_lt continuousAt_const h
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (hn.and hneg)
  have hd : dist (r/2) 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith)]
    linarith
  have hx := hh hd
  exact (not_lt_of_ge (hx.1 (by linarith))) hx.2

private theorem small_radicand (c : ℝ) :
    ∀ᶠ w : ℝ in 𝓝 0, 0 ≤ 1+w*c := by
  have hc : Continuous (fun w : ℝ => 1+w*c) :=
    continuous_const.add (continuous_id.mul continuous_const)
  exact (continuousAt_const.eventually_lt (hc.continuousAt (x := (0 : ℝ)))
    (by norm_num : (0 : ℝ) < 1+0*c)).mono fun _ h => h.le

/-- Nonnegativity of the exact exposed polynomial on the sphere implies
both of the touching inequalities used in Lemma 2. -/
theorem touching_chart_bounds (a b c d t : ℝ)
    (hf : ∀ x y z : ℝ, x^2+y^2+z^2=3 →
      0 ≤ a*(q x)^2+b*(q x)*(q y)+c*(q y)^2+d*H x y z) :
    0 ≤ a+b*t+c*t^2+d*(-t) ∧
    0 ≤ a+b*t+c*t^2+d*(t*(1+t)) := by
  let B := a+b*t+c*t^2
  have hf1 : Continuous (fun w => B+d*chartOne t w) :=
    continuous_const.add (continuous_const.mul (chartOne_extension t).1)
  have hf2 : Continuous (fun w => B+d*chartTwo t w) :=
    continuous_const.add (continuous_const.mul (chartTwo_extension t).1)
  have hall :
      ∀ᶠ w : ℝ in 𝓝 0, w ≠ 0 →
        0 ≤ B+d*chartOne t w ∧ 0 ≤ B+d*chartTwo t w := by
    filter_upwards [small_radicand 1,small_radicand t,small_radicand (-1-t)] with w h1 h2 h3 hw
    have hs1 : rr 1 w ^ 2 = 1+w*1 := Real.sq_sqrt h1
    have hs2 : rr t w ^ 2 = 1+w*t := Real.sq_sqrt h2
    have hs3 : rr (-1-t) w ^ 2 = 1+w*(-1-t) := Real.sq_sqrt h3
    have hch := H_two_charts t w h1 h2 h3
    have hx := hf (-rr 1 w) (-rr t w) (rr (-1-t) w) (by
      rw [neg_sq,neg_sq,hs1,hs2,hs3]; ring)
    have hy := hf (rr 1 w) (-rr t w) (-rr (-1-t) w) (by
      rw [neg_sq,neg_sq,hs1,hs2,hs3]; ring)
    rw [hch.1] at hx
    rw [hch.2] at hy
    unfold q at hx hy
    rw [neg_sq,neg_sq,hs1,hs2] at hx
    rw [neg_sq,hs1,hs2] at hy
    have hp1 : 0 ≤ w^2*(B+d*chartOne t w) := by convert hx using 1 <;> dsimp [B] <;> ring
    have hp2 : 0 ≤ w^2*(B+d*chartTwo t w) := by convert hy using 1 <;> dsimp [B] <;> ring
    exact ⟨(mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero hw)).mp hp1,
      (mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero hw)).mp hp2⟩
  have h1 := nonnegative_limit_two_sided hf1 (hall.mono fun _ hw h => (hw h).1)
  have h2 := nonnegative_limit_two_sided hf2 (hall.mono fun _ hw h => (hw h).2)
  rw [(chartOne_extension t).2] at h1
  rw [(chartTwo_extension t).2] at h2
  exact ⟨h1,h2⟩

#print axioms touching_chart_bounds
end ChenDokovic

-- PRIVATE WORKING ATTEMPT, not a verified module. Replay by concatenating with
-- ActualMomentDirection24.lean and DoubleZeroCharts.lean (imports first),
-- and importing TouchingCharts and MomentSwitch. No claim of compiling.
namespace ChenDokovic
open scoped BigOperators

noncomputable def baseMoment24 : Moment24 :=
  (1/7 : ℝ) • ∑ i : Fin 7, atomMoment24 (cubeVertex i).1 (cubeVertex i).2.1 (cubeVertex i).2.2

theorem baseMoment24_affine_score (B : ℝ) (L : Moment24 →L[ℝ] ℝ) :
    B-L baseMoment24 =
      (∑ i : Fin 7, (B-L (atomMoment24 (cubeVertex i).1
         (cubeVertex i).2.1 (cubeVertex i).2.2))) / 7 := by
  rw [Finset.sum_sub_distrib]
  simp [baseMoment24, map_sum]
  ring

theorem affineMoment24_reduced (B : ℝ) (L : Moment24 →L[ℝ] ℝ) :
    IsReduced (fun x y z => B-L (atomMoment24 x y z)) := by
  let f : Moment24 := fun i => L (Pi.single i 1)
  refine ⟨coeffC B f, coeffL f, coeffM f, -f 21, -f 22, -f 23, ?_⟩
  intro x y z _
  dsimp only
  rw [momentFunctional24_as_sum,score24_reduced]
  ring

/-- Verify the supporting direction on every actually exposed nonnegative
test of the normalized moment hull; the double-zero and chart premises are
deduced from nonnegativity, not supplied as extra assumptions. -/
theorem exposedMoment24_direction_nonnegative
    (B : ℝ) (L : Moment24 →L[ℝ] ℝ) (t s : ℝ)
    (hn : ∀ x y z : ℝ, x^2+y^2+z^2=3 → 0 ≤ B-L (atomMoment24 x y z))
    (hzero : B-L baseMoment24 = 0)
    (hside : 0 ≤ s ∨ (-1<t ∧ t<0 ∧ t*(1+t) ≤ -t+s)) :
    0 ≤ -L (directionMoment24 t s) := by
  let F := fun x y z : ℝ => B-L (atomMoment24 x y z)
  have hFpos (i : Fin 7) : 0 ≤ cornerValue F i := by
    apply hn
    fin_cases i <;> norm_num [cubeVertex]
  have hsum : (∑ i : Fin 7, cornerValue F i) = 0 := by
    rw [baseMoment24_affine_score] at hzero
    change (∑ i : Fin 7, cornerValue F i) / 7 = 0 at hzero
    exact (div_eq_zero_iff.mp hzero).resolve_right (by norm_num)
  have hFzero (i : Fin 7) : cornerValue F i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hFpos i)).mp hsum i (Finset.mem_univ i)
  obtain ⟨a,b,c,d,hd,hspan⟩ := actual_doubleZero_span F (affineMoment24_reduced B L) hn hFzero
  rw [directionMoment24_exact B L a b c d t s hspan]
  obtain ⟨hl,hr⟩ := touching_chart_bounds a b c d t (by
    intro x y z hs
    rw [← hspan x y z hs]
    exact hn _ _ _ hs)
  exact exposed_nonneg_direction a b c d t s hd hl hr hside

#print axioms exposedMoment24_direction_nonnegative
end ChenDokovic


namespace ChenDokovic
open Filter Set
open scoped Topology

/-- In affine coordinates (constant then linear part), an interior mixer
strictly positive on all nonzero nonnegative tests and a direction
nonnegative on the exposed cone give actual convex-hull membership for
small positive eta. Neither tangent-cone membership nor closure is used. -/
theorem exact_positive_moment_membership
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ProperSpace (ℝ × (E →L[ℝ] ℝ))]
    {s : Set E} (hs : IsCompact s) (A J D : E)
    (hA : ∀ (b : ℝ) (f : E →L[ℝ] ℝ), (∀ y ∈ s, 0≤b-f y) → 0≤b-f A)
    (hJ : ∀ (b : ℝ) (f : E →L[ℝ] ℝ), (b,f) ≠ (0 : ℝ × (E →L[ℝ] ℝ)) →
      (∀ y ∈ s, 0≤b-f y) → 0<b-f J)
    (hD : ∀ (b : ℝ) (f : E →L[ℝ] ℝ), (∀ y ∈ s, 0≤b-f y) → b-f A=0 → 0≤ -f D)
    (eps : ℝ) (he : 0<eps) :
    ∀ᶠ eta : ℝ in 𝓝 0, 0<eta → A+eta • (D+eps • (J-A)) ∈ convexHull ℝ s := by
  let T := ℝ × (E →L[ℝ] ℝ)
  let score := fun (x : E) (q : T) => q.1-q.2 x
  have hscore (x : E) : Continuous (score x) :=
    continuous_fst.sub ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp continuous_snd)
  let tests : Set T := {q | ∀ y ∈ s, 0 ≤ score y q}
  have hclosed : IsClosed tests := by
    have heq : tests = ⋂ (y : s), {q | 0≤score y.1 q} := by
      ext q
      simp [tests]
    rw [heq]
    exact isClosed_iInter fun y => isClosed_le continuous_const (hscore y.1)
  let K := Metric.sphere (0 : T) 1 ∩ tests
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right hclosed
  have hnon : ∀ q ∈ K, q ≠ 0 := by
    intro q hq hz
    have hh : dist q 0 = (1 : ℝ) := hq.1
    simp [hz] at hh
  have hdc : Continuous (fun q : T => -q.2 D) :=
    ((ContinuousLinearMap.apply ℝ ℝ D).continuous.comp continuous_snd).neg
  have hh := passes_compact_tests_after_mixing hK (score A) (score J) (fun q => -q.2 D)
    (hscore A) (hscore J) hdc
    (fun q hq => hA q.1 q.2 hq.2)
    (fun q hq => hJ q.1 q.2 (hnon q hq) hq.2)
    (fun q hq h0 => hD q.1 q.2 hq.2 h0) eps he
  filter_upwards [hh] with eta hEta hpos
  apply (convexHull_iff_affine_tests hs _).mpr
  intro L b hTest
  let q : T := (b,L)
  by_cases hq0 : q=0
  · have hb : b=0 := congrArg Prod.fst hq0
    have hL : L=0 := congrArg Prod.snd hq0
    simp [hb,hL]
  have hnorm : 0<‖q‖ := norm_pos_iff.mpr hq0
  let c : ℝ := ‖q‖⁻¹
  have hc : 0<c := inv_pos.mpr hnorm
  have hmem : c • q ∈ K := by
    constructor
    · change dist (c • q) 0 = 1
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
      exact inv_mul_cancel₀ hnorm.ne'
    · intro y hy
      change 0≤c*b-(c • L) y
      rw [ContinuousLinearMap.smul_apply,smul_eq_mul,← mul_sub]
      exact mul_nonneg hc.le (hTest y hy)
  have hp := hEta hpos _ hmem
  change 0≤c*b-(c • L) A+eta*(-(c • L) D+eps*((c*b-(c • L) J)-(c*b-(c • L) A))) at hp
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul] at hp
  simp only [map_add,ContinuousLinearMap.map_smul,map_sub,smul_eq_mul]
  apply (mul_nonneg_iff_of_pos_left hc).mp
  convert hp using 1 <;> ring

#print axioms exact_positive_moment_membership
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Topology

def normalizedSphere24 : Set (ℝ × ℝ × ℝ) :=
  {v | v.1^2+v.2.1^2+v.2.2^2=3}

def actualAtoms24 : Set Moment24 :=
  (fun v : ℝ × ℝ × ℝ => atomMoment24 v.1 v.2.1 v.2.2) '' normalizedSphere24

theorem actualAtoms24_test (B : ℝ) (L : Moment24 →L[ℝ] ℝ) :
    (∀ m ∈ actualAtoms24, 0 ≤ B-L m) ↔
    ∀ x y z, x^2+y^2+z^2=3 → 0 ≤ B-L (atomMoment24 x y z) := by
  constructor
  · intro h x y z hv
    exact h _ ⟨(x,y,z),hv,rfl⟩
  · intro h m hm
    rcases hm with ⟨⟨x,y,z⟩,hv,rfl⟩
    exact h x y z hv

theorem baseMoment24_passes_tests (B : ℝ) (L : Moment24 →L[ℝ] ℝ)
    (h : ∀ m ∈ actualAtoms24, 0 ≤ B-L m) :
    0 ≤ B-L baseMoment24 := by
  rw [baseMoment24_affine_score]
  exact div_nonneg (Finset.sum_nonneg fun i _ =>
    (actualAtoms24_test B L).mp h _ _ _ (by fin_cases i <;> norm_num [cubeVertex]))
    (by norm_num)

end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Topology

theorem normalizedSphere24_isCompact : IsCompact normalizedSphere24 := by
  have hclosed : IsClosed normalizedSphere24 := by
    exact isClosed_eq (by fun_prop) continuous_const
  have hbox : IsCompact (Set.Icc (-2 : ℝ) 2 ×ˢ
      (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  apply hbox.of_isClosed_subset hclosed
  rintro ⟨x,y,z⟩ (hs : x^2+y^2+z^2=3)
  exact ⟨⟨by nlinarith [sq_nonneg y, sq_nonneg z], by nlinarith [sq_nonneg y, sq_nonneg z]⟩,
    ⟨by nlinarith [sq_nonneg x, sq_nonneg z], by nlinarith [sq_nonneg x, sq_nonneg z]⟩,
    ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩⟩

theorem actualAtoms24_isCompact : IsCompact actualAtoms24 := by
  apply normalizedSphere24_isCompact.image
  apply continuous_pi
  intro i
  fin_cases i <;> simp [atomMoment24,q] <;> fun_prop

/-- Concrete membership in the actual normalized moment hull. It does not
assume either mixer positivity or exposed-direction positivity. -/
theorem exact_actual_positive_moment (t s eps : ℝ) (he : 0 < eps)
    (hside : 0 ≤ s ∨ (-1<t ∧ t<0 ∧ t*(1+t) ≤ -t+s)) :
    ∀ᶠ eta : ℝ in 𝓝 0, 0 < eta →
      baseMoment24 + eta • (directionMoment24 t s +
        eps • (momentMixer24-baseMoment24)) ∈ convexHull ℝ actualAtoms24 := by
  apply exact_positive_moment_membership actualAtoms24_isCompact baseMoment24
    momentMixer24 (directionMoment24 t s) _ _ _ eps he
  · exact baseMoment24_passes_tests
  · intro B L hne hh
    exact momentMixer24_strict_continuous B L hne ((actualAtoms24_test B L).mp hh)
  · intro B L hh hz
    exact exposedMoment24_direction_nonnegative B L t s ((actualAtoms24_test B L).mp hh) hz hside

#print axioms exact_actual_positive_moment
end ChenDokovic

namespace ChenDokovic
open Polynomial Filter
open scoped Topology

private theorem choosePositive {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 0, p x) :
    ∃ x, 0 < x ∧ p x := by
  obtain ⟨a, ha, ht⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨a/2, by linarith, ht ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
  linarith

private theorem signEquiv {a b : ℝ} (h : 0 < a*b) : 0 ≤ a ↔ 0 ≤ b := by
  rcases mul_pos_iff.mp h with h | h
  · simp [h.1.le,h.2.le]
  · simp [not_le.mpr h.1,not_le.mpr h.2]

/-- A finite list cannot have the local real-polynomial membership switch
appearing in §4. The only geometric inputs are the ordered membership laws. -/
theorem noFiniteListWithOrderedSwitch {ι : Type*} [Finite ι]
    (P : ι → EtaPoly) (hP : ∀ i, P i ≠ 0)
    (inside : ℝ → ℝ → ℝ → ℝ → Prop)
    (hlist : ∀ t : ℝ,
      ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 →
        ∀ᶠ e in 𝓝 (0 : ℝ), 0 < e →
          ∀ᶠ n in 𝓝 (0 : ℝ), 0 < n →
            (inside t s e n ↔ ∀ i, 0 ≤ evalEta t s e n (P i)))
    (hleft : ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
      ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 →
        ∀ᶠ e in 𝓝 (0 : ℝ), 0 < e →
          ∀ᶠ n in 𝓝 (0 : ℝ), 0 < n → inside t s e n)
    (hright : ∀ t ∈ Set.Ioo (1 : ℝ) 2,
      ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 →
        ∀ᶠ e in 𝓝 (0 : ℝ), 0 < e →
          ∀ᶠ n in 𝓝 (0 : ℝ), 0 < n → (inside t s e n ↔ 0 < s)) :
    False := by
  classical
  choose c A hA hsign using fun i => orderedThreeSign (P i) (hP i)
  have chooseSide (t : ℝ) (ht : ∀ i, (A i).eval t ≠ 0)
      (v : ℝ) (hv : v ≠ 0) (K : Prop)
      (hK : ∀ᶠ s : ℝ in 𝓝 0, 0 < v*s →
        ∀ᶠ e : ℝ in 𝓝 0, 0 < e →
          ∀ᶠ n : ℝ in 𝓝 0, 0 < n → (inside t s e n ↔ K)) :
      K ↔ ∀ i, 0 ≤ (v ^ c i) * (A i).eval t := by
    have hAll := eventually_all.mpr (fun i => hsign i t (ht i))
    have htAll : ∀ᶠ s : ℝ in 𝓝 0, s ≠ 0 →
        ∀ᶠ e : ℝ in 𝓝 0, 0 < e →
          ∀ᶠ n : ℝ in 𝓝 0, 0 < n →
            ∀ i, 0 < evalEta t s e n (P i) * (s ^ c i * (A i).eval t) := by
      filter_upwards [hAll] with s h hs
      filter_upwards [eventually_all.mpr (fun i => h i hs)] with e h he
      filter_upwards [eventually_all.mpr (fun i => h i he)] with n h hn
      exact fun i => h i hn
    have htriple := hK.and (htAll.and (hlist t))
    have hc : Tendsto (fun x : ℝ => v*x) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun x : ℝ => v*x) := continuous_const.mul continuous_id
      simpa only [ContinuousAt, mul_zero] using hcont.continuousAt (x := (0 : ℝ))
    obtain ⟨x,hx,hactual,hsigns,hlocal⟩ := choosePositive (hc.eventually htriple)
    have hne : v*x ≠ 0 := mul_ne_zero hv hx.ne'
    have hvx : 0 < v*(v*x) := by
      rw [← mul_assoc, ← pow_two]
      exact mul_pos (sq_pos_of_ne_zero hv) hx
    obtain ⟨e,he,hactual,hsigns,hlocal⟩ := choosePositive ((hactual hvx).and ((hsigns hne).and (hlocal hne)))
    obtain ⟨n,hn,hactual,hsigns,hlocal⟩ := choosePositive ((hactual he).and ((hsigns he).and (hlocal he)))
    rw [← hactual hn,hlocal hn]
    apply forall_congr'
    intro i
    rw [signEquiv (hsigns hn i),mul_pow]
    have hp : 0 < x^c i := pow_pos hx _
    rw [show v^c i*x^c i*(A i).eval t = x^c i * (v^c i*(A i).eval t) by ring,
      mul_nonneg_iff_of_pos_left hp]
  apply finite_parity_obstruction A hA c
  · intro t ht hroot i
    have sides (v : ℝ) (hv : v ≠ 0) : ∀ i, 0 ≤ v^c i*(A i).eval t := by
      apply (chooseSide t hroot v hv True ?_).mp trivial
      filter_upwards [hleft t ht] with s h hs
      have hne : s ≠ 0 := fun hz => by simp [hz] at hs
      filter_upwards [h hne] with e h he
      filter_upwards [h he] with n h hn
      exact iff_true_intro (h hn)
    exact ⟨by simpa using sides 1 one_ne_zero i, sides (-1) (by norm_num) i⟩
  · intro t ht hroot
    have positiveSide : ∀ i, 0 ≤ (A i).eval t := by
      have h := (chooseSide t hroot 1 one_ne_zero True ?_).mp trivial
      · simpa using h
      · filter_upwards [hright t ht] with s h hs
        have hs' : 0 < s := by simpa using hs
        filter_upwards [h hs'.ne'] with e h he
        filter_upwards [h he] with n h hn
        simpa using (h hn).trans (iff_true_intro hs')
    have negativeSide : ¬∀ i, 0 ≤ (-1 : ℝ)^c i*(A i).eval t := by
      intro h
      exact (chooseSide t hroot (-1) (by norm_num) False (by
        filter_upwards [hright t ht] with s h hs
        have hs' : s < 0 := by linarith
        filter_upwards [h hs'.ne] with e h he
        filter_upwards [h he] with n h hn
        exact (h hn).trans (iff_false_intro (not_lt_of_ge hs'.le)))).mpr h
    push_neg at negativeSide
    exact ⟨positiveSide,negativeSide⟩

#print axioms noFiniteListWithOrderedSwitch
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Topology

noncomputable def supportCoefficient24 (t : ℝ) : Moment24 :=
  ![-2,-2,-2,-2,-2,-2,-2,0,1,0,-1,1,0,-1,0,0,1,-1,1,-1,0,
    -t^2,2*t-1,-1]

noncomputable def supportCovector24 (t : ℝ) : Moment24 →L[ℝ] ℝ :=
  ({ toFun := fun m => ∑ i : Fin 24, supportCoefficient24 t i * m i
     map_add' := by intro m n; simp [mul_add,Finset.sum_add_distrib]
     map_smul' := by
       intro a m
       simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
       apply Finset.sum_congr rfl
       intro i _
       ring } : Moment24 →ₗ[ℝ] ℝ).toContinuousLinearMap

theorem supportCovector24_score (t x y z : ℝ) (hs : x^2+y^2+z^2=3) :
    2 - supportCovector24 t (atomMoment24 x y z) = supportingQuartic t x y z := by
  change 2 - (∑ i : Fin 24, supportCoefficient24 t i * atomMoment24 x y z i) = _
  rw [score24_reduced]
  unfold supportingQuartic
  rw [H_reduced _ _ _ hs]
  simp [coeffC,coeffL,coeffM,supportCoefficient24,cubicEval,lowEval,multi8,multi7]
  ring

theorem supportCovector24_base (t : ℝ) : 2 - supportCovector24 t baseMoment24 = 0 := by
  rw [baseMoment24_affine_score]
  have hzero (i : Fin 7) :
      2 - supportCovector24 t (atomMoment24 (cubeVertex i).1
        (cubeVertex i).2.1 (cubeVertex i).2.2) = 0 := by
    rw [supportCovector24_score]
    · exact supportingQuartic_at_atom t i
    · fin_cases i <;> norm_num [cubeVertex]
  simp only [hzero,Finset.sum_const_zero,zero_div]

theorem supportCovector24_dir (t s : ℝ) :
    -supportCovector24 t (directionMoment24 t s) = s := by
  apply Eq.trans (directionMoment24_exact 2 (supportCovector24 t) (t^2) (1-2*t) 1 1 t s ?_)
  · ring
  · intro x y z hs
    rw [supportCovector24_score _ _ _ _ hs]
    unfold supportingQuartic
    ring

theorem actual_negative_side (t s : ℝ) (ht : 1 ≤ t) (hs : s < 0) :
    ∀ᶠ eps : ℝ in 𝓝 0, 0 < eps → ∀ eta : ℝ, 0 < eta →
      baseMoment24 + eta • (directionMoment24 t s +
        eps • (momentMixer24-baseMoment24)) ∉ convexHull ℝ actualAtoms24 := by
  let L := supportCovector24 t
  have hn (m : Moment24) (hm : m ∈ actualAtoms24) : 0 ≤ 2-L m :=
    (actualAtoms24_test 2 L).mpr (fun x y z h =>
      (supportCovector24_score t x y z h).symm ▸ supportingQuartic_nonneg t x y z ht h) m hm
  have hc : Continuous (fun e : ℝ => s-e * L (momentMixer24-baseMoment24)) := by fun_prop
  have hsmall : ∀ᶠ e : ℝ in 𝓝 0, s-e * L (momentMixer24-baseMoment24) < 0 := by
    apply isOpen_lt hc continuous_const |>.mem_nhds
    simpa using hs
  filter_upwards [hsmall] with eps he _ eta heta hmem
  have hpass := (convexHull_iff_affine_tests actualAtoms24_isCompact _).mp hmem L 2 hn
  change 0 ≤ 2-L (baseMoment24 + eta • (directionMoment24 t s +
    eps • (momentMixer24-baseMoment24))) at hpass
  simp only [map_add,map_smul,smul_eq_mul] at hpass
  have hb : 2 - L baseMoment24 = 0 := supportCovector24_base t
  have hd : -L (directionMoment24 t s) = s := supportCovector24_dir t s
  nlinarith [mul_neg_of_pos_of_neg heta he]

#print axioms actual_negative_side
end ChenDokovic

namespace ChenDokovic
open scoped Topology

noncomputable def momentFamily24 (t s eps eta : ℝ) : Moment24 :=
  baseMoment24 + eta • (directionMoment24 t s + eps • (momentMixer24-baseMoment24))

theorem actualMoment24_left (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 0) :
    ∀ᶠ s : ℝ in 𝓝 0, s ≠ 0 →
    ∀ᶠ eps : ℝ in 𝓝 0, 0 < eps →
    ∀ᶠ eta : ℝ in 𝓝 0, 0 < eta → momentFamily24 t s eps eta ∈ convexHull ℝ actualAtoms24 := by
  have ht' : t*(1+t) < -t := by nlinarith [mul_neg_of_neg_of_pos ht.2 (by linarith [ht.1] : 0 < 2+t)]
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, t*(1+t) < -t+s := by
    apply (isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds
    change t*(1+t) < -t+0
    linarith only [ht']
  filter_upwards [hsmall] with s hs _
  exact Filter.Eventually.of_forall fun eps he =>
    exact_actual_positive_moment t s eps he (Or.inr ⟨ht.1, ht.2,hs.le⟩)

theorem actualMoment24_right (t : ℝ) (ht : t ∈ Set.Ioo (1 : ℝ) 2) :
    ∀ᶠ s : ℝ in 𝓝 0, s ≠ 0 →
    ∀ᶠ eps : ℝ in 𝓝 0, 0 < eps →
    ∀ᶠ eta : ℝ in 𝓝 0, 0 < eta →
      (momentFamily24 t s eps eta ∈ convexHull ℝ actualAtoms24 ↔ 0 < s) :=
  Filter.Eventually.of_forall fun s hs => by
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · filter_upwards [actual_negative_side t s ht.1.le hneg] with eps h he
      exact Filter.Eventually.of_forall fun eta hn =>
        iff_of_false (h he eta hn) (not_lt_of_ge hneg.le)
    · exact Filter.Eventually.of_forall fun eps he => by
        filter_upwards [exact_actual_positive_moment t s eps he (Or.inl hpos.le)] with eta h hn
        exact iff_of_true (h hn) hpos

#print axioms actualMoment24_left
#print axioms actualMoment24_right
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators
def covectorForReduced24 (j : ReducedSphereCoefficients) : Moment24 :=
  ![-j.C 1,-j.C 2,-j.C 3,-j.C 4,-j.C 5,-j.C 6,-j.C 7,
     -j.L 0,-j.L 1,-j.L 2,-j.L 3,-j.L 4,-j.L 5,-j.L 6,
     -j.M 0,-j.M 1,-j.M 2,-j.M 3,-j.M 4,-j.M 5,-j.M 6,-j.a,-j.b,-j.c]

def affineApply24 (j : ReducedSphereCoefficients) (m : Moment24) : ℝ :=
  j.C 0 - ∑ k : Fin 24, covectorForReduced24 j k * m k

/-- Universal trace-one reconstruction of a reduced quartic from the actual
24 normalized coordinates, not an independent unconstrained moment list. -/
theorem affineApply24_on_atom (j : ReducedSphereCoefficients) (x y z : ℝ) :
    affineApply24 j (atomMoment24 x y z) = sphereEval j x y z := by
  unfold affineApply24
  rw [score24_reduced]
  simp [sphereEval,covectorForReduced24,coeffC,coeffL,coeffM,cubicEval,lowEval,multi8,multi7]

theorem normalized_quartic_has_affine_lift (F : ℝ → ℝ → ℝ → ℝ) (hF : IsReduced F) :
    ∃! c : ReducedSphereCoefficients,
      ∀ x y z, x^2+y^2+z^2=3 → F x y z = affineApply24 c (atomMoment24 x y z) := by
  simp only [affineApply24_on_atom]
  exact unique_reduced_coordinates hF

#print axioms normalized_quartic_has_affine_lift
end ChenDokovic

namespace ChenDokovic
open scoped Topology
theorem noFiniteListOnActualMomentFamily {I : Type*} [Finite I]
    (P : I → EtaPoly) (hP : ∀ i, P i ≠ 0)
    (hlist : ∀ t : ℝ,
      ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 →
        ∀ᶠ e in 𝓝 (0 : ℝ), 0 < e →
          ∀ᶠ n in 𝓝 (0 : ℝ), 0 < n →
            (momentFamily24 t s e n ∈ convexHull ℝ actualAtoms24 ↔
              ∀ i, 0 ≤ evalEta t s e n (P i))) : False :=
  noFiniteListWithOrderedSwitch P hP
    (fun t s e n => momentFamily24 t s e n ∈ convexHull ℝ actualAtoms24)
    hlist actualMoment24_left actualMoment24_right

#print axioms noFiniteListOnActualMomentFamily
end ChenDokovic


namespace ChenDokovic
open Polynomial
open scoped BigOperators
noncomputable def etaConst (x : ℝ) : EtaPoly := C (C (C (C x)))
noncomputable def etaT : EtaPoly := C (C (C X))
noncomputable def etaS : EtaPoly := C (C X)
noncomputable def etaE : EtaPoly := C X
noncomputable def etaN : EtaPoly := X

@[simp] theorem evalEta_const (t s e n x : ℝ) :
    evalEta t s e n (etaConst x) = x := by
  simp [evalEta,evalE,evalS,evalT,etaConst]
@[simp] theorem evalEta_T (t s e n : ℝ) : evalEta t s e n etaT=t := by
  simp [evalEta,evalE,evalS,evalT,etaT]
@[simp] theorem evalEta_S (t s e n : ℝ) : evalEta t s e n etaS=s := by
  simp [evalEta,evalE,evalS,evalT,etaS]
@[simp] theorem evalEta_E (t s e n : ℝ) : evalEta t s e n etaE=e := by
  simp [evalEta,evalE,evalS,evalT,etaE]
@[simp] theorem evalEta_N (t s e n : ℝ) : evalEta t s e n etaN=n := by
  simp [evalEta,etaN]
noncomputable def etaRealHom : ℝ →+* EtaPoly :=
  C.comp (C.comp (C.comp C))

noncomputable def directionPolynomial24 (i : Fin 24) : EtaPoly :=
    if i=6 then etaConst (-1/2)*etaT+etaConst (1/2)*etaS else if i=21 then 1 else
    if i=22 then etaT else if i=23 then etaT^2 else 0

theorem directionPolynomial24_eval (t s e n : ℝ) (i : Fin 24) :
    evalEta t s e n (directionPolynomial24 i)=directionMoment24 t s i := by
  unfold directionPolynomial24 directionMoment24
  split_ifs <;> simp <;> ring

noncomputable def momentPolynomial24 (i : Fin 24) : EtaPoly :=
  etaConst (baseMoment24 i) +
    etaN*(directionPolynomial24 i + etaE*etaConst (momentMixer24 i-baseMoment24 i))

theorem momentPolynomial24_eval (t s e n : ℝ) (i : Fin 24) :
    evalEta t s e n (momentPolynomial24 i)=momentFamily24 t s e n i := by
  simp [momentPolynomial24,momentFamily24,directionPolynomial24_eval,mul_add]

noncomputable def affineMomentPolynomial24 (F : Moment24 →ᵃ[ℝ] ℝ) : EtaPoly :=
  etaConst (F 0) + ∑ i : Fin 24,
    etaConst (F.linear (Pi.single i 1)) * momentPolynomial24 i

theorem affineMomentPolynomial24_eval (F : Moment24 →ᵃ[ℝ] ℝ) (t s e n : ℝ) :
    evalEta t s e n (affineMomentPolynomial24 F)=F (momentFamily24 t s e n) := by
  have hF : F (momentFamily24 t s e n) = F.linear (momentFamily24 t s e n)+F 0 := by
    simpa [vadd_eq_add] using F.map_vadd (0 : Moment24) (momentFamily24 t s e n)
  rw [hF]
  simp only [affineMomentPolynomial24,map_add,map_sum,map_mul,evalEta_const,
    momentPolynomial24_eval]
  have hs := momentFunctional24_as_sum F.linear.toContinuousLinearMap (momentFamily24 t s e n)
  change F.linear (momentFamily24 t s e n) =
    ∑ i : Fin 24, F.linear (Pi.single i 1) * momentFamily24 t s e n i at hs
  rw [hs,add_comm]

#print axioms affineMomentPolynomial24_eval
end ChenDokovic

namespace ChenDokovic
open scoped Topology

theorem noFiniteListOnActualMomentFamily_allowZero {I : Type} [Finite I]
    (P : I → EtaPoly)
    (hlist : ∀ t : ℝ,
      ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 →
        ∀ᶠ e in 𝓝 (0 : ℝ), 0 < e →
          ∀ᶠ n in 𝓝 (0 : ℝ), 0 < n →
            (momentFamily24 t s e n ∈ convexHull ℝ actualAtoms24 ↔
              ∀ i, 0 ≤ evalEta t s e n (P i))) : False := by
  let J := {i : I // P i ≠ 0}
  apply noFiniteListOnActualMomentFamily (fun j : J => P j.val) (fun j => j.property)
  intro t
  filter_upwards [hlist t] with s hs h0
  filter_upwards [hs h0] with e he h1
  filter_upwards [he h1] with n hn h2
  rw [hn h2]
  constructor
  · exact fun Hall j => Hall j.val
  · intro H i
    by_cases hi : P i = 0
    · simp [hi]
    · exact H ⟨i,hi⟩

#print axioms noFiniteListOnActualMomentFamily_allowZero
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 128

noncomputable section

local instance etaPolyCS : CommSemiring EtaPoly :=
  @Polynomial.commSemiring EPoly
    (@Polynomial.commSemiring SPoly
      (@Polynomial.commSemiring OuterPoly (@Polynomial.commSemiring ℝ inferInstance)))

noncomputable def substituteAlongMoment24 {ι : Type} (F : ι → (Moment24 →ᵃ[ℝ] ℝ))
    (P : MvPolynomial ι ℝ) : EtaPoly :=
  MvPolynomial.eval₂Hom etaRealHom (fun i => affineMomentPolynomial24 (F i)) P

theorem substituteAlongMoment24_eval {ι : Type} (F : ι → (Moment24 →ᵃ[ℝ] ℝ))
    (P : MvPolynomial ι ℝ) (t s e n : ℝ) :
    evalEta t s e n (substituteAlongMoment24 F P) =
      MvPolynomial.eval (fun i => F i (momentFamily24 t s e n)) P := by
  unfold substituteAlongMoment24
  rw [MvPolynomial.map_eval₂Hom]
  have h0 : (evalEta t s e n).comp etaRealHom = RingHom.id ℝ := by
    ext x
    change evalEta t s e n (etaConst x) = x
    exact evalEta_const t s e n x
  rw [h0]
  change MvPolynomial.eval (fun i => evalEta t s e n (affineMomentPolynomial24 (F i))) P = _
  simp only [affineMomentPolynomial24_eval]

theorem noFinitePolynomialTestsOnMomentSlice {I ι : Type} [Finite I]
    (F : ι → (Moment24 →ᵃ[ℝ] ℝ)) (P : I → MvPolynomial ι ℝ)
    (h : ∀ t : ℝ, ∀ᶠ s : ℝ in 𝓝 0, s≠0 →
      ∀ᶠ e : ℝ in 𝓝 0, 0<e → ∀ᶠ n : ℝ in 𝓝 0, 0<n →
      (momentFamily24 t s e n ∈ convexHull ℝ actualAtoms24 ↔
        ∀ i, 0 ≤ MvPolynomial.eval (fun j => F j (momentFamily24 t s e n)) (P i))) : False := by
  apply noFiniteListOnActualMomentFamily_allowZero (fun i => substituteAlongMoment24 F (P i))
  simpa only [substituteAlongMoment24_eval] using h

#print axioms noFinitePolynomialTestsOnMomentSlice
end

end ChenDokovic

namespace ChenDokovic
theorem affineScore24_zero_of_vanishes (b : ℝ) (L : Moment24 →L[ℝ] ℝ)
  (h : ∀ x y z : ℝ, x^2+y^2+z^2=3 → b - L (atomMoment24 x y z) = 0) :
  (b,L) = (0 : ℝ × (Moment24 →L[ℝ] ℝ)) := by
  by_contra hn
  have hnp : (-b,-L) ≠ (0 : ℝ × (Moment24 →L[ℝ] ℝ)) := by
    intro he
    apply hn
    have hb := congrArg Prod.fst he
    have hl := congrArg Prod.snd he
    exact Prod.ext (by simpa using hb) (by simpa using hl)
  have hp₁ := momentMixer24_strict_continuous b L hn
    (fun x y z hv => (h x y z hv).ge)
  have hp₂ := momentMixer24_strict_continuous (-b) (-L) hnp (by
    intro x y z hv
    simp only [ContinuousLinearMap.neg_apply]
    linarith [h x y z hv])
  simp only [ContinuousLinearMap.neg_apply] at hp₂
  linarith

theorem affine24_eq_of_sphere (F G : Moment24 →ᵃ[ℝ] ℝ)
  (h : ∀ x y z : ℝ, x^2+y^2+z^2=3 →
    F (atomMoment24 x y z) = G (atomMoment24 x y z)) : F = G := by
  let L := (G.linear - F.linear).toContinuousLinearMap
  let b := F 0-G 0
  have rhs (m : Moment24) : b-L m = F m-G m := by
    have hF : F m=F.linear m+F 0 := by
      simpa [vadd_eq_add] using F.map_vadd (0 : Moment24) m
    have hG : G m=G.linear m+G 0 := by
      simpa [vadd_eq_add] using G.map_vadd (0 : Moment24) m
    change (F 0-G 0)-(G.linear m-F.linear m)=F m-G m
    rw [hF,hG]
    ring
  have he := affineScore24_zero_of_vanishes b L (by
    intro x y z hs
    rw [rhs,h x y z hs,sub_self])
  have hb : b=0 := congrArg Prod.fst he
  have hL : L=0 := congrArg Prod.snd he
  apply AffineMap.ext
  intro m
  have hm := rhs m
  simp only [hb,hL,ContinuousLinearMap.zero_apply,sub_self] at hm
  exact sub_eq_zero.mp hm.symm

#print axioms affine24_eq_of_sphere
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Matrix

abbrev GroupedIndex (r : ℕ) := Fin (r+1) × Fin ((4-r)+1)

noncomputable def groupedWeight (r : ℕ) (p : GroupedIndex r) : ℂ :=
  weightBinomial r p.1 * weightBinomial (4-r) p.2

def groupedDegree (r : ℕ) (p : GroupedIndex r) : ℕ := p.1.val+p.2.val

private def chooseIndex (r n : ℕ) (hn : n ≤ 4) : GroupedIndex r :=
  (⟨min n r,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
   ⟨n-min n r,by simp [Nat.min_def]; split <;> omega⟩)

private theorem chooseIndex_degree (r n : ℕ) (hn : n ≤ 4) :
    groupedDegree r (chooseIndex r n hn) = n := by
  unfold groupedDegree chooseIndex
  dsimp
  omega

private theorem groupedWeight_ne (r : ℕ) (p : GroupedIndex r) :
    groupedWeight r p ≠ 0 :=
  mul_ne_zero (weightBinomial_ne_zero _ _) (weightBinomial_ne_zero _ _)

private theorem from_equal_coords (r : ℕ) (hr : r≤4) (w : GroupedIndex r → ℂ)
    (h : ∀ p q, groupedDegree r p=groupedDegree r q →
      w p/groupedWeight r p=w q/groupedWeight r q) :
    ∃ c : ℕ → ℂ, ∀ p, w p=groupedWeight r p*c (groupedDegree r p) := by
  classical
  let c := fun n => if hn : n≤4 then
    w (chooseIndex r n hn)/groupedWeight r (chooseIndex r n hn) else 0
  refine ⟨c,?_⟩
  intro p
  have hp : groupedDegree r p≤4 := by
    unfold groupedDegree
    have := p.1.isLt
    have := p.2.isLt
    omega
  have hh := h p (chooseIndex r (groupedDegree r p) hp) (chooseIndex_degree _ _ _).symm
  dsimp only [c]
  rw [dif_pos hp,← hh,mul_comm,div_mul_cancel₀ _ (groupedWeight_ne _ _)]

/-- Genuine converse in the dimensions 2×4 and 3×3: every separable
matrix on the symmetric anti-diagonal subspace is an actual mixture
of grouped fourth powers of normalized single-qubit states. -/
theorem supported_separable_mem_grouped_hull (r : ℕ) (hr : r=1 ∨ r=2)
    (M : Matrix (GroupedIndex r) (GroupedIndex r) ℂ)
    (hM : M ∈ separableStates (Fin (r+1)) (Fin ((4-r)+1)))
    (hs : supportedOnAntiDiagonals (groupedWeight r) (groupedDegree r) M) :
    M ∈ convexHull ℝ {P | ∃ a b : ℂ, Complex.normSq a+Complex.normSq b=1 ∧
      P=groupedPowerProjector r a b} := by
  classical
  unfold separableStates at hM
  obtain ⟨α,_,w,P,hn,hw,hP,hMP⟩ := mem_convexHull_iff_exists_fintype.mp hM
  choose u v hu hv hProj using hP
  have hsum : (∑ i, w i • rankOne (productVector (u i) (v i))) = M := by
    simpa only [hProj] using hMP
  have hg (i : α) (hi : 0 < w i) :
      ∃ a b : ℂ, Complex.normSq a+Complex.normSq b=1 ∧
        P i = groupedPowerProjector r a b := by
    have hall := positive_summands_antidiagonal (groupedWeight r) (groupedDegree r)
      w (fun i => productVector (u i) (v i)) hn (hsum ▸ hs) i hi
    obtain ⟨c,hc⟩ := from_equal_coords r (by omega) _ hall
    obtain ⟨a,b,hab,hp⟩ := symmetric_grouped_product_is_power r hr (u i) (v i) (hu i) (hv i)
      c (fun j k => hc (j,k))
    exact ⟨a,b,hab,(hProj i).trans hp⟩
  let Q := fun i => if 0 < w i then P i else groupedPowerProjector r 1 0
  have hQ (i : α) : ∃ a b : ℂ, Complex.normSq a+Complex.normSq b=1 ∧
      Q i=groupedPowerProjector r a b := by
    by_cases h : 0 < w i
    · simpa only [Q,if_pos h] using hg i h
    · exact ⟨1,0,by simp,if_neg h⟩
  have hSQ : (∑ i, w i • Q i) = M := by
    rw [← hMP]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 < w i
    · simp [Q,h]
    · have hz : w i=0 := le_antisymm (le_of_not_gt h) (hn i)
      simp [hz]
  exact mem_convexHull_of_exists_fintype w Q hn hw hQ hSQ

#print axioms supported_separable_mem_grouped_hull
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Matrix

private theorem product_power_grade (r : ℕ) (hr : r≤4)
    (a b : ℂ) (p : GroupedIndex r) :
    productVector (symPower r a b) (symPower (4-r) a b) p =
      groupedWeight r p * (a^(4-groupedDegree r p) * b^(groupedDegree r p)) := by
  rcases p with ⟨i,j⟩
  have hi := i.isLt
  have hj := j.isLt
  have hs : (r-i.val)+(4-r-j.val)=4-(i.val+j.val) := by omega
  simp only [productVector,symPower,groupedDegree,groupedWeight,weightBinomial]
  calc
    _ = ((Real.sqrt (r.choose i.val) : ℝ) : ℂ) *
      ((Real.sqrt ((4-r).choose j.val) : ℝ) : ℂ) *
        ((a^(r-i.val)*a^(4-r-j.val))*(b^i.val*b^j.val)) := by ring
    _ = _ := by rw [← pow_add,← pow_add,hs]

theorem grouped_atom_has_support (r : ℕ) (hr : r≤4) (a b : ℂ) :
    supportedOnAntiDiagonals (groupedWeight r) (groupedDegree r)
      (groupedPowerProjector r a b) := by
  unfold groupedPowerProjector
  apply rankOne_supported_of_equal_coords
  intro j k h
  rw [product_power_grade r hr,product_power_grade r hr,
      mul_comm (groupedWeight r j),mul_comm (groupedWeight r k),
      mul_div_cancel_right₀ _ (groupedWeight_ne r j),
      mul_div_cancel_right₀ _ (groupedWeight_ne r k),h]

theorem grouped_momentHull_iff_separable_supported (r : ℕ) (hr : r=1 ∨ r=2)
    (M : Matrix (GroupedIndex r) (GroupedIndex r) ℂ) :
    M ∈ convexHull ℝ {P | ∃ a b : ℂ, Complex.normSq a+Complex.normSq b=1 ∧
        P=groupedPowerProjector r a b} ↔
    M ∈ separableStates (Fin (r+1)) (Fin ((4-r)+1)) ∧
      supportedOnAntiDiagonals (groupedWeight r) (groupedDegree r) M := by
  constructor
  · intro hm
    refine ⟨grouped_momentHull_subset_separable r hm,?_⟩
    obtain ⟨α,_,w,P,_,_,hP,hMP⟩ := mem_convexHull_iff_exists_fintype.mp hm
    intro j k hjk
    rw [← hMP,supportProbe_sum_smul]
    have hzero (i : α) : supportProbe (coordDiff (groupedWeight r) j k) (P i)=0 := by
      obtain ⟨a,b,_,he⟩ := hP i
      rw [he]
      exact grouped_atom_has_support r (by omega) a b j k hjk
    simp [hzero]
  · exact fun ⟨hm,hs⟩ => supported_separable_mem_grouped_hull r hr M hm hs

#print axioms grouped_momentHull_iff_separable_supported
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators

def momentLetterCount (m : MomentWord) (k : Fin 4) : ℕ :=
  ∑ i : Fin 4, if m i=k then 1 else 0

theorem momentLetterCount_degree (m : MomentWord) :
    momentLetterCount m 1 + momentLetterCount m 2 + momentLetterCount m 3 ≤ 4 := by
  unfold momentLetterCount
  simp only [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _i : Fin 4, (1 : ℕ) := Finset.sum_le_sum fun i _ => by
      generalize m i = a
      fin_cases a <;> decide
    _ = 4 := by simp

theorem momentWord_exact_powers (m : MomentWord) (p : BlochPoint) :
    paddedWord m p = (p.1 : ℂ)^(momentLetterCount m 1) *
      (p.2.1 : ℂ)^(momentLetterCount m 2) * (p.2.2 : ℂ)^(momentLetterCount m 3) := by
  have hl (i : Fin 4) : blochWordLetter (m i) p =
      (p.1 : ℂ)^(if m i=1 then 1 else 0) *
      (p.2.1 : ℂ)^(if m i=2 then 1 else 0) *
      (p.2.2 : ℂ)^(if m i=3 then 1 else 0) := by
    generalize m i = a
    fin_cases a <;> simp [blochWordLetter]
  simp_rw [paddedWord,hl,Finset.prod_mul_distrib,momentLetterCount,Finset.prod_pow_eq_pow_sum]

noncomputable def pauliWordCoeff (ij : EntryIndex) (s : Fin 4) : ℂ :=
  (![![1,0,0,1], ![0,1,-Complex.I,0], ![0,1,Complex.I,0], ![1,0,0,-1]] :
    Fin 4 → Fin 4 → ℂ) (Fin.mk (2*ij.1.val+ij.2.val) (by omega)) s / 2

theorem pauliAtom_expand (ij : EntryIndex) (p : BlochPoint) :
    pauliAtom p.1 p.2.1 p.2.2 ij.1 ij.2 =
      ∑ s : Fin 4, pauliWordCoeff ij s * blochWordLetter s p := by
  rcases ij with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [pauliAtom,pauliWordCoeff,blochWordLetter,Fin.sum_univ_succ] <;>
    apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring

theorem tensorAtomEntry_expands (w : TensorEntryIndex) (p : BlochPoint) :
    tensorAtomEntry w p = ∑ m : MomentWord,
      (∏ k : Fin 4, pauliWordCoeff (w k) (m k)) * paddedWord m p := by
  unfold tensorAtomEntry
  simp_rw [pauliAtom_expand]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.prod_mul_distrib,paddedWord]

theorem physicalBlochTensor_reduced (w : TensorEntryIndex) (r : ℝ) :
    IsReduced (fun x y z => (tensorAtomEntry w (r*x,r*y,r*z)).re) ∧
    IsReduced (fun x y z => (tensorAtomEntry w (r*x,r*y,r*z)).im) := by
  let C : MomentWord → ℂ := fun m =>
    (∏ k : Fin 4, pauliWordCoeff (w k) (m k)) *
      (r : ℂ)^(momentLetterCount m 1+momentLetterCount m 2+momentLetterCount m 3)
  have he (x y z : ℝ) : tensorAtomEntry w (r*x,r*y,r*z) =
      ∑ m : MomentWord, C m *
        ((x^(momentLetterCount m 1) * y^(momentLetterCount m 2) *
          z^(momentLetterCount m 3) : ℝ) : ℂ) := by
    rw [tensorAtomEntry_expands]
    apply Finset.sum_congr rfl
    intro m _
    rw [momentWord_exact_powers]
    simp [C,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow,pow_add]
    ring
  constructor
  · simp_rw [he,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact reduced_arbitrary_quartic Finset.univ (fun m => (C m).re)
      (fun m => momentLetterCount m 1) (fun m => momentLetterCount m 2)
      (fun m => momentLetterCount m 3) (fun m _ => momentLetterCount_degree m)
  · simp_rw [he,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    exact reduced_arbitrary_quartic Finset.univ (fun m => (C m).im)
      (fun m => momentLetterCount m 1) (fun m => momentLetterCount m 2)
      (fun m => momentLetterCount m 3) (fun m _ => momentLetterCount_degree m)

#print axioms physicalBlochTensor_reduced
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators

noncomputable def reducedAffineMap24 (c : ReducedSphereCoefficients) :
    Moment24 →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ Moment24 (c.C 0) -
    ({ toFun := fun m => ∑ k : Fin 24, covectorForReduced24 c k * m k
       map_add' := by intro a b; simp [mul_add,Finset.sum_add_distrib]
       map_smul' := by
         intro a m
         simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
         apply Finset.sum_congr rfl
         intro i _
         ring } : Moment24 →ₗ[ℝ] ℝ).toAffineMap

theorem reducedAffineMap24_eval (c : ReducedSphereCoefficients) (m : Moment24) :
    reducedAffineMap24 c m = affineApply24 c m := rfl

noncomputable def affineLiftOfReduced24 (F : ℝ → ℝ → ℝ → ℝ) (h : IsReduced F) :
    Moment24 →ᵃ[ℝ] ℝ :=
  reducedAffineMap24 (Classical.choose (normalized_quartic_has_affine_lift F h).exists)

theorem affineLiftOfReduced24_atom (F : ℝ → ℝ → ℝ → ℝ) (h : IsReduced F)
    (x y z : ℝ) (hs : x^2+y^2+z^2=3) :
    affineLiftOfReduced24 F h (atomMoment24 x y z) = F x y z := by
  rw [affineLiftOfReduced24,reducedAffineMap24_eval]
  exact (Classical.choose_spec (normalized_quartic_has_affine_lift F h).exists x y z hs).symm

noncomputable def normalizedBlochScale : ℝ := (Real.sqrt 3)⁻¹

noncomputable def rawRealLift24 (w : TensorEntryIndex) : Moment24 →ᵃ[ℝ] ℝ :=
  affineLiftOfReduced24 _ (physicalBlochTensor_reduced w normalizedBlochScale).1

noncomputable def rawImagLift24 (w : TensorEntryIndex) : Moment24 →ᵃ[ℝ] ℝ :=
  affineLiftOfReduced24 _ (physicalBlochTensor_reduced w normalizedBlochScale).2

noncomputable def rawOperatorLift24 : Moment24 →ᵃ[ℝ] (TensorEntryIndex → ℂ) where
  toFun m w := ⟨rawRealLift24 w m,rawImagLift24 w m⟩
  linear :=
    { toFun m w := ⟨(rawRealLift24 w).linear m,(rawImagLift24 w).linear m⟩
      map_add' := by
        intro a b; funext w; apply Complex.ext <;> simp [Complex.add_re,Complex.add_im]
      map_smul' := by
        intro a b; funext w; apply Complex.ext <;> simp [Complex.real_smul,
          Complex.mul_re,Complex.mul_im] }
  map_vadd' := by
    intro m m'
    funext w
    apply Complex.ext
    · change rawRealLift24 w (m' +ᵥ m) = ((rawRealLift24 w).linear m') + rawRealLift24 w m
      exact (rawRealLift24 w).map_vadd' m m'
    · change rawImagLift24 w (m' +ᵥ m) = ((rawImagLift24 w).linear m') + rawImagLift24 w m
      exact (rawImagLift24 w).map_vadd' m m'

theorem rawOperatorLift24_atom (x y z : ℝ) (hs : x^2+y^2+z^2=3) (w : TensorEntryIndex) :
    rawOperatorLift24 (atomMoment24 x y z) w =
      tensorAtomEntry w (normalizedBlochScale*x,normalizedBlochScale*y,normalizedBlochScale*z) := by
  apply Complex.ext
  · exact affineLiftOfReduced24_atom _ _ x y z hs
  · exact affineLiftOfReduced24_atom _ _ x y z hs

#print axioms rawOperatorLift24_atom
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Matrix

def weightBits {n : ℕ} (k : Fin (n+1)) (i : Fin n) : Fin 2 :=
  if i.val < k.val then 1 else 0

theorem weightBits_exact {n : ℕ} (k : Fin (n+1)) : bitWeight (weightBits k) = k := by
  apply Fin.ext
  change (∑ i : Fin n, (weightBits k i).val) = k.val
  have hh (i : Fin n) : (weightBits k i).val = (if i.val < k.val then 1 else 0) := by
    by_cases h : i.val < k.val <;> simp [weightBits,h]
  simp_rw [hh]
  rw [Finset.sum_boole]
  let e : {i : Fin n // i.val < k.val} ≃ Fin k.val :=
    { toFun := fun i => ⟨i.1.val,i.2⟩
      invFun := fun i => ⟨⟨i.val,by omega⟩,i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_subtype,Fintype.card_fin] using Fintype.card_congr e

def fullGroupedWord (r : ℕ) (h : r ≤ 4) (p q : GroupedIndex r) : TensorEntryIndex :=
  fun j => Fin.addCases (fun i => (weightBits p.1 i,weightBits q.1 i))
    (fun i => (weightBits p.2 i,weightBits q.2 i)) (j.cast (Nat.add_sub_of_le h).symm)

theorem splitLetter_fullGroupedWord (r : ℕ) (h : r ≤ 4) (p q : GroupedIndex r) :
    splitLetter r h (fullGroupedWord r h p q) =
      ((fun i => (weightBits p.1 i,weightBits q.1 i)),
       (fun i => (weightBits p.2 i,weightBits q.2 i))) := by
  simp [splitLetter,fullGroupedWord]

noncomputable def weightedGroupedReindex24 (r : ℕ) (h : r ≤ 4) :
    (TensorEntryIndex → ℂ) →ₗ[ℝ] Matrix (GroupedIndex r) (GroupedIndex r) ℂ where
  toFun E p q := E (fullGroupedWord r h p q) *
    (groupedWeight r p * (starRingEnd ℂ) (groupedWeight r q))
  map_add' := by intro E F; ext p q; simp [add_mul]
  map_smul' := by intro a E; ext p q; simp [Algebra.smul_def,mul_assoc]

noncomputable def groupedOperatorLift24 (r : ℕ) (h : r ≤ 4) :
    Moment24 →ᵃ[ℝ] Matrix (GroupedIndex r) (GroupedIndex r) ℂ :=
  (weightedGroupedReindex24 r h).toAffineMap.comp rawOperatorLift24

theorem normalizedBlochScale_sphere (x y z : ℝ) (h : x^2+y^2+z^2=3) :
    (normalizedBlochScale*x)^2+(normalizedBlochScale*y)^2+(normalizedBlochScale*z)^2=1 := by
  have hs : (Real.sqrt 3 : ℝ)^2=3 := Real.sq_sqrt (by norm_num)
  unfold normalizedBlochScale
  rw [mul_pow,mul_pow,mul_pow,←mul_add,←mul_add,h,inv_pow,hs]
  norm_num

theorem groupedOperatorLift24_atom (r : ℕ) (h : r ≤ 4)
    (x y z : ℝ) (hs : x^2+y^2+z^2=3) :
    ∃ a b : ℂ, Complex.normSq a+Complex.normSq b=1 ∧
      groupedOperatorLift24 r h (atomMoment24 x y z) = groupedPowerProjector r a b := by
  let v : BlochPoint := (normalizedBlochScale*x,normalizedBlochScale*y,normalizedBlochScale*z)
  obtain ⟨a,b,hab,he⟩ := grouped_bloch_atom_lifts r h v (normalizedBlochScale_sphere _ _ _ hs)
  refine ⟨a,b,hab,?_⟩
  ext p q
  change rawOperatorLift24 (atomMoment24 x y z) (fullGroupedWord r h p q) *
    (groupedWeight r p * (starRingEnd ℂ) (groupedWeight r q)) = _
  rw [rawOperatorLift24_atom x y z hs,←he]
  unfold groupedRawEntry
  dsimp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [splitLetter_fullGroupedWord]
  simp only [groupedBitIndex,splitTensorWeight]
  have hf {n : ℕ} (a b : Fin (n+1)) :
      Prod.fst ∘ (fun i => (weightBits a i,weightBits b i)) = weightBits a := rfl
  have hsnd {n : ℕ} (a b : Fin (n+1)) :
      Prod.snd ∘ (fun i => (weightBits a i,weightBits b i)) = weightBits b := rfl
  simp only [hf,hsnd,weightBits_exact]
  have hpq : groupedWeight r p * (starRingEnd ℂ) (groupedWeight r q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (weightBinomial_ne_zero _ _) (weightBinomial_ne_zero _ _))
      ((map_ne_zero (starRingEnd ℂ)).mpr
        (mul_ne_zero (weightBinomial_ne_zero _ _) (weightBinomial_ne_zero _ _)))
  simp only [groupedWeight] at hpq ⊢
  exact div_mul_cancel₀ _ hpq

#print axioms groupedOperatorLift24_atom
end ChenDokovic

namespace ChenDokovic

theorem groupedOperatorLift24_convex_moments (r : ℕ) (h : r ≤ 4) (m : Moment24)
    (hm : m ∈ convexHull ℝ ((fun v : ℝ × ℝ × ℝ =>
      atomMoment24 v.1 v.2.1 v.2.2) '' {v | v.1^2+v.2.1^2+v.2.2^2=3})) :
    groupedOperatorLift24 r h m ∈ separableStates (Fin (r+1)) (Fin ((4-r)+1)) := by
  let S := (fun v : ℝ × ℝ × ℝ => atomMoment24 v.1 v.2.1 v.2.2) ''
    {v | v.1^2+v.2.1^2+v.2.2^2=3}
  have hm' : groupedOperatorLift24 r h m ∈ groupedOperatorLift24 r h '' convexHull ℝ S :=
    ⟨m,hm,rfl⟩
  rw [AffineMap.image_convexHull] at hm'
  apply grouped_momentHull_subset_separable r
  apply convexHull_mono _ hm'
  rintro _ ⟨_,⟨⟨x,y,z⟩,hv,rfl⟩,rfl⟩
  exact groupedOperatorLift24_atom r h x y z hv

#print axioms groupedOperatorLift24_convex_moments
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Matrix

theorem unit_qubit_in_bloch_coordinates (a b : ℂ)
    (hu : Complex.normSq a + Complex.normSq b = 1) :
    ∃ x y z : ℝ, x^2+y^2+z^2=1 ∧
      pauliAtom x y z = rankOne (fun i : Fin 2 => if i=0 then a else b) := by
  let x := 2*(a.re*b.re+a.im*b.im)
  let y := 2*(a.re*b.im-a.im*b.re)
  let z := Complex.normSq a-Complex.normSq b
  refine ⟨x,y,z,?_,?_⟩
  · dsimp [x,y,z]
    calc
      _ = (Complex.normSq a+Complex.normSq b)^2 := by
        simp only [Complex.normSq_apply]
        ring
      _ = 1 := by rw [hu]; norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      norm_num [pauliAtom,rankOne,x,y,z,Complex.mul_re,Complex.mul_im,
        Complex.conj_re,Complex.conj_im,Complex.normSq_apply] <;>
      norm_num [Complex.normSq_apply] at hu <;> nlinarith

theorem every_grouped_power_is_lift24 (r : ℕ) (h : r ≤ 4) (a b : ℂ)
    (hu : Complex.normSq a+Complex.normSq b=1) :
    ∃ x y z : ℝ, x^2+y^2+z^2=3 ∧
      groupedOperatorLift24 r h (atomMoment24 x y z)=groupedPowerProjector r a b := by
  obtain ⟨u,v,w,hs,hp⟩ := unit_qubit_in_bloch_coordinates a b hu
  let c := Real.sqrt 3
  have hc2 : c^2=3 := Real.sq_sqrt (by norm_num)
  have hc : c≠0 := by intro hh; rw [hh] at hc2; norm_num at hc2
  have hsc : (c*u)^2+(c*v)^2+(c*w)^2=3 := by
    calc
      _ = c^2*(u^2+v^2+w^2) := by ring
      _ = 3 := by rw [hc2,hs,mul_one]
  have hx (t : ℝ) : normalizedBlochScale*(c*t)=t := by
    change c⁻¹ * (c*t)=t
    rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  refine ⟨c*u,c*v,c*w,hsc,?_⟩
  ext p q
  change rawOperatorLift24 (atomMoment24 (c*u) (c*v) (c*w)) (fullGroupedWord r h p q) *
    (groupedWeight r p * (starRingEnd ℂ) (groupedWeight r q)) = _
  rw [rawOperatorLift24_atom _ _ _ hsc]
  change tensorAtomEntry (fullGroupedWord r h p q)
    (normalizedBlochScale*(c*u),normalizedBlochScale*(c*v),normalizedBlochScale*(c*w)) * _ = _
  rw [hx,hx,hx,← groupedRawEntry_of_bloch r h _ (u,v,w) a b hp]
  unfold groupedRawEntry
  dsimp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [splitLetter_fullGroupedWord]
  simp only [groupedBitIndex,splitTensorWeight]
  have hf {n : ℕ} (a b : Fin (n+1)) :
      Prod.fst ∘ (fun i => (weightBits a i,weightBits b i)) = weightBits a := rfl
  have hsnd {n : ℕ} (a b : Fin (n+1)) :
      Prod.snd ∘ (fun i => (weightBits a i,weightBits b i)) = weightBits b := rfl
  simp only [hf,hsnd,weightBits_exact]
  have hpq : groupedWeight r p * (starRingEnd ℂ) (groupedWeight r q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (weightBinomial_ne_zero _ _) (weightBinomial_ne_zero _ _))
      ((map_ne_zero (starRingEnd ℂ)).mpr
        (mul_ne_zero (weightBinomial_ne_zero _ _) (weightBinomial_ne_zero _ _)))
  simp only [groupedWeight] at hpq ⊢
  exact div_mul_cancel₀ _ hpq

#print axioms unit_qubit_in_bloch_coordinates
#print axioms every_grouped_power_is_lift24
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Matrix

theorem affine24_complex_eq_of_sphere (F G : Moment24 →ᵃ[ℝ] ℂ)
    (h : ∀ x y z : ℝ, x^2+y^2+z^2=3 →
      F (atomMoment24 x y z) = G (atomMoment24 x y z)) : F = G := by
  have hr := affine24_eq_of_sphere (Complex.reLm.toAffineMap.comp F)
    (Complex.reLm.toAffineMap.comp G) (by
      intro x y z hs
      change (F _).re=(G _).re
      rw [h x y z hs])
  have hi := affine24_eq_of_sphere (Complex.imLm.toAffineMap.comp F)
    (Complex.imLm.toAffineMap.comp G) (by
      intro x y z hs
      change (F _).im=(G _).im
      rw [h x y z hs])
  apply AffineMap.ext
  intro m
  exact Complex.ext (congrArg (fun f : Moment24 →ᵃ[ℝ] ℝ => f m) hr)
    (congrArg (fun f : Moment24 →ᵃ[ℝ] ℝ => f m) hi)

noncomputable def supportProbeLinear {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    Matrix ι ι ℂ →ₗ[ℝ] ℂ where
  toFun := supportProbe a
  map_add' A B := by
    simp only [supportProbe,Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' s A := by
    simp only [supportProbe,Matrix.smul_apply,Complex.real_smul,RingHom.id_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem groupedOperatorLift24_has_support (r : ℕ) (h : r ≤ 4) (m : Moment24) :
    supportedOnAntiDiagonals (groupedWeight r) (groupedDegree r)
      (groupedOperatorLift24 r h m) := by
  intro j k hjk
  let F := (supportProbeLinear (coordDiff (groupedWeight r) j k)).toAffineMap.comp
    (groupedOperatorLift24 r h)
  have he : F = (0 : Moment24 →ᵃ[ℝ] ℂ) := by
    apply affine24_complex_eq_of_sphere
    intro x y z hs
    obtain ⟨a,b,_,hab⟩ := groupedOperatorLift24_atom r h x y z hs
    change supportProbe (coordDiff (groupedWeight r) j k)
      (groupedOperatorLift24 r h (atomMoment24 x y z)) = 0
    rw [hab]
    exact grouped_atom_has_support r h a b j k hjk
  exact congrArg (fun f : Moment24 →ᵃ[ℝ] ℂ => f m) he

theorem groupedOperatorLift24_trace_one (r : ℕ) (h : r ≤ 4) (m : Moment24) :
    Matrix.trace (groupedOperatorLift24 r h m) = 1 := by
  let F := (Matrix.traceLinearMap (GroupedIndex r) ℝ ℂ).toAffineMap.comp
    (groupedOperatorLift24 r h)
  have he : F = AffineMap.const ℝ Moment24 (1 : ℂ) := by
    apply affine24_complex_eq_of_sphere
    intro x y z hs
    obtain ⟨a,b,hu,hab⟩ := groupedOperatorLift24_atom r h x y z hs
    change Matrix.trace (groupedOperatorLift24 r h (atomMoment24 x y z)) = 1
    rw [hab]
    have hv := productVector_unit (symPower r a b) (symPower (4-r) a b)
      (symPower_unit r a b hu) (symPower_unit (4-r) a b hu)
    simp only [groupedPowerProjector,Matrix.trace,Matrix.diag,rankOne,Complex.mul_conj]
    change _ = (1 : ℂ)
    unfold UnitVector at hv
    rw [← Complex.ofReal_sum, hv]
    norm_num
  exact congrArg (fun f : Moment24 →ᵃ[ℝ] ℂ => f m) he

#print axioms affine24_complex_eq_of_sphere
#print axioms groupedOperatorLift24_has_support
#print axioms groupedOperatorLift24_trace_one
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Matrix

theorem groupedRawEntry_lift24 (r : ℕ) (hr : r≤4) (w : TensorEntryIndex) (m : Moment24) :
    groupedRawEntry r hr w (groupedOperatorLift24 r hr m) = rawOperatorLift24 m w := by
  let evalW : (TensorEntryIndex → ℂ) →ₗ[ℝ] ℂ := LinearMap.proj w
  have hF : (groupedRawEntry r hr w).toAffineMap.comp (groupedOperatorLift24 r hr) =
      evalW.toAffineMap.comp rawOperatorLift24 := by
    apply affine24_complex_eq_of_sphere
    intro x y z hs
    let p := (normalizedBlochScale*x,normalizedBlochScale*y,normalizedBlochScale*z)
    obtain ⟨a,b,hu,ha⟩ := grouped_bloch_atom_lifts r hr p (normalizedBlochScale_sphere _ _ _ hs)
    -- Both grouped representatives are fixed by their raw matrix entries.
    have hpr : groupedOperatorLift24 r hr (atomMoment24 x y z) =
        groupedPowerProjector r a b := by
      ext j k
      change rawOperatorLift24 (atomMoment24 x y z) (fullGroupedWord r hr j k) *
        (groupedWeight r j * (starRingEnd ℂ) (groupedWeight r k)) = _
      rw [rawOperatorLift24_atom x y z hs,← ha]
      unfold groupedRawEntry
      dsimp only [LinearMap.coe_mk,AddHom.coe_mk]
      rw [splitLetter_fullGroupedWord]
      simp only [groupedBitIndex,splitTensorWeight]
      have hf {n : ℕ} (a b : Fin (n+1)) :
          Prod.fst ∘ (fun i => (weightBits a i,weightBits b i)) = weightBits a := rfl
      have hsnd {n : ℕ} (a b : Fin (n+1)) :
          Prod.snd ∘ (fun i => (weightBits a i,weightBits b i)) = weightBits b := rfl
      simp only [hf,hsnd,weightBits_exact]
      have hpq : groupedWeight r j * (starRingEnd ℂ) (groupedWeight r k) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (weightBinomial_ne_zero _ _) (weightBinomial_ne_zero _ _))
          ((map_ne_zero (starRingEnd ℂ)).mpr
            (mul_ne_zero (weightBinomial_ne_zero _ _) (weightBinomial_ne_zero _ _)))
      simp only [groupedWeight] at hpq ⊢
      exact div_mul_cancel₀ _ hpq
    change groupedRawEntry r hr w (groupedOperatorLift24 r hr (atomMoment24 x y z)) =
      rawOperatorLift24 (atomMoment24 x y z) w
    rw [hpr,ha,rawOperatorLift24_atom x y z hs]
  exact congrArg (fun f : Moment24 →ᵃ[ℝ] ℂ => f m) hF

theorem groupedLift_actualHull_iff_separable_of_injective (r : ℕ) (hr : r=1 ∨ r=2)
    (h : r≤4) (hinj : Function.Injective (groupedOperatorLift24 r h)) (m : Moment24) :
    m ∈ convexHull ℝ ((fun v : ℝ × ℝ × ℝ =>
      atomMoment24 v.1 v.2.1 v.2.2) '' {v | v.1^2+v.2.1^2+v.2.2^2=3}) ↔
    groupedOperatorLift24 r h m ∈ separableStates (Fin (r+1)) (Fin ((4-r)+1)) := by
  constructor
  · exact groupedOperatorLift24_convex_moments r h m
  · intro hm
    have hH := (grouped_momentHull_iff_separable_supported r hr _).mpr
      ⟨hm,groupedOperatorLift24_has_support r h m⟩
    let S := (fun v : ℝ × ℝ × ℝ => atomMoment24 v.1 v.2.1 v.2.2) ''
      {v | v.1^2+v.2.1^2+v.2.2^2=3}
    have hsub : {P | ∃ a b : ℂ, Complex.normSq a+Complex.normSq b=1 ∧
        P=groupedPowerProjector r a b} ⊆ groupedOperatorLift24 r h '' S := by
      rintro P ⟨a,b,hu,rfl⟩
      obtain ⟨x,y,z,hs,he⟩ := every_grouped_power_is_lift24 r h a b hu
      exact ⟨_,⟨(x,y,z),hs,rfl⟩,he⟩
    have hs := convexHull_mono hsub hH
    rw [← AffineMap.image_convexHull] at hs
    obtain ⟨m',hm',he⟩ := hs
    rwa [hinj he] at hm'

#print axioms groupedRawEntry_lift24
#print axioms groupedLift_actualHull_iff_separable_of_injective
end ChenDokovic

set_option linter.unusedSimpArgs false

namespace ChenDokovic
open scoped BigOperators Matrix

noncomputable def complexScaleLM (c : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := c*z
  map_add' _ _ := mul_add _ _ _
  map_smul' s z := by simp [Complex.real_smul]; ring

noncomputable def rawScale24 (c : ℂ) (w : TensorEntryIndex) : Moment24 →ᵃ[ℝ] ℂ :=
  ((complexScaleLM c).comp (LinearMap.proj w)).toAffineMap.comp rawOperatorLift24

noncomputable def affineEval24AddHom (m : Moment24) : (Moment24 →ᵃ[ℝ] ℂ) →+ ℂ where
  toFun F := F m
  map_zero' := rfl
  map_add' _ _ := rfl

theorem affineSum24_apply {ι : Type*} (S : Finset ι) (F : ι → (Moment24 →ᵃ[ℝ] ℂ))
    (m : Moment24) : (∑ i ∈ S, F i) m = ∑ i ∈ S, F i m :=
  map_sum (affineEval24AddHom m) F S

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem exists_monomial_lift24 (a b c : ℕ) (h : a+b+c≤4) :
    ∃ F : Moment24 →ᵃ[ℝ] ℂ,
      (∀ m n : Moment24, rawOperatorLift24 m=rawOperatorLift24 n → F m=F n) ∧
      ∀ x y z : ℝ, x^2+y^2+z^2=3 → F (atomMoment24 x y z) =
        (x : ℂ)^a*(y : ℂ)^b*(z : ℂ)^c := by
  classical
  obtain ⟨u,hu⟩ := padded_letters_exist 4 a b c h
  have hs0 : normalizedBlochScale ≠ 0 := by
    unfold normalizedBlochScale
    exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  let k : ℂ := (normalizedBlochScale : ℂ)
  have hk : k≠0 := fun he => hs0 (Complex.ofReal_eq_zero.mp he)
  let F := ∑ w : TensorEntryIndex, rawScale24 ((k^(a+b+c))⁻¹ * tensorWordCoeff u w) w
  refine ⟨F,?_,?_⟩
  · intro m n he
    change F m=F n
    simp only [F,affineSum24_apply]
    apply Finset.sum_congr rfl
    intro w _
    change ((k^(a+b+c))⁻¹ * tensorWordCoeff u w) * (rawOperatorLift24 m w) =
      ((k^(a+b+c))⁻¹ * tensorWordCoeff u w) * (rawOperatorLift24 n w)
    rw [he]
  · intro x y z hs
    let p : BlochPoint := (normalizedBlochScale*x,normalizedBlochScale*y,normalizedBlochScale*z)
    have he := congrFun (paddedWord_as_linear_combination u) p
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
    simp only [F,affineSum24_apply]
    change (∑ w : TensorEntryIndex, (k^(a+b+c))⁻¹ * tensorWordCoeff u w *
      rawOperatorLift24 (atomMoment24 x y z) w) = _
    simp_rw [rawOperatorLift24_atom x y z hs, mul_assoc, ← Finset.mul_sum]
    change (k^(a+b+c))⁻¹ * (∑ w : TensorEntryIndex, tensorWordCoeff u w * tensorAtomEntry w p) = _
    rw [← he]
    unfold paddedWord
    rw [hu]
    simp only [p,Complex.ofReal_mul,mul_pow]
    change (k^(a+b+c))⁻¹ * ((k^a*(x:ℂ)^a)*(k^b*(y:ℂ)^b)*
      (k^c*(z:ℂ)^c)) = (x:ℂ)^a*((y:ℂ)^b*(z:ℂ)^c)
    calc
      _ = ((k^(a+b+c))⁻¹*k^(a+b+c))*((x:ℂ)^a*(y:ℂ)^b*(z:ℂ)^c) := by
        simp only [pow_add]
        ring
      _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hk),one_mul,mul_assoc]

#print axioms exists_monomial_lift24
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Matrix

@[simp] theorem affineAdd_apply (F G : Moment24 →ᵃ[ℝ] ℂ) (m : Moment24) :
    (F+G) m = F m+G m := rfl
@[simp] theorem affineSub_apply (F G : Moment24 →ᵃ[ℝ] ℂ) (m : Moment24) :
    (F-G) m = F m-G m := rfl

set_option maxHeartbeats 8000000 in
theorem rawOperatorLift24_injective : Function.Injective rawOperatorLift24 := by
  classical
  obtain ⟨X100,hX100,aX100⟩ := exists_monomial_lift24 1 0 0 (by norm_num)
  obtain ⟨X010,hX010,aX010⟩ := exists_monomial_lift24 0 1 0 (by norm_num)
  obtain ⟨X001,hX001,aX001⟩ := exists_monomial_lift24 0 0 1 (by norm_num)
  obtain ⟨X110,hX110,aX110⟩ := exists_monomial_lift24 1 1 0 (by norm_num)
  obtain ⟨X101,hX101,aX101⟩ := exists_monomial_lift24 1 0 1 (by norm_num)
  obtain ⟨X011,hX011,aX011⟩ := exists_monomial_lift24 0 1 1 (by norm_num)
  obtain ⟨X111,hX111,aX111⟩ := exists_monomial_lift24 1 1 1 (by norm_num)
  obtain ⟨X200,hX200,aX200⟩ := exists_monomial_lift24 2 0 0 (by norm_num)
  obtain ⟨X000,hX000,aX000⟩ := exists_monomial_lift24 0 0 0 (by norm_num)
  obtain ⟨X300,hX300,aX300⟩ := exists_monomial_lift24 3 0 0 (by norm_num)
  obtain ⟨X210,hX210,aX210⟩ := exists_monomial_lift24 2 1 0 (by norm_num)
  obtain ⟨X201,hX201,aX201⟩ := exists_monomial_lift24 2 0 1 (by norm_num)
  obtain ⟨X310,hX310,aX310⟩ := exists_monomial_lift24 3 1 0 (by norm_num)
  obtain ⟨X301,hX301,aX301⟩ := exists_monomial_lift24 3 0 1 (by norm_num)
  obtain ⟨X211,hX211,aX211⟩ := exists_monomial_lift24 2 1 1 (by norm_num)
  obtain ⟨X020,hX020,aX020⟩ := exists_monomial_lift24 0 2 0 (by norm_num)
  obtain ⟨X120,hX120,aX120⟩ := exists_monomial_lift24 1 2 0 (by norm_num)
  obtain ⟨X030,hX030,aX030⟩ := exists_monomial_lift24 0 3 0 (by norm_num)
  obtain ⟨X021,hX021,aX021⟩ := exists_monomial_lift24 0 2 1 (by norm_num)
  obtain ⟨X130,hX130,aX130⟩ := exists_monomial_lift24 1 3 0 (by norm_num)
  obtain ⟨X121,hX121,aX121⟩ := exists_monomial_lift24 1 2 1 (by norm_num)
  obtain ⟨X031,hX031,aX031⟩ := exists_monomial_lift24 0 3 1 (by norm_num)
  obtain ⟨X400,hX400,aX400⟩ := exists_monomial_lift24 4 0 0 (by norm_num)
  obtain ⟨X220,hX220,aX220⟩ := exists_monomial_lift24 2 2 0 (by norm_num)
  obtain ⟨X040,hX040,aX040⟩ := exists_monomial_lift24 0 4 0 (by norm_num)
  let F : Fin 24 → (Moment24 →ᵃ[ℝ] ℂ) := ![X100,X010,X001,X110,X101,X011,X111,X200-X000,X300-X100,X210-X010,X201-X001,X310-X110,X301-X101,X211-X011,X020-X000,X120-X100,X030-X010,X021-X001,X130-X110,X121-X101,X031-X011,X400-X200-X200+X000,X220-X200-X020+X000,X040-X020-X020+X000]
  have hF (i : Fin 24) : F i = (Complex.ofRealAm.toLinearMap.toAffineMap.comp
      ((LinearMap.proj i : Moment24 →ₗ[ℝ] ℝ).toAffineMap)) := by
    apply affine24_complex_eq_of_sphere
    intro x y z hs
    change F i (atomMoment24 x y z) = ((atomMoment24 x y z i : ℝ) : ℂ)
    fin_cases i <;> simp [F] <;>
      simp only [aX100 x y z hs,aX010 x y z hs,aX001 x y z hs,aX110 x y z hs,aX101 x y z hs,aX011 x y z hs,aX111 x y z hs,aX200 x y z hs,aX000 x y z hs,aX300 x y z hs,aX210 x y z hs,aX201 x y z hs,aX310 x y z hs,aX301 x y z hs,aX211 x y z hs,aX020 x y z hs,aX120 x y z hs,aX030 x y z hs,aX021 x y z hs,aX130 x y z hs,aX121 x y z hs,aX031 x y z hs,aX400 x y z hs,aX220 x y z hs,aX040 x y z hs] <;>
      simp [atomMoment24,q] <;> ring
  intro m n he
  funext i
  have hFe : F i m = F i n := by
    fin_cases i <;> simp [F,hX100 m n he,hX010 m n he,hX001 m n he,hX110 m n he,hX101 m n he,hX011 m n he,hX111 m n he,hX200 m n he,hX000 m n he,hX300 m n he,hX210 m n he,hX201 m n he,hX310 m n he,hX301 m n he,hX211 m n he,hX020 m n he,hX120 m n he,hX030 m n he,hX021 m n he,hX130 m n he,hX121 m n he,hX031 m n he,hX400 m n he,hX220 m n he,hX040 m n he]
  have hm := congrArg (fun g : Moment24 →ᵃ[ℝ] ℂ => g m) (hF i)
  have hn := congrArg (fun g : Moment24 →ᵃ[ℝ] ℂ => g n) (hF i)
  have hc : (m i : ℂ) = (n i : ℂ) := hm.symm.trans (hFe.trans hn)
  exact_mod_cast hc



theorem groupedOperatorLift24_injective (r : ℕ) (h : r≤4) :
    Function.Injective (groupedOperatorLift24 r h) := by
  intro m n he
  apply rawOperatorLift24_injective
  funext w
  rw [← groupedRawEntry_lift24 r h w m,← groupedRawEntry_lift24 r h w n,he]

theorem groupedLift_actualHull_iff_separable (r : ℕ) (hr : r=1 ∨ r=2)
    (h : r≤4) (m : Moment24) :
    m ∈ convexHull ℝ ((fun v : ℝ × ℝ × ℝ =>
      atomMoment24 v.1 v.2.1 v.2.2) '' {v | v.1^2+v.2.1^2+v.2.2^2=3}) ↔
    groupedOperatorLift24 r h m ∈ separableStates (Fin (r+1)) (Fin ((4-r)+1)) :=
  groupedLift_actualHull_iff_separable_of_injective r hr h (groupedOperatorLift24_injective r h) m

#print axioms rawOperatorLift24_injective
#print axioms groupedLift_actualHull_iff_separable
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Matrix

def matrixEntryRealLM {ι : Type*} (p q : ι) : Matrix ι ι ℂ →ₗ[ℝ] ℂ where
  toFun M := M p q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def conjTransposeRealLM (ι : Type*) : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ where
  toFun := Matrix.conjTranspose
  map_add' A B := by ext p q; simp
  map_smul' s A := by ext p q; simp [Complex.real_smul]

theorem groupedOperatorLift24_isHermitian (r : ℕ) (h : r≤4) (m : Moment24) :
    (groupedOperatorLift24 r h m).IsHermitian := by
  change (groupedOperatorLift24 r h m)ᴴ = groupedOperatorLift24 r h m
  ext p q
  let E : Matrix (GroupedIndex r) (GroupedIndex r) ℂ →ₗ[ℝ] ℂ :=
    matrixEntryRealLM p q
  have he : (E.comp (conjTransposeRealLM (GroupedIndex r))).toAffineMap.comp
      (groupedOperatorLift24 r h) = E.toAffineMap.comp (groupedOperatorLift24 r h) := by
    apply affine24_complex_eq_of_sphere
    intro x y z hs
    obtain ⟨a,b,hu,hab⟩ := groupedOperatorLift24_atom r h x y z hs
    change (groupedOperatorLift24 r h (atomMoment24 x y z))ᴴ p q =
      groupedOperatorLift24 r h (atomMoment24 x y z) p q
    rw [hab]
    simp [groupedPowerProjector,rankOne,mul_comm]
  exact congrArg (fun f : Moment24 →ᵃ[ℝ] ℂ => f m) he

#print axioms groupedOperatorLift24_isHermitian
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Matrix

def groupedDegreeIndex (r : ℕ) (h : r≤4) (p : GroupedIndex r) : Fin 5 :=
  ⟨groupedDegree r p,by
    have hp := p.1.isLt
    have hq := p.2.isLt
    unfold groupedDegree
    omega⟩

def degreeIndex0 (i : Fin 5) : GroupedIndex 0 := (0,i)

noncomputable def groupedCompressionWeight (r : ℕ) (hr : r≤4) (p : GroupedIndex r) : ℂ :=
  groupedWeight r p / groupedWeight 0 (degreeIndex0 (groupedDegreeIndex r hr p))

noncomputable def groupedCompressionEntry (r : ℕ) (hr : r≤4) (p q : GroupedIndex r) :
    Matrix (GroupedIndex 0) (GroupedIndex 0) ℂ →ₗ[ℝ] ℂ where
  toFun M :=
    groupedCompressionWeight r hr p *
      M (degreeIndex0 (groupedDegreeIndex r hr p)) (degreeIndex0 (groupedDegreeIndex r hr q)) *
      (starRingEnd ℂ) (groupedCompressionWeight r hr q)
  map_add' A B := by simp [Matrix.add_apply,mul_add,add_mul]
  map_smul' s A := by simp [Matrix.smul_apply,Complex.real_smul]; ring

theorem groupedPowerProjector_compress (r : ℕ) (hr : r≤4) (a b : ℂ)
    (p q : GroupedIndex r) :
    groupedCompressionEntry r hr p q (groupedPowerProjector 0 a b) =
      groupedPowerProjector r a b p q := by
  let p₀ := degreeIndex0 (groupedDegreeIndex r hr p)
  let q₀ := degreeIndex0 (groupedDegreeIndex r hr q)
  have hp : groupedDegree 0 p₀ = groupedDegree r p := by
    simp [p₀,degreeIndex0,groupedDegreeIndex,groupedDegree]
  have hq : groupedDegree 0 q₀ = groupedDegree r q := by
    simp [q₀,degreeIndex0,groupedDegreeIndex,groupedDegree]
  change (groupedWeight r p / groupedWeight 0 p₀) * groupedPowerProjector 0 a b p₀ q₀ *
    (starRingEnd ℂ) (groupedWeight r q / groupedWeight 0 q₀) = _
  simp only [groupedPowerProjector,rankOne,product_power_grade r hr,
    product_power_grade 0 (by decide : 0≤4),hp,hq,map_mul,map_div₀]
  have hp₀ := groupedWeight_ne 0 p₀
  have hq₀ := (map_ne_zero (starRingEnd ℂ)).mpr (groupedWeight_ne 0 q₀)
  field_simp

theorem groupedOperatorLift24_compress (r : ℕ) (h : r≤4) (m : Moment24)
    (p q : GroupedIndex r) :
    groupedCompressionEntry r h p q (groupedOperatorLift24 0 (by decide) m) =
      groupedOperatorLift24 r h m p q := by
  let E : Matrix (GroupedIndex r) (GroupedIndex r) ℂ →ₗ[ℝ] ℂ :=
    matrixEntryRealLM p q
  have he : (groupedCompressionEntry r h p q).toAffineMap.comp
      (groupedOperatorLift24 0 (by decide)) =
      E.toAffineMap.comp (groupedOperatorLift24 r h) := by
    apply affine24_complex_eq_of_sphere
    intro x y z hs
    -- The same projective qubit gives both representations, because each
    -- normalized Bloch entry follows from the independent ungrouped tensor.
    let P := (normalizedBlochScale*x,normalizedBlochScale*y,normalizedBlochScale*z)
    obtain ⟨u,hu,huP⟩ := pauliAtom_is_unit_projector P.1 P.2.1 P.2.2
      (normalizedBlochScale_sphere _ _ _ hs)
    let a := u 0
    let b := u 1
    have heu : (fun i : Fin 2 => if i=0 then a else b)=u := by
      funext i
      fin_cases i <;> simp [a,b]
    have hp : pauliAtom P.1 P.2.1 P.2.2 =
        rankOne (fun i : Fin 2 => if i=0 then a else b) := by rwa [heu]
    have hraw (s : ℕ) (hs' : s≤4) (w : TensorEntryIndex) :
        groupedRawEntry s hs' w (groupedPowerProjector s a b) =
          rawOperatorLift24 (atomMoment24 x y z) w := by
      rw [rawOperatorLift24_atom x y z hs]
      exact groupedRawEntry_of_bloch s hs' w P a b hp
    have hgr (s : ℕ) (hs' : s≤4) :
        groupedOperatorLift24 s hs' (atomMoment24 x y z) = groupedPowerProjector s a b := by
      ext j k
      change rawOperatorLift24 (atomMoment24 x y z) (fullGroupedWord s hs' j k) *
        (groupedWeight s j * (starRingEnd ℂ) (groupedWeight s k)) = _
      rw [← hraw s hs']
      unfold groupedRawEntry
      dsimp only [LinearMap.coe_mk,AddHom.coe_mk]
      rw [splitLetter_fullGroupedWord]
      simp only [groupedBitIndex,splitTensorWeight]
      have hf {n : ℕ} (a b : Fin (n+1)) :
          Prod.fst ∘ (fun i => (weightBits a i,weightBits b i)) = weightBits a := rfl
      have hsnd {n : ℕ} (a b : Fin (n+1)) :
          Prod.snd ∘ (fun i => (weightBits a i,weightBits b i)) = weightBits b := rfl
      simp only [hf,hsnd,weightBits_exact]
      have hpq : groupedWeight s j * (starRingEnd ℂ) (groupedWeight s k) ≠ 0 :=
        mul_ne_zero (groupedWeight_ne s j) ((map_ne_zero (starRingEnd ℂ)).mpr (groupedWeight_ne s k))
      simp only [groupedWeight] at hpq ⊢
      exact div_mul_cancel₀ _ hpq
    change groupedCompressionEntry r h p q (groupedOperatorLift24 0 (by decide)
      (atomMoment24 x y z)) = groupedOperatorLift24 r h (atomMoment24 x y z) p q
    rw [hgr,hgr]
    exact groupedPowerProjector_compress r h a b p q
  exact congrArg (fun f : Moment24 →ᵃ[ℝ] ℂ => f m) he

#print axioms groupedOperatorLift24_compress
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Matrix ComplexOrder Topology
open Filter Set

noncomputable def momentMatrixFourth (m : Moment24) : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => groupedOperatorLift24 0 (by decide) m (degreeIndex0 i) (degreeIndex0 j)

noncomputable def groupedFourthEmbedding (r : ℕ) (h : r≤4) :
    Matrix (GroupedIndex r) (Fin 5) ℂ :=
  fun p i => if i=groupedDegreeIndex r h p then groupedCompressionWeight r h p else 0

theorem groupedFourth_congruence (r : ℕ) (h : r≤4) (m : Moment24) :
    groupedOperatorLift24 r h m =
      groupedFourthEmbedding r h * momentMatrixFourth m *
        (groupedFourthEmbedding r h)ᴴ := by
  ext p q
  rw [← groupedOperatorLift24_compress r h m p q]
  change groupedCompressionWeight r h p *
    momentMatrixFourth m (groupedDegreeIndex r h p) (groupedDegreeIndex r h q) *
    (starRingEnd ℂ) (groupedCompressionWeight r h q) = _
  simp only [Matrix.mul_apply, groupedFourthEmbedding, Matrix.conjTranspose_apply,
    apply_ite star,star_zero,mul_ite,ite_mul,mul_zero,zero_mul]
  simp

theorem groupedFourth_posSemidef (r : ℕ) (h : r≤4) (m : Moment24)
    (hm : (momentMatrixFourth m).PosSemidef) :
    (groupedOperatorLift24 r h m).PosSemidef := by
  rw [groupedFourth_congruence]
  exact hm.mul_mul_conjTranspose_same _

#print axioms groupedFourth_posSemidef
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Matrix

private theorem northMass_pos24 (i : Fin 7) : 0 < northMass i := by
  have hs : (Real.sqrt 3)^2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  have hp : 1 < Real.sqrt (3:ℝ) := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have hz : -1≤(cubeVertex i).2.2 := by fin_cases i <;> norm_num [cubeVertex]
  unfold northMass
  exact div_pos (by linarith) (by positivity)

private theorem cubeVertex_sphere24 (i : Fin 7) :
    (cubeVertex i).1^2+(cubeVertex i).2.1^2+(cubeVertex i).2.2^2=3 := by
  fin_cases i <;> norm_num [cubeVertex]

noncomputable def actualVertexA24 (i : Fin 7) : ℂ := (Real.sqrt (northMass i) : ℂ)
noncomputable def actualVertexB24 (i : Fin 7) : ℂ := actualVertexA24 i * qubitChart i

theorem actualVertex_pauli24 (i : Fin 7) :
    pauliAtom (normalizedBlochScale*(cubeVertex i).1)
      (normalizedBlochScale*(cubeVertex i).2.1) (normalizedBlochScale*(cubeVertex i).2.2) =
      rankOne (fun j : Fin 2 => if j=0 then actualVertexA24 i else actualVertexB24 i) := by
  obtain ⟨hx,hy,hz⟩ := chart_projects_to_bloch i
  let A := Real.sqrt (northMass i)
  have hA : A*A = northMass i := by
    rw [← pow_two]
    exact Real.sq_sqrt (northMass_pos24 i).le
  have hroot : Real.sqrt (3:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1 : (1 + normalizedBlochScale*(cubeVertex i).2.2)/2 = A*A := by
    rw [hA]; unfold normalizedBlochScale northMass; field_simp <;> ring
  have h2 : normalizedBlochScale*(cubeVertex i).1/2 =
      (A*A)*(qubitChart i).re := by
    rw [hA,hx]; unfold normalizedBlochScale; ring
  have h3 : normalizedBlochScale*(cubeVertex i).2.1/2 =
      (A*A)*(qubitChart i).im := by
    rw [hA,hy]; unfold normalizedBlochScale; ring
  have h4 : (1-normalizedBlochScale*(cubeVertex i).2.2)/2 =
      (A*A)*((qubitChart i).re*(qubitChart i).re+(qubitChart i).im*(qubitChart i).im) := by
    rw [hA,← Complex.normSq_apply,hz]; unfold normalizedBlochScale; field_simp <;> ring
  ext j k <;> fin_cases j <;> fin_cases k <;>
    apply Complex.ext <;>
    norm_num [pauliAtom,rankOne,actualVertexA24,actualVertexB24,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;>

    first
    | exact h1
    | linear_combination h2
    | linear_combination -h3
    | linear_combination h3
    | linear_combination h4
    | ring

theorem actualVertex_symPower24 (i : Fin 7) (j : Fin 5) :
    symPower 4 (actualVertexA24 i) (actualVertexB24 i) j = fourthVector i j := by
  have hA : (actualVertexA24 i)^4 = (((northMass i)^2 : ℝ) : ℂ) := by
    unfold actualVertexA24
    rw [show (4:ℕ)=2*2 by decide,pow_mul,← Complex.ofReal_pow,
      Real.sq_sqrt (northMass_pos24 i).le]
    norm_cast
  unfold symPower actualVertexB24 fourthVector
  rw [mul_pow]
  push_cast
  rw [show 4=4-j.val+j.val by omega, pow_add] at hA
  calc
    _ = (↑(Real.sqrt ((4:ℕ).choose j.val)) : ℂ) *
        ((actualVertexA24 i)^(4-j.val) * (actualVertexA24 i)^j.val) * qubitChart i^j.val := by ring
    _ = _ := by rw [hA,Complex.ofReal_pow]; unfold binomialScale; ring

#print axioms actualVertex_pauli24
#print axioms actualVertex_symPower24
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Matrix ComplexOrder Topology
open Filter Set

noncomputable def physicalSevenMoment24 : Moment24 :=
  ∑ i : Fin 7, (1/7 : ℝ) • atomMoment24 (cubeVertex i).1 (cubeVertex i).2.1 (cubeVertex i).2.2

/-- The base point is the exact seven-vertex Gram operator, not an assumed
positive state or an unrelated perturbation model. -/
theorem momentMatrixFourth_of_seven : momentMatrixFourth physicalSevenMoment24 = sevenAtomOperator := by
  let R := fun i : Fin 7 =>
    atomMoment24 (cubeVertex i).1 (cubeVertex i).2.1 (cubeVertex i).2.2
  let w := fun _ : Fin 7 => (1/7 : ℝ)
  let F := groupedOperatorLift24 0 (by decide)
  have hw : ∑ i, w i = 1 := by norm_num [w]
  have ha := Finset.map_affineCombination Finset.univ R w hw F
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw,
      Finset.affineCombination_eq_linear_combination _ _ _ hw] at ha
  change F physicalSevenMoment24 = ∑ i, w i • F (R i) at ha
  have hatom (i : Fin 7) :
      F (R i)=groupedPowerProjector 0 (actualVertexA24 i) (actualVertexB24 i) := by
    ext j k
    change rawOperatorLift24 (R i) (fullGroupedWord 0 (by decide) j k) *
      (groupedWeight 0 j * (starRingEnd ℂ) (groupedWeight 0 k)) = _
    rw [rawOperatorLift24_atom _ _ _ (cubeVertex_sphere24 i),
      ← groupedRawEntry_of_bloch 0 (by decide) _ _ _ _ (actualVertex_pauli24 i)]
    unfold groupedRawEntry
    dsimp only [LinearMap.coe_mk,AddHom.coe_mk]
    rw [splitLetter_fullGroupedWord]
    simp only [groupedBitIndex,splitTensorWeight]
    have hf {n : ℕ} (a b : Fin (n+1)) :
        Prod.fst ∘ (fun i => (weightBits a i,weightBits b i)) = weightBits a := rfl
    have hsnd {n : ℕ} (a b : Fin (n+1)) :
        Prod.snd ∘ (fun i => (weightBits a i,weightBits b i)) = weightBits b := rfl
    simp only [hf,hsnd,weightBits_exact]
    have hpq : groupedWeight 0 j * (starRingEnd ℂ) (groupedWeight 0 k) ≠ 0 :=
      mul_ne_zero (groupedWeight_ne 0 j) ((map_ne_zero (starRingEnd ℂ)).mpr (groupedWeight_ne 0 k))
    simp only [groupedWeight] at hpq ⊢
    exact div_mul_cancel₀ _ hpq
  ext j k
  change F physicalSevenMoment24 (degreeIndex0 j) (degreeIndex0 k) = _
  rw [ha]
  simp only [Matrix.sum_apply,Matrix.smul_apply,hatom,groupedPowerProjector,rankOne,
    productVector,degreeIndex0,actualVertex_symPower24,sevenAtomOperator,Complex.real_smul]
  have hzero (a b : ℂ) : symPower 0 a b (0 : Fin 1) = 1 := by simp [symPower]
  simp only [hzero,one_mul,w,Nat.sub_zero,actualVertex_symPower24]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring

theorem momentMatrixFourth_psd_near (D : Moment24) :
    ∀ᶠ η : ℝ in 𝓝 0, (momentMatrixFourth (physicalSevenMoment24+η • D)).PosSemidef := by
  let Q := fun (η : ℝ) (v : Fin 5 → ℂ) =>
    ((star v) ⬝ᵥ (momentMatrixFourth (physicalSevenMoment24+η • D) *ᵥ v)).re
  have hbase (v : Fin 5 → ℂ) (hv : v ≠ 0) : 0 < Q 0 v := by
    unfold Q
    rw [zero_smul,add_zero,momentMatrixFourth_of_seven]
    convert sevenAtomOperator_pos v hv using 1
    simp [operatorValue, Matrix.mulVec, dotProduct,Finset.mul_sum,mul_assoc,RCLike.star_def]
  have hcont : Continuous (fun t : ℝ × (Fin 5 → ℂ) => Q t.1 t.2) := by
    have hmap : Continuous (groupedOperatorLift24 0 (by decide)) := by
      let F := groupedOperatorLift24 0 (by decide)
      have hf : Continuous F.linear := F.linear.continuous_of_finiteDimensional
      have hEq : (fun m : Moment24 => F m) = fun m => F.linear m+F 0 := by
        funext m
        simpa [vadd_eq_add] using F.map_vadd (0 : Moment24) m
      change Continuous (fun m : Moment24 => F m)
      rw [hEq]
      exact hf.add continuous_const
    have hm : Continuous (fun η : ℝ => momentMatrixFourth (physicalSevenMoment24+η • D)) := by
      have ha := hmap.comp (continuous_const.add (continuous_id.smul continuous_const) :
        Continuous (fun η : ℝ => physicalSevenMoment24+η • D))
      unfold momentMatrixFourth
      exact continuous_pi (fun i => continuous_pi (fun j =>
        (continuous_apply (degreeIndex0 j)).comp ((continuous_apply (degreeIndex0 i)).comp ha)))
    have hq (j k : Fin 5) :
        Continuous (fun t : ℝ × (Fin 5 → ℂ) =>
          momentMatrixFourth (physicalSevenMoment24+t.1 • D) j k) :=
      (continuous_apply k).comp ((continuous_apply j).comp (hm.comp continuous_fst))
    have hv (j : Fin 5) : Continuous (fun t : ℝ × (Fin 5 → ℂ) => t.2 j) :=
      (continuous_apply j).comp continuous_snd
    unfold Q
    simp only [Matrix.mulVec,dotProduct,Pi.star_apply]
    apply Complex.continuous_re.comp
    apply continuous_finset_sum
    intro j _
    apply (Complex.continuous_conj.comp (hv j)).mul
    exact continuous_finset_sum _ fun k _ => (hq j k).mul (hv k)
  let K := Metric.sphere (0 : Fin 5 → ℂ) 1
  have hloc : ∀ v ∈ K, ∀ᶠ t : ℝ × (Fin 5 → ℂ) in 𝓝 ((0 : ℝ),v), 0 < Q t.1 t.2 := by
    intro v hv
    have hv0 : v ≠ 0 := by intro h; simp [K,h] at hv
    exact continuousAt_const.eventually_lt hcont.continuousAt (hbase v hv0)
  have hk : IsCompact K := isCompact_sphere _ _
  filter_upwards [hk.eventually_forall_of_forall_eventually
    (P := fun η v => 0 < Q η v) hloc] with η hh
  let M := momentMatrixFourth (physicalSevenMoment24+η • D)
  have hM : M.IsHermitian := by
    exact funext fun j => funext fun k => congrFun₂
      (groupedOperatorLift24_isHermitian 0 (by decide) (physicalSevenMoment24+η • D))
      (degreeIndex0 j) (degreeIndex0 k)
  refine ⟨hM,?_⟩
  intro v
  by_cases hv : v=0
  · simp [hv]
  let scaleR : ℝ := ‖v‖⁻¹
  have hn : 0<‖v‖ := norm_pos_iff.mpr hv
  have hvK : scaleR • v ∈ K := by
    change dist (scaleR • v) 0 = 1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
    exact inv_mul_cancel₀ hn.ne'
  have hh' := hh (scaleR • v) hvK
  have hscale : Q η (scaleR • v) = scaleR^2 * Q η v := by
    unfold Q
    have hvstar : star (scaleR • v) = scaleR • star v := by
      funext j
      simp [Pi.star_apply, Pi.smul_apply, Complex.real_smul, RCLike.star_def]
    rw [hvstar, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul]
    simp [pow_two, Complex.real_smul, Complex.mul_re]
  rw [hscale] at hh'
  have hreal : 0 ≤ ((star v) ⬝ᵥ (M *ᵥ v)).re :=
    (pos_of_mul_pos_right hh' (sq_nonneg scaleR)).le
  exact RCLike.nonneg_iff.mpr ⟨hreal, hM.im_star_dotProduct_mulVec_self v⟩

#print axioms momentMatrixFourth_of_seven
#print axioms momentMatrixFourth_psd_near
end ChenDokovic


namespace ChenDokovic
open scoped Matrix ComplexOrder Topology
open Filter Set

abbrev ActualEntryIndex24 (r : ℕ) := Bool × GroupedIndex r × GroupedIndex r

def actualEntryRealMap24 (r : ℕ) (i : ActualEntryIndex24 r) :
    Matrix (GroupedIndex r) (GroupedIndex r) ℂ →ₗ[ℝ] ℝ :=
  (if i.1 then Complex.reLm else Complex.imLm).comp
    (matrixEntryRealLM i.2.1 i.2.2)

noncomputable def actualEntryAffine24 (r : ℕ) (h : r≤4) (i : ActualEntryIndex24 r) :
    Moment24 →ᵃ[ℝ] ℝ :=
  (actualEntryRealMap24 r i).toAffineMap.comp (groupedOperatorLift24 r h)

/-- The finite conjunction is interpreted on actual density operators.
Each entry polynomial is in the real and imaginary coordinates of the
same physical matrix; unseen zero pullbacks are removed by a finite subtype. -/
theorem noFinitePolynomialQuantumTests24_from_PSD (r : ℕ) (hr : r=1 ∨ r=2)
    {I : Type} [Finite I] (P : I → MvPolynomial (ActualEntryIndex24 r) ℝ)
    (hPSD : ∀ t s e : ℝ, ∀ᶠ n in 𝓝 (0 : ℝ), 0<n →
      (groupedOperatorLift24 r (by omega) (momentFamily24 t s e n)).PosSemidef)
    (hdescr : ∀ M : Matrix (GroupedIndex r) (GroupedIndex r) ℂ,
      M.PosSemidef → Matrix.trace M=1 →
      (M ∈ separableStates (Fin (r+1)) (Fin ((4-r)+1)) ↔
        ∀ i, 0 ≤ MvPolynomial.eval (fun j => actualEntryRealMap24 r j M) (P i))) : False := by
  have hr4 : r≤4 := by omega
  apply noFinitePolynomialTestsOnMomentSlice (actualEntryAffine24 r hr4) P
  intro t
  apply Filter.Eventually.of_forall
  intro s hs
  apply Filter.Eventually.of_forall
  intro e he
  filter_upwards [hPSD t s e] with n hps hn
  unfold actualAtoms24 normalizedSphere24
  rw [groupedLift_actualHull_iff_separable r hr hr4]
  apply hdescr
  · exact hps hn
  · exact groupedOperatorLift24_trace_one r hr4 _

#print axioms noFinitePolynomialQuantumTests24_from_PSD
end ChenDokovic

namespace ChenDokovic
open scoped Matrix ComplexOrder Topology
open Filter Set

theorem actualMomentFamily_is_physical24 (r : ℕ) (hr : r≤4) (t s e : ℝ) :
    ∀ᶠ n in 𝓝 (0 : ℝ),
      (groupedOperatorLift24 r hr (momentFamily24 t s e n)).PosSemidef := by
  have hbase : physicalSevenMoment24 = baseMoment24 := by
    unfold physicalSevenMoment24 baseMoment24
    rw [Finset.smul_sum]
  filter_upwards [momentMatrixFourth_psd_near
    (directionMoment24 t s + e • (momentMixer24-baseMoment24))] with n h
  apply groupedFourth_posSemidef
  simpa only [momentFamily24,hbase] using h

theorem noFinitePolynomialQuantumTests24 (r : ℕ) (hr : r=1 ∨ r=2)
    {I : Type} [Finite I] (P : I → MvPolynomial (ActualEntryIndex24 r) ℝ)
    (hdescr : ∀ M : Matrix (GroupedIndex r) (GroupedIndex r) ℂ,
      M.PosSemidef → Matrix.trace M=1 →
      (M ∈ separableStates (Fin (r+1)) (Fin ((4-r)+1)) ↔
        ∀ i, 0 ≤ MvPolynomial.eval (fun j => actualEntryRealMap24 r j M) (P i))) : False := by
  apply noFinitePolynomialQuantumTests24_from_PSD r hr P _ hdescr
  intro t s e
  filter_upwards [actualMomentFamily_is_physical24 r (by omega) t s e] with n h _
  exact h

#print axioms noFinitePolynomialQuantumTests24
end ChenDokovic






namespace ChenDokovic
open scoped Matrix BigOperators ComplexOrder

section Corner
variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def prodEmbedding (e : ι ↪ ι') (f : κ ↪ κ') : (ι × κ) ↪ (ι' × κ') where
  toFun p := (e p.1,f p.2)
  inj' := by
    intro i j h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))

noncomputable def zeroLiftVec (e : ι ↪ ι') (u : ι → ℂ) (j : ι') : ℂ :=
  open Classical in ∑ i, if e i=j then u i else 0

@[simp] theorem zeroLiftVec_on (e : ι ↪ ι') (u : ι → ℂ) (i : ι) :
    zeroLiftVec e u (e i)=u i := by
  classical
  simp [zeroLiftVec,e.injective.eq_iff]

theorem zeroLiftVec_off (e : ι ↪ ι') (u : ι → ℂ) (j : ι') (h : j ∉ Set.range e) :
    zeroLiftVec e u j=0 := by
  classical
  simp [zeroLiftVec,show ∀ i, e i ≠ j from fun i hi => h ⟨i,hi⟩]

noncomputable def cornerLift {α β : Type*} [Fintype α] (e : α ↪ β)
    (M : Matrix α α ℂ) : Matrix β β ℂ :=
  open Classical in fun j k => ∑ a, ∑ b, if e a=j ∧ e b=k then M a b else 0

@[simp] theorem cornerLift_on {α β : Type*} [Fintype α] (e : α ↪ β)
    (M : Matrix α α ℂ) (a b : α) : cornerLift e M (e a) (e b)=M a b := by
  classical
  simp [cornerLift,e.injective.eq_iff,ite_and,Finset.sum_ite_irrel]

theorem cornerLift_off_left {α β : Type*} [Fintype α] (e : α ↪ β)
    (M : Matrix α α ℂ) (a b : β) (h : a ∉ Set.range e) : cornerLift e M a b=0 := by
  classical
  simp [cornerLift,show ∀ i, e i ≠ a from fun i hi => h ⟨i,hi⟩]

theorem cornerLift_off_right {α β : Type*} [Fintype α] (e : α ↪ β)
    (M : Matrix α α ℂ) (a b : β) (h : b ∉ Set.range e) : cornerLift e M a b=0 := by
  classical
  simp [cornerLift,show ∀ i, e i ≠ b from fun i hi => h ⟨i,hi⟩]

theorem cornerLift_eq_mul {α β : Type*} [Fintype α] (e : α ↪ β)
    (M : Matrix α α ℂ) :
    let J : Matrix β α ℂ := open Classical in (fun j a => if e a = j then 1 else 0)
    cornerLift e M = J * M * Jᴴ := by
  classical
  dsimp
  ext j k
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,
    Finset.sum_mul,cornerLift]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases ha : e b=j <;> by_cases hb : e a=k <;> simp [ha,hb]

theorem cornerLift_psd {α β : Type*} [Fintype α] [Fintype β] (e : α ↪ β)
    (M : Matrix α α ℂ) (h : M.PosSemidef) : (cornerLift e M).PosSemidef := by
  rw [cornerLift_eq_mul]
  exact h.mul_mul_conjTranspose_same _

theorem sum_corner_diag {α β : Type*} [Fintype α] [Fintype β] (e : α ↪ β)
    (g : β → ℂ) (h : ∀ j ∉ Set.range e, g j=0) :
    ∑ j, g j = ∑ i, g (e i) := by
  classical
  rw [← Finset.sum_map Finset.univ e g]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  exact h j (by simpa [Set.mem_range] using hj)

theorem cornerLift_trace {α β : Type*} [Fintype α] [Fintype β] (e : α ↪ β)
    (M : Matrix α α ℂ) : (cornerLift e M).trace=M.trace := by
  unfold Matrix.trace
  change (∑ j, cornerLift e M j j) = _
  rw [sum_corner_diag e _ (fun j hj => cornerLift_off_left e M j j hj)]
  simp

#print axioms cornerLift_psd
#print axioms cornerLift_trace
end Corner
section CornerSeparability
variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem rankOne_diag_re24 {α : Type*} (u : α → ℂ) (j : α) :
    (rankOne u j j).re = Complex.normSq (u j) := by
  exact congrArg Complex.re (Complex.mul_conj (u j))

theorem offCornerVector {α β D : Type*} [Fintype α] [Fintype D]
    (e : α ↪ β) (M : Matrix α α ℂ) (w : D → ℝ) (v : D → β → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hM : (∑ i, w i • rankOne (v i)) = cornerLift e M)
    (i : D) (hi : 0 < w i) (j : β) (hj : j ∉ Set.range e) : v i j=0 := by
  have h : (∑ k, w k * Complex.normSq (v k j))=0 := by
    have hJ := congrArg (fun N : Matrix β β ℂ => (N j j).re) hM
    rw [show ((fun N : Matrix β β ℂ => (N j j).re) (cornerLift e M)) = 0 by
      dsimp; rw [cornerLift_off_left e M j j hj]; simp] at hJ
    change ((∑ k, w k • rankOne (v k)) j j).re = 0 at hJ
    simpa only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Complex.re_sum,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      rankOne_diag_re24] using hJ
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      mul_nonneg (hw k) (Complex.normSq_nonneg _))).mp h i (Finset.mem_univ i))).resolve_left hi.ne')

theorem local_truncation_unit {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (u : β → ℂ) (h : UnitVector u) (hoff : ∀ j ∉ Set.range e, u j=0) :
    UnitVector (u ∘ e) := by
  classical
  unfold UnitVector at *
  change (∑ i, Complex.normSq (u (e i))) = 1
  rw [← h,← Finset.sum_map Finset.univ e (fun j => Complex.normSq (u j))]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  simp [hoff j (by simpa [Set.mem_range] using hj)]

theorem local_zeroLift_unit {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (u : α → ℂ) (h : UnitVector u) :
    UnitVector (zeroLiftVec e u) := by
  classical
  unfold UnitVector at *
  calc
    _ = ∑ j ∈ Finset.univ.map e, Complex.normSq (zeroLiftVec e u j) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      simp [zeroLiftVec_off e u j (by simpa [Set.mem_range] using hj)]
    _ = 1 := by simpa only [Finset.sum_map,zeroLiftVec_on] using h

theorem cornerLift_rankOne (e : ι ↪ ι') (f : κ ↪ κ') (u : ι → ℂ) (v : κ → ℂ) :
    cornerLift (prodEmbedding e f) (rankOne (productVector u v)) =
      rankOne (productVector (zeroLiftVec e u) (zeroLiftVec f v)) := by
  ext p q
  by_cases hp : p ∈ Set.range (prodEmbedding e f)
  · obtain ⟨a,rfl⟩ := hp
    by_cases hq : q ∈ Set.range (prodEmbedding e f)
    · obtain ⟨b,rfl⟩ := hq
      rw [cornerLift_on]
      change rankOne (productVector u v) a b =
        rankOne (productVector (zeroLiftVec e u) (zeroLiftVec f v)) (e a.1, f a.2) (e b.1, f b.2)
      simp [rankOne,productVector]
    · rw [cornerLift_off_right _ _ _ _ hq]
      have hq' : q.1 ∉ Set.range e ∨ q.2 ∉ Set.range f := by
        by_contra hh
        push_neg at hh
        obtain ⟨i,hi⟩ := hh.1
        obtain ⟨j,hj⟩ := hh.2
        exact hq ⟨(i,j),Prod.ext hi hj⟩
      rcases hq' with hq' | hq' <;> simp [rankOne,productVector,zeroLiftVec_off, hq']
  · rw [cornerLift_off_left _ _ _ _ hp]
    have hp' : p.1 ∉ Set.range e ∨ p.2 ∉ Set.range f := by
      by_contra hh
      push_neg at hh
      obtain ⟨i,hi⟩ := hh.1
      obtain ⟨j,hj⟩ := hh.2
      exact hp ⟨(i,j),Prod.ext hi hj⟩
    rcases hp' with hp' | hp' <;> simp [rankOne,productVector,zeroLiftVec_off, hp']

end CornerSeparability

section CornerHull
variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

noncomputable def cornerLiftLM24 {α β : Type*} [Fintype α] (e : α ↪ β) :
    Matrix α α ℂ →ₗ[ℝ] Matrix β β ℂ where
  toFun := cornerLift e
  map_add' := by
    intro M N
    ext j k
    classical
    unfold cornerLift
    simp only [Matrix.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    split_ifs <;> simp_all
  map_smul' := by
    intro r M
    ext j k
    classical
    unfold cornerLift
    simp only [Matrix.smul_apply,Finset.smul_sum,smul_ite,smul_zero]
    rfl

theorem unitVector_exists_ne_zero24 {a : Type*} [Fintype a] {z : a → ℂ}
    (h : UnitVector z) : ∃ j, z j ≠ 0 := by
  by_contra he
  push_neg at he
  simp [UnitVector,he] at h

theorem cornerLift_separable (e : ι ↪ ι') (f : κ ↪ κ')
    (M : Matrix (ι × κ) (ι × κ) ℂ) :
    cornerLift (prodEmbedding e f) M ∈ separableStates ι' κ' ↔
      M ∈ separableStates ι κ := by
  classical
  constructor
  · intro hM
    unfold separableStates at hM ⊢
    obtain ⟨D,_,w,P,hw,hw1,hP,hsum⟩ := mem_convexHull_iff_exists_fintype.mp hM
    choose u v hu hv hPr using hP
    have hsum' : (∑ i, w i • rankOne (productVector (u i) (v i))) =
        cornerLift (prodEmbedding e f) M := by simpa only [hPr] using hsum
    have hpos (i : D) (hi : 0 < w i) :
        UnitVector (u i ∘ e) ∧ UnitVector (v i ∘ f) := by
      obtain ⟨j,hj⟩ := unitVector_exists_ne_zero24 (z := v i) (hv i)
      obtain ⟨k,hk⟩ := unitVector_exists_ne_zero24 (z := u i) (hu i)
      constructor
      · apply local_truncation_unit e (u i) (hu i)
        intro a ha
        have hoff : (a,j) ∉ Set.range (prodEmbedding e f) := by
          rintro ⟨x,hx⟩
          exact ha ⟨x.1,congrArg Prod.fst hx⟩
        exact (mul_eq_zero.mp (offCornerVector _ _ w _ hw hsum' i hi (a,j) hoff)).resolve_right hj
      · apply local_truncation_unit f (v i) (hv i)
        intro b hb
        have hoff : (k,b) ∉ Set.range (prodEmbedding e f) := by
          rintro ⟨x,hx⟩
          exact hb ⟨x.2,congrArg Prod.snd hx⟩
        exact (mul_eq_zero.mp (offCornerVector _ _ w _ hw hsum' i hi (k,b) hoff)).resolve_left hk
    have hany : ∃ i, 0 < w i := by
      by_contra hn
      push_neg at hn
      have hz (i : D) : w i=0 := le_antisymm (hn i) (hw i)
      simp [hz] at hw1
    obtain ⟨i₀,hi₀⟩ := hany
    let R : D → Matrix (ι × κ) (ι × κ) ℂ :=
      fun i => rankOne (productVector (u i ∘ e) (v i ∘ f))
    let Q i := if 0 < w i then R i else R i₀
    have hQ i : Q i ∈ productProjectors ι κ := by
      by_cases hi : 0<w i
      · exact ⟨u i ∘ e,v i ∘ f,(hpos i hi).1,(hpos i hi).2,if_pos hi⟩
      · exact ⟨u i₀ ∘ e,v i₀ ∘ f,(hpos i₀ hi₀).1,(hpos i₀ hi₀).2,if_neg hi⟩
    refine mem_convexHull_of_exists_fintype w Q hw hw1 hQ ?_
    have hQR : (∑ i, w i • Q i) = ∑ i, w i • R i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : 0 < w i
      · simp [Q,hi]
      · simp [show w i=0 from le_antisymm (le_of_not_gt hi) (hw i)]
    rw [hQR]
    ext p q
    have h := congrArg (fun A : Matrix (ι' × κ') (ι' × κ') ℂ =>
      A (prodEmbedding e f p) (prodEmbedding e f q)) hsum'
    simpa only [Matrix.sum_apply, Matrix.smul_apply,cornerLift_on,
      R,rankOne,productVector,Function.comp_apply,prodEmbedding] using h
  · intro hM
    unfold separableStates at hM ⊢
    obtain ⟨D,_,w,P,hw,hw1,hP,hsum⟩ := mem_convexHull_iff_exists_fintype.mp hM
    let L := cornerLiftLM24 (prodEmbedding e f)
    refine mem_convexHull_of_exists_fintype w (fun i => L (P i)) hw hw1 ?_ ?_
    · intro i
      obtain ⟨u,v,hu,hv,hp⟩ := hP i
      refine ⟨zeroLiftVec e u,zeroLiftVec f v,local_zeroLift_unit e u hu,
        local_zeroLift_unit f v hv,?_⟩
      change cornerLift (prodEmbedding e f) (P i) = _
      rw [hp,cornerLift_rankOne]
    · simpa only [map_sum,map_smul] using congrArg L hsum

#print axioms cornerLift_separable
end CornerHull

section CornerPolynomial
open MvPolynomial
variable {α β : Type*} [Fintype α]

abbrev EntryIndex24 (α : Type*) := Bool × (α × α)

def entryCoord24 (M : Matrix α α ℂ) (j : EntryIndex24 α) : ℝ :=
  if j.1 then (M j.2.1 j.2.2).re else (M j.2.1 j.2.2).im

noncomputable def cornerEntryPolynomial24 (e : α ↪ β) (j : EntryIndex24 β) :
    MvPolynomial (EntryIndex24 α) ℝ :=
  open Classical in
  if h : j.2.1 ∈ Set.range e then
    if k : j.2.2 ∈ Set.range e then X (j.1,(Classical.choose h,Classical.choose k)) else 0
  else 0

theorem cornerEntryPolynomial24_eval (e : α ↪ β) (M : Matrix α α ℂ) (j : EntryIndex24 β) :
    MvPolynomial.eval (entryCoord24 M) (cornerEntryPolynomial24 e j) =
      entryCoord24 (cornerLift e M) j := by
  classical
  unfold cornerEntryPolynomial24
  split_ifs with h k
  · rw [MvPolynomial.eval_X]
    have hp := Classical.choose_spec h
    have hq := Classical.choose_spec k
    unfold entryCoord24
    dsimp only
    have he := (congrArg₂ (cornerLift e M) hp hq).symm.trans (cornerLift_on e M _ _)
    rw [he]
  · simp [entryCoord24,cornerLift_off_right _ _ _ _ k]
  · simp [entryCoord24,cornerLift_off_left _ _ _ _ h]

noncomputable def pullCornerPolynomial24 (e : α ↪ β) :
    MvPolynomial (EntryIndex24 β) ℝ →ₐ[ℝ] MvPolynomial (EntryIndex24 α) ℝ :=
  MvPolynomial.bind₁ (cornerEntryPolynomial24 e)

theorem pullCornerPolynomial24_eval (e : α ↪ β) (M : Matrix α α ℂ)
    (P : MvPolynomial (EntryIndex24 β) ℝ) :
    MvPolynomial.eval (entryCoord24 M) (pullCornerPolynomial24 e P) =
      MvPolynomial.eval (entryCoord24 (cornerLift e M)) P := by
  change MvPolynomial.aeval (entryCoord24 M) (MvPolynomial.bind₁ _ P) = _
  rw [MvPolynomial.aeval_bind₁]
  change MvPolynomial.eval (fun j => MvPolynomial.eval (entryCoord24 M)
      (cornerEntryPolynomial24 e j)) P = _
  simp only [cornerEntryPolynomial24_eval]

def HasFiniteSeparableTests24 (ι κ : Type*) [Fintype ι] [Fintype κ] : Prop :=
  ∃ (N : ℕ) (P : Fin N → MvPolynomial (EntryIndex24 (ι × κ)) ℝ),
    ∀ M : Matrix (ι × κ) (ι × κ) ℂ, M.PosSemidef → M.trace=1 →
      (M ∈ separableStates ι κ ↔ ∀ j, 0 ≤ MvPolynomial.eval (entryCoord24 M) (P j))

theorem hasFiniteSeparableTests_of_corner24 {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    (e : ι ↪ ι') (f : κ ↪ κ') (ht : HasFiniteSeparableTests24 ι' κ') :
    HasFiniteSeparableTests24 ι κ := by
  obtain ⟨N,P,hP⟩ := ht
  let g := prodEmbedding e f
  refine ⟨N,fun j => pullCornerPolynomial24 g (P j),?_⟩
  intro M hps ht
  simp only [pullCornerPolynomial24_eval]
  rw [← cornerLift_separable e f M]
  exact hP (cornerLift g M) (cornerLift_psd g M hps) ((cornerLift_trace g M).trans ht)

#print axioms pullCornerPolynomial24_eval
#print axioms hasFiniteSeparableTests_of_corner24
end CornerPolynomial

section BipartiteSwap
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def bipartiteSwap24 (M : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix (κ × ι) (κ × ι) ℂ :=
  M.submatrix Prod.swap Prod.swap

@[simp] theorem bipartiteSwap24_invol (M : Matrix (ι × κ) (ι × κ) ℂ) :
    bipartiteSwap24 (bipartiteSwap24 M)=M := by
  ext p q
  rfl

theorem bipartiteSwap24_trace (M : Matrix (ι × κ) (ι × κ) ℂ) :
    (bipartiteSwap24 M).trace=M.trace := by
  unfold Matrix.trace
  change (∑ j : κ × ι, M j.swap j.swap) = ∑ j, M j j
  exact Equiv.sum_comp (Equiv.prodComm κ ι) (fun j : ι × κ => M j j)

theorem bipartiteSwap24_separable_forward (M : Matrix (ι × κ) (ι × κ) ℂ)
    (h : M ∈ separableStates ι κ) : bipartiteSwap24 M ∈ separableStates κ ι := by
  classical
  unfold separableStates at h ⊢
  obtain ⟨D,_,w,P,hw,hw1,hP,hs⟩ := mem_convexHull_iff_exists_fintype.mp h
  refine mem_convexHull_of_exists_fintype w (fun j => bipartiteSwap24 (P j)) hw hw1 ?_ ?_
  · intro j
    obtain ⟨u,v,hu,hv,h⟩ := hP j
    refine ⟨v,u,hv,hu,?_⟩
    change bipartiteSwap24 (P j) = _
    rw [h]
    ext a b
    change (u a.2*v a.1) * (starRingEnd ℂ) (u b.2*v b.1) =
      (v a.1*u a.2) * (starRingEnd ℂ) (v b.1*u b.2)
    rw [mul_comm (u a.2),mul_comm (u b.2)]
  · ext p q
    have h := congrFun₂ hs p.swap q.swap
    simpa only [Matrix.sum_apply,Matrix.smul_apply,bipartiteSwap24,Matrix.submatrix_apply] using h

theorem bipartiteSwap24_separable (M : Matrix (ι × κ) (ι × κ) ℂ) :
    bipartiteSwap24 M ∈ separableStates κ ι ↔ M ∈ separableStates ι κ := by
  constructor
  · intro h
    simpa only [bipartiteSwap24_invol] using bipartiteSwap24_separable_forward _ h
  · exact bipartiteSwap24_separable_forward M

theorem hasFiniteSeparableTests_of_swap24 (h : HasFiniteSeparableTests24 κ ι) :
    HasFiniteSeparableTests24 ι κ := by
  obtain ⟨N,P,hP⟩ := h
  let v : EntryIndex24 (κ × ι) → EntryIndex24 (ι × κ) :=
    fun j => (j.1,(j.2.1.swap,j.2.2.swap))
  refine ⟨N,fun j => MvPolynomial.rename v (P j),?_⟩
  intro M hps ht
  simp_rw [MvPolynomial.eval_rename]
  rw [← bipartiteSwap24_separable M]
  have hh : entryCoord24 M ∘ v = entryCoord24 (bipartiteSwap24 M) := rfl
  rw [hh]
  exact hP _ (hps.submatrix Prod.swap) ((bipartiteSwap24_trace M).trans ht)

#print axioms hasFiniteSeparableTests_of_swap24
end BipartiteSwap

end ChenDokovic

namespace ChenDokovic
section DimensionClassification
theorem entryCoord24_eq_actual (r : ℕ)
    (M : Matrix (GroupedIndex r) (GroupedIndex r) ℂ) (j : ActualEntryIndex24 r) :
    entryCoord24 M j = actualEntryRealMap24 r j M := by
  rcases j with ⟨c,j,k⟩
  cases c <;> rfl

theorem minBipartite_hasNoFiniteSeparableTests24 (r : ℕ) (hr : r=1 ∨ r=2) :
    ¬ HasFiniteSeparableTests24 (Fin (r+1)) (Fin ((4-r)+1)) := by
  rintro ⟨N,P,hP⟩
  apply noFinitePolynomialQuantumTests24 r hr P
  intro M hps ht
  have hfun : entryCoord24 M = fun j => actualEntryRealMap24 r j M :=
    funext (entryCoord24_eq_actual r M)
  rw [← hfun]
  exact hP M hps ht

theorem orderedBipartite_hasNoFiniteSeparableTests24
    (m n : ℕ) (hm : 2≤m) (hmn : m≤n) (hlarge : 2 < (m-1)*(n-1)) :
    ¬ HasFiniteSeparableTests24 (Fin m) (Fin n) := by
  intro h
  by_cases hm2 : m=2
  · have hn : 4≤n := by
      subst m
      simp at hlarge
      omega
    apply minBipartite_hasNoFiniteSeparableTests24 1 (Or.inl rfl)
    exact hasFiniteSeparableTests_of_corner24 (Fin.castLEEmb hm) (Fin.castLEEmb hn) h
  · have hm3 : 3≤m := by omega
    have hn3 : 3≤n := by omega
    apply minBipartite_hasNoFiniteSeparableTests24 2 (Or.inr rfl)
    exact hasFiniteSeparableTests_of_corner24 (Fin.castLEEmb hm3) (Fin.castLEEmb hn3) h

#print axioms orderedBipartite_hasNoFiniteSeparableTests24
theorem bipartite_hasNoFiniteSeparableTests24 (m n : ℕ)
    (hlarge : 2 < (m-1)*(n-1)) :
    ¬ HasFiniteSeparableTests24 (Fin m) (Fin n) := by
  intro h
  have hm : 2 ≤ m := by
    by_contra h0
    have hz : m-1=0 := by omega
    simp [hz] at hlarge
  have hn : 2 ≤ n := by
    by_contra h0
    have hz : n-1=0 := by omega
    simp [hz] at hlarge
  rcases le_total m n with hmn | hnm
  · exact orderedBipartite_hasNoFiniteSeparableTests24 m n hm hmn hlarge h
  · exact orderedBipartite_hasNoFiniteSeparableTests24 n m hn hnm
      (by simpa only [Nat.mul_comm] using hlarge) (hasFiniteSeparableTests_of_swap24 h)

#print axioms bipartite_hasNoFiniteSeparableTests24
end DimensionClassification

end ChenDokovic
