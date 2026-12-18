import SylvesterQuantRuns

namespace Sylvester
set_option maxRecDepth 2200
set_option maxHeartbeats 8000000

def casesR12_000 : List Run := [(315854, 1), (315865, 2), (315953, 1), (315964, 1), (315975, 2), (315986, 2), (315997, 2), (316074, 1), (316085, 2), (316096, 2), (316107, 3), (316118, 3), (316129, 1), (316195, 1), (316206, 2), (316217, 3), (316228, 4), (316239, 4), (316250, 3), (316261, 2), (316305, 1), (316316, 2), (316327, 3), (316338, 4), (316349, 5), (316360, 5), (316371, 4), (316382, 3), (316393, 2), (316404, 1), (316426, 1), (316437, 2)]
theorem checkedR12_000 : seen (expandRuns casesR12_000) = true := runs_sound _ (by decide +kernel)
theorem orderR12_000 : certified 315843 316438 (expandRuns casesR12_000) := by unfold certified; decide +kernel
theorem lenR12_000 : (expandRuns casesR12_000).length = 75 := rfl

def casesR12_001 : List Run := [(316448, 3), (316459, 4), (316470, 5), (316481, 6), (316492, 6), (316503, 5), (316514, 4), (316525, 4), (316547, 1), (316558, 2), (316569, 3), (316580, 5), (316591, 6), (316602, 7), (316613, 7), (316624, 7), (316635, 6), (316646, 6), (316668, 1), (316679, 2), (316690, 4), (316701, 5), (316712, 7), (316723, 8), (316734, 9), (316745, 9), (316756, 8), (316767, 8), (317064, 1), (317075, 1), (317086, 1), (317174, 1)]
theorem checkedR12_001 : seen (expandRuns casesR12_001) = true := runs_sound _ (by decide +kernel)
theorem orderR12_001 : certified 316438 317174 (expandRuns casesR12_001) := by unfold certified; decide +kernel
theorem lenR12_001 : (expandRuns casesR12_001).length = 152 := rfl

def casesR12_002 : List Run := [(317185, 1), (317196, 1), (317207, 2), (317218, 1), (317284, 1), (317295, 1), (317306, 2), (317317, 2), (317328, 3), (317339, 2), (317350, 1), (317405, 1), (317416, 1), (317427, 2), (317438, 3), (317449, 3), (317460, 3), (317471, 2), (317482, 1), (317526, 1), (317537, 2), (317548, 3), (317559, 3), (317570, 4), (317581, 4), (317592, 3), (317603, 2), (317614, 1), (317647, 1), (317658, 2), (317669, 3), (317680, 4)]
theorem checkedR12_002 : seen (expandRuns casesR12_002) = true := runs_sound _ (by decide +kernel)
theorem orderR12_002 : certified 317174 317683 (expandRuns casesR12_002) := by unfold certified; decide +kernel
theorem lenR12_002 : (expandRuns casesR12_002).length = 66 := rfl

def casesR12_003 : List Run := [(317691, 5), (317702, 6), (317713, 5), (317724, 4), (317735, 3), (317757, 1), (317768, 2), (317779, 3), (317790, 4), (317801, 5), (317812, 6), (317823, 7), (317834, 6), (317845, 6), (317856, 5), (317878, 1), (317889, 2), (317900, 3), (317911, 4), (317922, 5), (317933, 6), (317944, 7), (317955, 8), (317966, 7), (317977, 7), (317999, 1), (318010, 2), (318021, 3), (318032, 5), (318043, 6), (318054, 7), (318065, 8)]
theorem checkedR12_003 : seen (expandRuns casesR12_003) = true := runs_sound _ (by decide +kernel)
theorem orderR12_003 : certified 317683 318072 (expandRuns casesR12_003) := by unfold certified; decide +kernel
theorem lenR12_003 : (expandRuns casesR12_003).length = 150 := rfl

def casesR12_004 : List Run := [(318076, 9), (318087, 9), (318098, 9), (318406, 1), (318417, 1), (318428, 1), (318505, 1), (318516, 1), (318527, 1), (318538, 2), (318549, 2), (318560, 1), (318626, 1), (318637, 1), (318648, 2), (318659, 2), (318670, 3), (318681, 2), (318692, 1), (318736, 1), (318747, 1), (318758, 2), (318769, 2), (318780, 3), (318791, 3), (318802, 3), (318813, 2), (318824, 1), (318857, 1), (318868, 2), (318879, 2), (318890, 3)]
theorem checkedR12_004 : seen (expandRuns casesR12_004) = true := runs_sound _ (by decide +kernel)
theorem orderR12_004 : certified 318072 318892 (expandRuns casesR12_004) := by unfold certified; decide +kernel
theorem lenR12_004 : (expandRuns casesR12_004).length = 76 := rfl

def casesR12_005 : List Run := [(318901, 4), (318912, 4), (318923, 5), (318934, 4), (318945, 3), (318978, 1), (318989, 2), (319000, 3), (319011, 3), (319022, 4), (319033, 5), (319044, 6), (319055, 5), (319066, 4), (319099, 1), (319110, 2), (319121, 3), (319132, 4), (319143, 5), (319154, 6), (319165, 7), (319176, 6), (319187, 6), (319209, 1), (319220, 2), (319231, 3), (319242, 4), (319253, 5), (319264, 6), (319275, 7), (319286, 8), (319297, 8)]
theorem checkedR12_005 : seen (expandRuns casesR12_005) = true := runs_sound _ (by decide +kernel)
theorem orderR12_005 : certified 318892 319304 (expandRuns casesR12_005) := by unfold certified; decide +kernel
theorem lenR12_005 : (expandRuns casesR12_005).length = 137 := rfl

def casesR12_006 : List Run := [(319308, 7), (319330, 1), (319341, 2), (319352, 3), (319363, 4), (319374, 5), (319385, 6), (319396, 7), (319407, 8), (319418, 9), (319429, 9), (319737, 1), (319748, 1), (319759, 1), (319770, 1), (319847, 1), (319858, 1), (319869, 1), (319880, 2), (319891, 2), (319902, 1), (319957, 1), (319968, 1), (319979, 2), (319990, 2), (320001, 2), (320012, 3), (320023, 2), (320034, 1), (320067, 1), (320078, 1), (320089, 2)]
theorem checkedR12_006 : seen (expandRuns casesR12_006) = true := runs_sound _ (by decide +kernel)
theorem orderR12_006 : certified 319304 320090 (expandRuns casesR12_006) := by unfold certified; decide +kernel
theorem lenR12_006 : (expandRuns casesR12_006).length = 91 := rfl

def casesR12_007 : List Run := [(320100, 2), (320111, 3), (320122, 3), (320133, 4), (320144, 4), (320155, 3), (320188, 1), (320199, 1), (320210, 2), (320221, 3), (320232, 3), (320243, 4), (320254, 4), (320265, 5), (320276, 4), (320309, 1), (320320, 2), (320331, 2), (320342, 3), (320353, 4), (320364, 4), (320375, 5), (320386, 6), (320397, 5), (320430, 1), (320441, 2), (320452, 3), (320463, 4), (320474, 4), (320485, 5), (320496, 6), (320507, 7)]
theorem checkedR12_007 : seen (expandRuns casesR12_007) = true := runs_sound _ (by decide +kernel)
theorem orderR12_007 : certified 320090 320513 (expandRuns casesR12_007) := by unfold certified; decide +kernel
theorem lenR12_007 : (expandRuns casesR12_007).length = 110 := rfl

def casesR12_008 : List Run := [(320518, 7), (320551, 1), (320562, 2), (320573, 3), (320584, 4), (320595, 5), (320606, 6), (320617, 7), (320628, 8), (320639, 8), (320661, 1), (320672, 2), (320683, 3), (320694, 4), (320705, 5), (320716, 6), (320727, 7), (320738, 8), (320749, 9), (320760, 9), (321079, 1), (321090, 1), (321101, 1), (321112, 1), (321178, 1), (321189, 1), (321200, 1), (321211, 1), (321222, 2), (321233, 2), (321244, 1), (321288, 1)]
theorem checkedR12_008 : seen (expandRuns casesR12_008) = true := runs_sound _ (by decide +kernel)
theorem orderR12_008 : certified 320513 321288 (expandRuns casesR12_008) := by unfold certified; decide +kernel
theorem lenR12_008 : (expandRuns casesR12_008).length = 119 := rfl

def casesR12_009 : List Run := [(321299, 1), (321310, 1), (321321, 2), (321332, 2), (321343, 2), (321354, 3), (321365, 3), (321409, 1), (321420, 1), (321431, 2), (321442, 2), (321453, 3), (321464, 3), (321475, 4), (321486, 4), (321519, 1), (321530, 1), (321541, 2), (321552, 2), (321563, 3), (321574, 3), (321585, 4), (321596, 4), (321607, 5), (321640, 1), (321651, 1), (321662, 2), (321673, 3), (321684, 3), (321695, 4), (321706, 5), (321717, 5)]
theorem checkedR12_009 : seen (expandRuns casesR12_009) = true := runs_sound _ (by decide +kernel)
theorem orderR12_009 : certified 321288 321721 (expandRuns casesR12_009) := by unfold certified; decide +kernel
theorem lenR12_009 : (expandRuns casesR12_009).length = 83 := rfl

def casesR12_010 : List Run := [(321728, 6), (321761, 1), (321772, 2), (321783, 2), (321794, 3), (321805, 4), (321816, 5), (321827, 5), (321838, 6), (321849, 7), (321882, 1), (321893, 2), (321904, 3), (321915, 4), (321926, 4), (321937, 5), (321948, 6), (321959, 7), (321970, 8), (322003, 1), (322014, 2), (322025, 3), (322036, 4), (322047, 5), (322058, 6), (322069, 7), (322080, 8), (322091, 9), (350361, 1), (350372, 1), (350383, 1), (350394, 1)]
theorem checkedR12_010 : seen (expandRuns casesR12_010) = true := runs_sound _ (by decide +kernel)
theorem orderR12_010 : certified 321721 350394 (expandRuns casesR12_010) := by unfold certified; decide +kernel
theorem lenR12_010 : (expandRuns casesR12_010).length = 130 := rfl

def casesR12_011 : List Run := [(350405, 1), (358314, 1), (358325, 1), (358336, 1), (359656, 1), (359667, 1), (359678, 1), (359689, 1), (360987, 1), (360998, 1), (361009, 1), (361020, 1), (361031, 1), (361042, 1), (361097, 1), (361108, 1), (361119, 1), (361130, 2), (361141, 2), (361152, 2), (361163, 2), (361174, 2), (362329, 1), (362340, 1), (362351, 1), (362362, 1), (362373, 1), (362384, 1), (362428, 1), (362439, 1), (362450, 1), (362461, 2)]
theorem checkedR12_011 : seen (expandRuns casesR12_011) = true := runs_sound _ (by decide +kernel)
theorem orderR12_011 : certified 350394 362462 (expandRuns casesR12_011) := by unfold certified; decide +kernel
theorem lenR12_011 : (expandRuns casesR12_011).length = 38 := rfl

def casesR12_012 : List Run := [(362472, 2), (362483, 2), (362494, 2), (362505, 2), (362549, 1), (362560, 1), (362571, 2), (362582, 2), (362593, 3), (362604, 3), (362615, 3), (362626, 4), (363660, 1), (363671, 1), (363682, 1), (363693, 1), (363704, 1), (363715, 1), (363770, 1), (363781, 1), (363792, 1), (363803, 2), (363814, 2), (363825, 2), (363836, 2), (363880, 1), (363891, 1), (363902, 2), (363913, 2), (363924, 2), (363935, 3), (363946, 3)]
theorem checkedR12_012 : seen (expandRuns casesR12_012) = true := runs_sound _ (by decide +kernel)
theorem orderR12_012 : certified 362462 363948 (expandRuns casesR12_012) := by unfold certified; decide +kernel
theorem lenR12_012 : (expandRuns casesR12_012).length = 58 := rfl

def casesR12_013 : List Run := [(363957, 3), (365002, 1), (365013, 1), (365024, 1), (365035, 1), (365046, 1), (365101, 1), (365112, 1), (365123, 1), (365134, 1), (365145, 2), (365156, 2), (365167, 2), (365211, 1), (365222, 1), (365233, 1), (365244, 2), (365255, 2), (365266, 2), (365277, 3), (365288, 3), (365332, 1), (365343, 1), (365354, 2), (365365, 2), (365376, 3), (365387, 3), (365398, 4), (365409, 4), (371624, 1), (372955, 1), (372966, 1)]
theorem checkedR12_013 : seen (expandRuns casesR12_013) = true := runs_sound _ (by decide +kernel)
theorem orderR12_013 : certified 363948 372966 (expandRuns casesR12_013) := by unfold certified; decide +kernel
theorem lenR12_013 : (expandRuns casesR12_013).length = 56 := rfl

def casesR12_014 : List Run := [(373065, 1), (373076, 1), (373087, 2), (373098, 2), (373109, 1), (373120, 1), (374297, 1), (374308, 1), (374319, 1), (374407, 1), (374418, 1), (374429, 2), (374440, 2), (374451, 2), (374462, 1), (374473, 1), (374484, 1), (374517, 1), (374528, 1), (374539, 2), (374550, 2), (374561, 3), (374572, 3), (374583, 3), (374594, 3), (374605, 3), (375628, 1), (375639, 1), (375650, 1), (375661, 1), (375738, 1), (375749, 1)]
theorem checkedR12_014 : seen (expandRuns casesR12_014) = true := runs_sound _ (by decide +kernel)
theorem orderR12_014 : certified 372966 375749 (expandRuns casesR12_014) := by unfold certified; decide +kernel
theorem lenR12_014 : (expandRuns casesR12_014).length = 49 := rfl

def casesR12_015 : List Run := [(375760, 1), (375771, 2), (375782, 2), (375793, 2), (375804, 2), (375815, 1), (375848, 1), (375859, 1), (375870, 2), (375881, 2), (375892, 3), (375903, 3), (375914, 3), (375925, 3), (375936, 3), (375969, 1), (375980, 1), (375991, 2), (376002, 3), (376013, 3), (376024, 4), (376035, 4), (376046, 5), (376057, 5), (376970, 1), (376981, 1), (376992, 1), (377003, 1), (377014, 1), (377069, 1), (377080, 1), (377091, 1)]
theorem checkedR12_015 : seen (expandRuns casesR12_015) = true := runs_sound _ (by decide +kernel)
theorem orderR12_015 : certified 375749 377091 (expandRuns casesR12_015) := by unfold certified; decide +kernel
theorem lenR12_015 : (expandRuns casesR12_015).length = 67 := rfl

def casesR12_016 : List Run := [(377102, 2), (377113, 2), (377124, 2), (377135, 2), (377146, 2), (377190, 1), (377201, 1), (377212, 2), (377223, 2), (377234, 3), (377245, 3), (377256, 3), (377267, 3), (377300, 1), (377311, 1), (377322, 2), (377333, 2), (377344, 3), (377355, 3), (377366, 4), (377377, 4), (377388, 5), (377421, 1), (377432, 2), (377443, 2), (377454, 3), (377465, 4), (377476, 4), (377487, 5), (377498, 5), (377509, 6), (378301, 1)]
theorem checkedR12_016 : seen (expandRuns casesR12_016) = true := runs_sound _ (by decide +kernel)
theorem orderR12_016 : certified 377091 378301 (expandRuns casesR12_016) := by unfold certified; decide +kernel
theorem lenR12_016 : (expandRuns casesR12_016).length = 86 := rfl

def casesR12_017 : List Run := [(378312, 1), (378323, 1), (378334, 1), (378345, 1), (378356, 1), (378411, 1), (378422, 1), (378433, 1), (378444, 2), (378455, 2), (378466, 2), (378477, 2), (378521, 1), (378532, 1), (378543, 2), (378554, 2), (378565, 2), (378576, 3), (378587, 3), (378598, 3), (378631, 1), (378642, 1), (378653, 2), (378664, 2), (378675, 3), (378686, 3), (378697, 4), (378708, 4), (378719, 4), (378752, 1), (378763, 1), (378774, 2)]
theorem checkedR12_017 : seen (expandRuns casesR12_017) = true := runs_sound _ (by decide +kernel)
theorem orderR12_017 : certified 378301 378775 (expandRuns casesR12_017) := by unfold certified; decide +kernel
theorem lenR12_017 : (expandRuns casesR12_017).length = 61 := rfl

def casesR12_018 : List Run := [(378785, 3), (378796, 3), (378807, 4), (378818, 4), (378829, 5), (378840, 5), (378873, 1), (378884, 2), (378895, 2), (378906, 3), (378917, 4), (378928, 4), (378939, 5), (378950, 6), (378961, 6), (379643, 1), (379654, 1), (379665, 1), (379676, 1), (379687, 1), (379742, 1), (379753, 1), (379764, 1), (379775, 1), (379786, 2), (379797, 2), (379808, 2), (379852, 1), (379863, 1), (379874, 1), (379885, 2), (379896, 2)]
theorem checkedR12_018 : seen (expandRuns casesR12_018) = true := runs_sound _ (by decide +kernel)
theorem orderR12_018 : certified 378775 379897 (expandRuns casesR12_018) := by unfold certified; decide +kernel
theorem lenR12_018 : (expandRuns casesR12_018).length = 79 := rfl

def casesR12_019 : List Run := [(379907, 2), (379918, 3), (379929, 3), (379973, 1), (379984, 1), (379995, 2), (380006, 2), (380017, 3), (380028, 3), (380039, 4), (380050, 4), (380083, 1), (380094, 1), (380105, 2), (380116, 2), (380127, 3), (380138, 3), (380149, 4), (380160, 4), (380171, 5), (380204, 1), (380215, 1), (380226, 2), (380237, 3), (380248, 3), (380259, 4), (380270, 5), (380281, 5), (380292, 6), (380325, 1), (380336, 2), (380347, 2)]
theorem checkedR12_019 : seen (expandRuns casesR12_019) = true := runs_sound _ (by decide +kernel)
theorem orderR12_019 : certified 379897 380348 (expandRuns casesR12_019) := by unfold certified; decide +kernel
theorem lenR12_019 : (expandRuns casesR12_019).length = 88 := rfl

def casesR12_020 : List Run := [(380358, 3), (380369, 4), (380380, 5), (380391, 5), (380402, 6), (380413, 7), (386265, 1), (386375, 1), (386386, 1), (386496, 1), (386507, 2), (386518, 2), (386529, 1), (387596, 1), (387607, 1), (387706, 1), (387717, 1), (387728, 2), (387739, 1), (387827, 1), (387838, 2), (387849, 2), (387860, 3), (387871, 2), (387882, 2), (387893, 1), (387904, 1), (387948, 1), (387959, 2), (387970, 3), (387981, 4), (387992, 4)]
theorem checkedR12_020 : seen (expandRuns casesR12_020) = true := runs_sound _ (by decide +kernel)
theorem orderR12_020 : certified 380348 387995 (expandRuns casesR12_020) := by unfold certified; decide +kernel
theorem lenR12_020 : (expandRuns casesR12_020).length = 74 := rfl

def casesR12_021 : List Run := [(388003, 4), (388014, 4), (388025, 4), (388036, 4), (388938, 1), (388949, 1), (389048, 1), (389059, 1), (389070, 2), (389081, 2), (389092, 1), (389158, 1), (389169, 1), (389180, 2), (389191, 2), (389202, 3), (389213, 3), (389224, 2), (389235, 2), (389246, 2), (389279, 1), (389290, 2), (389301, 2), (389312, 3), (389323, 4), (389334, 4), (389345, 4), (389356, 4), (389367, 4), (389400, 1), (389411, 2), (389422, 3)]
theorem checkedR12_021 : seen (expandRuns casesR12_021) = true := runs_sound _ (by decide +kernel)
theorem orderR12_021 : certified 387995 389424 (expandRuns casesR12_021) := by unfold certified; decide +kernel
theorem lenR12_021 : (expandRuns casesR12_021).length = 77 := rfl

def casesR12_022 : List Run := [(389433, 4), (389444, 5), (389455, 5), (389466, 6), (389477, 6), (389488, 6), (390269, 1), (390280, 1), (390291, 1), (390302, 1), (390379, 1), (390390, 1), (390401, 1), (390412, 2), (390423, 2), (390434, 1), (390445, 1), (390489, 1), (390500, 1), (390511, 2), (390522, 2), (390533, 3), (390544, 3), (390555, 3), (390566, 3), (390577, 2), (390610, 1), (390621, 1), (390632, 2), (390643, 3), (390654, 3), (390665, 4)]
theorem checkedR12_022 : seen (expandRuns casesR12_022) = true := runs_sound _ (by decide +kernel)
theorem orderR12_022 : certified 389424 390668 (expandRuns casesR12_022) := by unfold certified; decide +kernel
theorem lenR12_022 : (expandRuns casesR12_022).length = 79 := rfl

def casesR12_023 : List Run := [(390676, 4), (390687, 4), (390698, 4), (390731, 1), (390742, 2), (390753, 3), (390764, 3), (390775, 4), (390786, 5), (390797, 5), (390808, 6), (390819, 6), (390852, 1), (390863, 2), (390874, 3), (390885, 4), (390896, 5), (390907, 6), (390918, 6), (390929, 7), (390940, 7), (390962, 1), (390973, 2), (390984, 3), (390995, 4), (391006, 5), (391017, 6), (391028, 7), (391039, 7), (391050, 8), (391061, 8), (391611, 1)]
theorem checkedR12_023 : seen (expandRuns casesR12_023) = true := runs_sound _ (by decide +kernel)
theorem orderR12_023 : certified 390668 391611 (expandRuns casesR12_023) := by unfold certified; decide +kernel
theorem lenR12_023 : (expandRuns casesR12_023).length = 140 := rfl

def chunkR12 : List Nat := ((((expandRuns casesR12_000 ++ (expandRuns casesR12_001 ++ expandRuns casesR12_002)) ++ (expandRuns casesR12_003 ++ (expandRuns casesR12_004 ++ expandRuns casesR12_005))) ++ ((expandRuns casesR12_006 ++ (expandRuns casesR12_007 ++ expandRuns casesR12_008)) ++ (expandRuns casesR12_009 ++ (expandRuns casesR12_010 ++ expandRuns casesR12_011)))) ++ (((expandRuns casesR12_012 ++ (expandRuns casesR12_013 ++ expandRuns casesR12_014)) ++ (expandRuns casesR12_015 ++ (expandRuns casesR12_016 ++ expandRuns casesR12_017))) ++ ((expandRuns casesR12_018 ++ (expandRuns casesR12_019 ++ expandRuns casesR12_020)) ++ (expandRuns casesR12_021 ++ (expandRuns casesR12_022 ++ expandRuns casesR12_023)))))
theorem chunkSoundR12 : seen chunkR12 = true :=
  (seen_append (seen_append (seen_append (seen_append checkedR12_000 (seen_append checkedR12_001 checkedR12_002)) (seen_append checkedR12_003 (seen_append checkedR12_004 checkedR12_005))) (seen_append (seen_append checkedR12_006 (seen_append checkedR12_007 checkedR12_008)) (seen_append checkedR12_009 (seen_append checkedR12_010 checkedR12_011)))) (seen_append (seen_append (seen_append checkedR12_012 (seen_append checkedR12_013 checkedR12_014)) (seen_append checkedR12_015 (seen_append checkedR12_016 checkedR12_017))) (seen_append (seen_append checkedR12_018 (seen_append checkedR12_019 checkedR12_020)) (seen_append checkedR12_021 (seen_append checkedR12_022 checkedR12_023)))))
theorem chunkOrderR12 : certified 315843 391611 chunkR12 :=
  (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR12_000 (certified_append (by decide) (by decide) orderR12_001 orderR12_002)) (certified_append (by decide) (by decide) orderR12_003 (certified_append (by decide) (by decide) orderR12_004 orderR12_005))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR12_006 (certified_append (by decide) (by decide) orderR12_007 orderR12_008)) (certified_append (by decide) (by decide) orderR12_009 (certified_append (by decide) (by decide) orderR12_010 orderR12_011)))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR12_012 (certified_append (by decide) (by decide) orderR12_013 orderR12_014)) (certified_append (by decide) (by decide) orderR12_015 (certified_append (by decide) (by decide) orderR12_016 orderR12_017))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR12_018 (certified_append (by decide) (by decide) orderR12_019 orderR12_020)) (certified_append (by decide) (by decide) orderR12_021 (certified_append (by decide) (by decide) orderR12_022 orderR12_023)))))
theorem chunkLenR12 : chunkR12.length = 2141 := by
  simp only [chunkR12,List.length_append,lenR12_000,lenR12_001,lenR12_002,lenR12_003,lenR12_004,lenR12_005,lenR12_006,lenR12_007,lenR12_008,lenR12_009,lenR12_010,lenR12_011,lenR12_012,lenR12_013,lenR12_014,lenR12_015,lenR12_016,lenR12_017,lenR12_018,lenR12_019,lenR12_020,lenR12_021,lenR12_022,lenR12_023]
end Sylvester
