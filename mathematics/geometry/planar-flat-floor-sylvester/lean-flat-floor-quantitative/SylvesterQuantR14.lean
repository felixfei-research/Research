import SylvesterQuantRuns

namespace Sylvester
set_option maxRecDepth 2200
set_option maxHeartbeats 8000000

def casesR14_000 : List Run := [(419936, 3), (419947, 4), (419958, 3), (419969, 3), (419980, 2), (420013, 1), (420024, 2), (420035, 3), (420046, 3), (420057, 4), (420068, 5), (420079, 5), (420090, 5), (420101, 4), (420134, 1), (420145, 2), (420156, 3), (420167, 4), (420178, 5), (420189, 6), (420200, 6), (420211, 6), (420222, 6), (420244, 1), (420255, 2), (420266, 3), (420277, 4), (420288, 5), (420299, 6), (420310, 7), (420321, 7), (420332, 8)]
theorem checkedR14_000 : seen (expandRuns casesR14_000) = true := runs_sound _ (by decide +kernel)
theorem orderR14_000 : certified 419927 420339 (expandRuns casesR14_000) := by unfold certified; decide +kernel
theorem lenR14_000 : (expandRuns casesR14_000).length = 129 := rfl

def casesR14_001 : List Run := [(420343, 8), (420365, 1), (420376, 2), (420387, 3), (420398, 4), (420409, 5), (420420, 6), (420431, 7), (420442, 8), (420453, 9), (420464, 9), (420486, 1), (420497, 2), (420508, 3), (420519, 5), (420530, 6), (420541, 7), (420552, 8), (420563, 9), (420574, 10), (420585, 10), (420893, 1), (420904, 1), (420915, 1), (420992, 1), (421003, 1), (421014, 1), (421025, 2), (421036, 2), (421047, 2), (421058, 1), (421113, 1)]
theorem checkedR14_001 : seen (expandRuns casesR14_001) = true := runs_sound _ (by decide +kernel)
theorem orderR14_001 : certified 420339 421113 (expandRuns casesR14_001) := by unfold certified; decide +kernel
theorem lenR14_001 : (expandRuns casesR14_001).length = 137 := rfl

def casesR14_002 : List Run := [(421124, 1), (421135, 2), (421146, 2), (421157, 3), (421168, 3), (421179, 2), (421190, 2), (421223, 1), (421234, 1), (421245, 2), (421256, 2), (421267, 3), (421278, 3), (421289, 4), (421300, 4), (421311, 3), (421344, 1), (421355, 2), (421366, 2), (421377, 3), (421388, 4), (421399, 4), (421410, 5), (421421, 5), (421432, 5), (421465, 1), (421476, 2), (421487, 3), (421498, 3), (421509, 4), (421520, 5), (421531, 6)]
theorem checkedR14_002 : seen (expandRuns casesR14_002) = true := runs_sound _ (by decide +kernel)
theorem orderR14_002 : certified 421113 421536 (expandRuns casesR14_002) := by unfold certified; decide +kernel
theorem lenR14_002 : (expandRuns casesR14_002).length = 93 := rfl

def casesR14_003 : List Run := [(421542, 6), (421553, 6), (421586, 1), (421597, 2), (421608, 3), (421619, 4), (421630, 5), (421641, 6), (421652, 7), (421663, 7), (421674, 8), (421696, 1), (421707, 2), (421718, 3), (421729, 4), (421740, 5), (421751, 6), (421762, 7), (421773, 8), (421784, 8), (421795, 9), (421817, 1), (421828, 2), (421839, 3), (421850, 4), (421861, 5), (421872, 6), (421883, 7), (421894, 8), (421905, 9), (421916, 10), (422224, 1)]
theorem checkedR14_003 : seen (expandRuns casesR14_003) = true := runs_sound _ (by decide +kernel)
theorem orderR14_003 : certified 421536 422224 (expandRuns casesR14_003) := by unfold certified; decide +kernel
theorem lenR14_003 : (expandRuns casesR14_003).length = 164 := rfl

def casesR14_004 : List Run := [(422235, 1), (422246, 1), (422257, 1), (422268, 1), (422334, 1), (422345, 1), (422356, 1), (422367, 2), (422378, 2), (422389, 2), (422400, 1), (422444, 1), (422455, 1), (422466, 2), (422477, 2), (422488, 2), (422499, 3), (422510, 3), (422521, 2), (422554, 1), (422565, 1), (422576, 2), (422587, 2), (422598, 3), (422609, 3), (422620, 4), (422631, 4), (422642, 4), (422675, 1), (422686, 1), (422697, 2), (422708, 3)]
theorem checkedR14_004 : seen (expandRuns casesR14_004) = true := runs_sound _ (by decide +kernel)
theorem orderR14_004 : certified 422224 422710 (expandRuns casesR14_004) := by unfold certified; decide +kernel
theorem lenR14_004 : (expandRuns casesR14_004).length = 61 := rfl

def casesR14_005 : List Run := [(422719, 3), (422730, 4), (422741, 4), (422752, 5), (422763, 5), (422796, 1), (422807, 2), (422818, 2), (422829, 3), (422840, 4), (422851, 4), (422862, 5), (422873, 6), (422884, 6), (422917, 1), (422928, 2), (422939, 3), (422950, 4), (422961, 4), (422972, 5), (422983, 6), (422994, 7), (423005, 7), (423038, 1), (423049, 2), (423060, 3), (423071, 4), (423082, 5), (423093, 6), (423104, 7), (423115, 8), (423126, 8)]
theorem checkedR14_005 : seen (expandRuns casesR14_005) = true := runs_sound _ (by decide +kernel)
theorem orderR14_005 : certified 422710 423133 (expandRuns casesR14_005) := by unfold certified; decide +kernel
theorem lenR14_005 : (expandRuns casesR14_005).length = 137 := rfl

def casesR14_006 : List Run := [(423148, 1), (423159, 2), (423170, 3), (423181, 4), (423192, 5), (423203, 6), (423214, 7), (423225, 8), (423236, 9), (423247, 9), (423566, 1), (423577, 1), (423588, 1), (423599, 1), (423610, 1), (423665, 1), (423676, 1), (423687, 1), (423698, 1), (423709, 2), (423720, 2), (423731, 2), (423775, 1), (423786, 1), (423797, 1), (423808, 2), (423819, 2), (423830, 2), (423841, 3), (423852, 3), (423896, 1), (423907, 1)]
theorem checkedR14_006 : seen (expandRuns casesR14_006) = true := runs_sound _ (by decide +kernel)
theorem orderR14_006 : certified 423133 423907 (expandRuns casesR14_006) := by unfold certified; decide +kernel
theorem lenR14_006 : (expandRuns casesR14_006).length = 86 := rfl

def casesR14_007 : List Run := [(423918, 2), (423929, 2), (423940, 3), (423951, 3), (423962, 4), (423973, 4), (424006, 1), (424017, 1), (424028, 2), (424039, 2), (424050, 3), (424061, 3), (424072, 4), (424083, 4), (424094, 5), (424127, 1), (424138, 1), (424149, 2), (424160, 3), (424171, 3), (424182, 4), (424193, 5), (424204, 5), (424215, 6), (424248, 1), (424259, 2), (424270, 2), (424281, 3), (424292, 4), (424303, 5), (424314, 5), (424325, 6)]
theorem checkedR14_007 : seen (expandRuns casesR14_007) = true := runs_sound _ (by decide +kernel)
theorem orderR14_007 : certified 423907 424330 (expandRuns casesR14_007) := by unfold certified; decide +kernel
theorem lenR14_007 : (expandRuns casesR14_007).length = 101 := rfl

def casesR14_008 : List Run := [(424336, 7), (424369, 1), (424380, 2), (424391, 3), (424402, 4), (424413, 4), (424424, 5), (424435, 6), (424446, 7), (424457, 8), (424490, 1), (424501, 2), (424512, 3), (424523, 4), (424534, 5), (424545, 6), (424556, 7), (424567, 8), (424578, 9), (429077, 1), (429198, 1), (430188, 1), (430298, 1), (430309, 1), (430419, 1), (430430, 2), (430529, 1), (430540, 2), (430551, 3), (430562, 1), (430650, 1), (430661, 2)]
theorem checkedR14_008 : seen (expandRuns casesR14_008) = true := runs_sound _ (by decide +kernel)
theorem orderR14_008 : certified 424330 430662 (expandRuns casesR14_008) := by unfold certified; decide +kernel
theorem lenR14_008 : (expandRuns casesR14_008).length = 110 := rfl

def casesR14_009 : List Run := [(430672, 3), (430683, 3), (430694, 1), (430771, 1), (430782, 2), (430793, 4), (430804, 5), (430815, 4), (430826, 3), (430837, 2), (430848, 1), (430892, 1), (430903, 3), (430914, 4), (430925, 6), (430936, 7), (430947, 7), (430958, 7), (430969, 7), (430980, 7), (430991, 7), (431519, 1), (431530, 1), (431629, 1), (431640, 1), (431651, 2), (431750, 1), (431761, 2), (431772, 2), (431783, 1), (431871, 1), (431882, 2)]
theorem checkedR14_009 : seen (expandRuns casesR14_009) = true := runs_sound _ (by decide +kernel)
theorem orderR14_009 : certified 430662 431883 (expandRuns casesR14_009) := by unfold certified; decide +kernel
theorem lenR14_009 : (expandRuns casesR14_009).length = 100 := rfl

def casesR14_010 : List Run := [(431893, 3), (431904, 3), (431915, 1), (431981, 1), (431992, 2), (432003, 3), (432014, 4), (432025, 4), (432036, 3), (432047, 2), (432058, 1), (432102, 1), (432113, 2), (432124, 3), (432135, 4), (432146, 5), (432157, 5), (432168, 5), (432179, 4), (432190, 4), (432201, 3), (432223, 1), (432234, 2), (432245, 4), (432256, 5), (432267, 6), (432278, 7), (432289, 7), (432300, 7), (432311, 7), (432322, 7), (432344, 1)]
theorem checkedR14_010 : seen (expandRuns casesR14_010) = true := runs_sound _ (by decide +kernel)
theorem orderR14_010 : certified 431883 432344 (expandRuns casesR14_010) := by unfold certified; decide +kernel
theorem lenR14_010 : (expandRuns casesR14_010).length = 117 := rfl

def casesR14_011 : List Run := [(432355, 3), (432366, 4), (432377, 6), (432388, 7), (432399, 8), (432410, 9), (432421, 9), (432432, 9), (432443, 9), (432465, 1), (432476, 3), (432487, 5), (432498, 6), (432509, 8), (432520, 9), (432531, 10), (432542, 10), (432553, 11), (432564, 11), (432861, 1), (432872, 1), (432971, 1), (432982, 1), (432993, 2), (433004, 1), (433081, 1), (433092, 1), (433103, 2), (433114, 2), (433125, 2), (433136, 1), (433202, 1)]
theorem checkedR14_011 : seen (expandRuns casesR14_011) = true := runs_sound _ (by decide +kernel)
theorem orderR14_011 : certified 432344 433202 (expandRuns casesR14_011) := by unfold certified; decide +kernel
theorem lenR14_011 : (expandRuns casesR14_011).length = 155 := rfl

def casesR14_012 : List Run := [(433213, 2), (433224, 2), (433235, 3), (433246, 3), (433257, 2), (433268, 1), (433323, 1), (433334, 2), (433345, 3), (433356, 4), (433367, 5), (433378, 4), (433389, 3), (433400, 3), (433411, 2), (433433, 1), (433444, 2), (433455, 3), (433466, 4), (433477, 5), (433488, 6), (433499, 6), (433510, 5), (433521, 5), (433532, 5), (433554, 1), (433565, 2), (433576, 3), (433587, 4), (433598, 5), (433609, 6), (433620, 7)]
theorem checkedR14_012 : seen (expandRuns casesR14_012) = true := runs_sound _ (by decide +kernel)
theorem orderR14_012 : certified 433202 433626 (expandRuns casesR14_012) := by unfold certified; decide +kernel
theorem lenR14_012 : (expandRuns casesR14_012).length = 110 := rfl

def casesR14_013 : List Run := [(433631, 7), (433642, 7), (433653, 7), (433675, 1), (433686, 2), (433697, 3), (433708, 5), (433719, 6), (433730, 7), (433741, 8), (433752, 9), (433763, 9), (433774, 9), (433796, 1), (433807, 2), (433818, 4), (433829, 5), (433840, 7), (433851, 8), (433862, 9), (433873, 10), (433884, 10), (433895, 11), (434192, 1), (434203, 1), (434214, 1), (434302, 1), (434313, 1), (434324, 1), (434335, 2), (434346, 1), (434412, 1)]
theorem checkedR14_013 : seen (expandRuns casesR14_013) = true := runs_sound _ (by decide +kernel)
theorem orderR14_013 : certified 433626 434412 (expandRuns casesR14_013) := by unfold certified; decide +kernel
theorem lenR14_013 : (expandRuns casesR14_013).length = 157 := rfl

def casesR14_014 : List Run := [(434423, 1), (434434, 2), (434445, 2), (434456, 3), (434467, 2), (434478, 1), (434533, 1), (434544, 1), (434555, 2), (434566, 3), (434577, 3), (434588, 4), (434599, 3), (434610, 2), (434621, 1), (434654, 1), (434665, 2), (434676, 3), (434687, 3), (434698, 4), (434709, 5), (434720, 4), (434731, 4), (434742, 3), (434775, 1), (434786, 2), (434797, 3), (434808, 4), (434819, 5), (434830, 6), (434841, 6), (434852, 6)]
theorem checkedR14_014 : seen (expandRuns casesR14_014) = true := runs_sound _ (by decide +kernel)
theorem orderR14_014 : certified 434412 434857 (expandRuns casesR14_014) := by unfold certified; decide +kernel
theorem lenR14_014 : (expandRuns casesR14_014).length = 93 := rfl

def casesR14_015 : List Run := [(434863, 5), (434885, 1), (434896, 2), (434907, 3), (434918, 4), (434929, 5), (434940, 6), (434951, 7), (434962, 7), (434973, 7), (434984, 7), (435006, 1), (435017, 2), (435028, 3), (435039, 4), (435050, 5), (435061, 6), (435072, 7), (435083, 8), (435094, 9), (435105, 9), (435127, 1), (435138, 2), (435149, 3), (435160, 5), (435171, 6), (435182, 7), (435193, 8), (435204, 9), (435215, 10), (435226, 10), (435534, 1)]
theorem checkedR14_015 : seen (expandRuns casesR14_015) = true := runs_sound _ (by decide +kernel)
theorem orderR14_015 : certified 434857 435534 (expandRuns casesR14_015) := by unfold certified; decide +kernel
theorem lenR14_015 : (expandRuns casesR14_015).length = 170 := rfl

def casesR14_016 : List Run := [(435545, 1), (435556, 1), (435633, 1), (435644, 1), (435655, 1), (435666, 2), (435677, 2), (435688, 1), (435754, 1), (435765, 1), (435776, 2), (435787, 2), (435798, 3), (435809, 3), (435820, 2), (435831, 1), (435864, 1), (435875, 1), (435886, 2), (435897, 2), (435908, 3), (435919, 3), (435930, 4), (435941, 3), (435952, 3), (435985, 1), (435996, 2), (436007, 2), (436018, 3), (436029, 4), (436040, 4), (436051, 5)]
theorem checkedR14_016 : seen (expandRuns casesR14_016) = true := runs_sound _ (by decide +kernel)
theorem orderR14_016 : certified 435534 436055 (expandRuns casesR14_016) := by unfold certified; decide +kernel
theorem lenR14_016 : (expandRuns casesR14_016).length = 68 := rfl

def casesR14_017 : List Run := [(436062, 5), (436073, 4), (436106, 1), (436117, 2), (436128, 3), (436139, 3), (436150, 4), (436161, 5), (436172, 6), (436183, 6), (436194, 6), (436227, 1), (436238, 2), (436249, 3), (436260, 4), (436271, 5), (436282, 6), (436293, 7), (436304, 7), (436315, 7), (436337, 1), (436348, 2), (436359, 3), (436370, 4), (436381, 5), (436392, 6), (436403, 7), (436414, 8), (436425, 8), (436436, 9), (436458, 1), (436469, 2)]
theorem checkedR14_017 : seen (expandRuns casesR14_017) = true := runs_sound _ (by decide +kernel)
theorem orderR14_017 : certified 436055 436470 (expandRuns casesR14_017) := by unfold certified; decide +kernel
theorem lenR14_017 : (expandRuns casesR14_017).length = 143 := rfl

def casesR14_018 : List Run := [(436480, 3), (436491, 4), (436502, 5), (436513, 6), (436524, 7), (436535, 8), (436546, 9), (436557, 10), (436865, 1), (436876, 1), (436887, 1), (436898, 1), (436975, 1), (436986, 1), (436997, 1), (437008, 2), (437019, 2), (437030, 2), (437041, 1), (437085, 1), (437096, 1), (437107, 2), (437118, 2), (437129, 2), (437140, 3), (437151, 3), (437162, 2), (437195, 1), (437206, 1), (437217, 2), (437228, 2), (437239, 3)]
theorem checkedR14_018 : seen (expandRuns casesR14_018) = true := runs_sound _ (by decide +kernel)
theorem orderR14_018 : certified 436470 437241 (expandRuns casesR14_018) := by unfold certified; decide +kernel
theorem lenR14_018 : (expandRuns casesR14_018).length = 91 := rfl

def casesR14_019 : List Run := [(437250, 3), (437261, 4), (437272, 4), (437283, 3), (437316, 1), (437327, 1), (437338, 2), (437349, 3), (437360, 3), (437371, 4), (437382, 4), (437393, 5), (437404, 5), (437437, 1), (437448, 2), (437459, 2), (437470, 3), (437481, 4), (437492, 4), (437503, 5), (437514, 6), (437525, 6), (437558, 1), (437569, 2), (437580, 3), (437591, 4), (437602, 4), (437613, 5), (437624, 6), (437635, 7), (437646, 7), (437679, 1)]
theorem checkedR14_019 : seen (expandRuns casesR14_019) = true := runs_sound _ (by decide +kernel)
theorem orderR14_019 : certified 437241 437679 (expandRuns casesR14_019) := by unfold certified; decide +kernel
theorem lenR14_019 : (expandRuns casesR14_019).length = 115 := rfl

def casesR14_020 : List Run := [(437690, 2), (437701, 3), (437712, 4), (437723, 5), (437734, 6), (437745, 7), (437756, 8), (437767, 8), (437789, 1), (437800, 2), (437811, 3), (437822, 4), (437833, 5), (437844, 6), (437855, 7), (437866, 8), (437877, 9), (437888, 9), (438207, 1), (438218, 1), (438229, 1), (438240, 1), (438251, 1), (438306, 1), (438317, 1), (438328, 1), (438339, 1), (438350, 2), (438361, 2), (438372, 2), (438416, 1), (438427, 1)]
theorem checkedR14_020 : seen (expandRuns casesR14_020) = true := runs_sound _ (by decide +kernel)
theorem orderR14_020 : certified 437679 438427 (expandRuns casesR14_020) := by unfold certified; decide +kernel
theorem lenR14_020 : (expandRuns casesR14_020).length = 114 := rfl

def casesR14_021 : List Run := [(438438, 1), (438449, 2), (438460, 2), (438471, 2), (438482, 3), (438493, 3), (438537, 1), (438548, 1), (438559, 2), (438570, 2), (438581, 3), (438592, 3), (438603, 4), (438614, 4), (438647, 1), (438658, 1), (438669, 2), (438680, 2), (438691, 3), (438702, 3), (438713, 4), (438724, 4), (438735, 5), (438768, 1), (438779, 1), (438790, 2), (438801, 3), (438812, 3), (438823, 4), (438834, 5), (438845, 5), (438856, 6)]
theorem checkedR14_021 : seen (expandRuns casesR14_021) = true := runs_sound _ (by decide +kernel)
theorem orderR14_021 : certified 438427 438861 (expandRuns casesR14_021) := by unfold certified; decide +kernel
theorem lenR14_021 : (expandRuns casesR14_021).length = 88 := rfl

def casesR14_022 : List Run := [(438889, 1), (438900, 2), (438911, 2), (438922, 3), (438933, 4), (438944, 5), (438955, 5), (438966, 6), (438977, 7), (439010, 1), (439021, 2), (439032, 3), (439043, 4), (439054, 4), (439065, 5), (439076, 6), (439087, 7), (439098, 8), (439131, 1), (439142, 2), (439153, 3), (439164, 4), (439175, 5), (439186, 6), (439197, 7), (439208, 8), (439219, 9), (443718, 1), (443839, 1), (443960, 1), (444829, 1), (444939, 1)]
theorem checkedR14_022 : seen (expandRuns casesR14_022) = true := runs_sound _ (by decide +kernel)
theorem orderR14_022 : certified 438861 444939 (expandRuns casesR14_022) := by unfold certified; decide +kernel
theorem lenR14_022 : (expandRuns casesR14_022).length = 125 := rfl

def casesR14_023 : List Run := [(444950, 1), (445060, 1), (445071, 2), (445170, 1), (445181, 2), (445192, 3), (445291, 1), (445302, 2), (445313, 3), (445324, 2), (445412, 1), (445423, 2), (445434, 4), (445445, 4), (445456, 2), (445533, 1), (445544, 3), (445555, 4), (445566, 6), (445577, 5), (445588, 4), (445599, 3), (445610, 2), (445621, 1), (445654, 1), (445665, 3), (445676, 5), (445687, 7), (445698, 8), (445709, 8), (445720, 8), (445731, 8)]
theorem checkedR14_023 : seen (expandRuns casesR14_023) = true := runs_sound _ (by decide +kernel)
theorem orderR14_023 : certified 444939 445738 (expandRuns casesR14_023) := by unfold certified; decide +kernel
theorem lenR14_023 : (expandRuns casesR14_023).length = 108 := rfl

def chunkR14 : List Nat := ((((expandRuns casesR14_000 ++ (expandRuns casesR14_001 ++ expandRuns casesR14_002)) ++ (expandRuns casesR14_003 ++ (expandRuns casesR14_004 ++ expandRuns casesR14_005))) ++ ((expandRuns casesR14_006 ++ (expandRuns casesR14_007 ++ expandRuns casesR14_008)) ++ (expandRuns casesR14_009 ++ (expandRuns casesR14_010 ++ expandRuns casesR14_011)))) ++ (((expandRuns casesR14_012 ++ (expandRuns casesR14_013 ++ expandRuns casesR14_014)) ++ (expandRuns casesR14_015 ++ (expandRuns casesR14_016 ++ expandRuns casesR14_017))) ++ ((expandRuns casesR14_018 ++ (expandRuns casesR14_019 ++ expandRuns casesR14_020)) ++ (expandRuns casesR14_021 ++ (expandRuns casesR14_022 ++ expandRuns casesR14_023)))))
theorem chunkSoundR14 : seen chunkR14 = true :=
  (seen_append (seen_append (seen_append (seen_append checkedR14_000 (seen_append checkedR14_001 checkedR14_002)) (seen_append checkedR14_003 (seen_append checkedR14_004 checkedR14_005))) (seen_append (seen_append checkedR14_006 (seen_append checkedR14_007 checkedR14_008)) (seen_append checkedR14_009 (seen_append checkedR14_010 checkedR14_011)))) (seen_append (seen_append (seen_append checkedR14_012 (seen_append checkedR14_013 checkedR14_014)) (seen_append checkedR14_015 (seen_append checkedR14_016 checkedR14_017))) (seen_append (seen_append checkedR14_018 (seen_append checkedR14_019 checkedR14_020)) (seen_append checkedR14_021 (seen_append checkedR14_022 checkedR14_023)))))
theorem chunkOrderR14 : certified 419927 445738 chunkR14 :=
  (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR14_000 (certified_append (by decide) (by decide) orderR14_001 orderR14_002)) (certified_append (by decide) (by decide) orderR14_003 (certified_append (by decide) (by decide) orderR14_004 orderR14_005))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR14_006 (certified_append (by decide) (by decide) orderR14_007 orderR14_008)) (certified_append (by decide) (by decide) orderR14_009 (certified_append (by decide) (by decide) orderR14_010 orderR14_011)))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR14_012 (certified_append (by decide) (by decide) orderR14_013 orderR14_014)) (certified_append (by decide) (by decide) orderR14_015 (certified_append (by decide) (by decide) orderR14_016 orderR14_017))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR14_018 (certified_append (by decide) (by decide) orderR14_019 orderR14_020)) (certified_append (by decide) (by decide) orderR14_021 (certified_append (by decide) (by decide) orderR14_022 orderR14_023)))))
theorem chunkLenR14 : chunkR14.length = 2772 := by
  simp only [chunkR14,List.length_append,lenR14_000,lenR14_001,lenR14_002,lenR14_003,lenR14_004,lenR14_005,lenR14_006,lenR14_007,lenR14_008,lenR14_009,lenR14_010,lenR14_011,lenR14_012,lenR14_013,lenR14_014,lenR14_015,lenR14_016,lenR14_017,lenR14_018,lenR14_019,lenR14_020,lenR14_021,lenR14_022,lenR14_023]
end Sylvester
