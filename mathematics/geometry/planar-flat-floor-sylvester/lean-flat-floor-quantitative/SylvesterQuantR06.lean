import SylvesterQuantRuns

namespace Sylvester
set_option maxRecDepth 2200
set_option maxHeartbeats 8000000

def casesR06_000 : List Run := [(141955, 1), (141966, 2), (141977, 3), (141988, 4), (141999, 5), (142010, 6), (142021, 5), (142032, 5), (142043, 4), (142065, 1), (142076, 2), (142087, 3), (142098, 4), (142109, 5), (142120, 6), (142131, 7), (142142, 7), (142153, 6), (142164, 6), (142186, 1), (142197, 2), (142208, 3), (142219, 4), (142230, 5), (142241, 6), (142252, 7), (142263, 8), (142274, 8), (142285, 8), (142307, 1), (142318, 2), (142329, 3)]
theorem checkedR06_000 : seen (expandRuns casesR06_000) = true := runs_sound _ (by decide +kernel)
theorem orderR06_000 : certified 141924 142331 (expandRuns casesR06_000) := by unfold certified; decide +kernel
theorem lenR06_000 : (expandRuns casesR06_000).length = 140 := rfl

def casesR06_001 : List Run := [(142340, 5), (142351, 6), (142362, 7), (142373, 8), (142384, 9), (142395, 9), (142406, 9), (142714, 1), (142725, 1), (142736, 1), (142813, 1), (142824, 1), (142835, 1), (142846, 2), (142857, 2), (142868, 1), (142934, 1), (142945, 1), (142956, 2), (142967, 2), (142978, 3), (142989, 3), (143000, 2), (143011, 1), (143044, 1), (143055, 1), (143066, 2), (143077, 2), (143088, 3), (143099, 3), (143110, 4), (143121, 3)]
theorem checkedR06_001 : seen (expandRuns casesR06_001) = true := runs_sound _ (by decide +kernel)
theorem orderR06_001 : certified 142331 143123 (expandRuns casesR06_001) := by unfold certified; decide +kernel
theorem lenR06_001 : (expandRuns casesR06_001).length = 98 := rfl

def casesR06_002 : List Run := [(143132, 2), (143165, 1), (143176, 2), (143187, 2), (143198, 3), (143209, 4), (143220, 4), (143231, 5), (143242, 4), (143253, 4), (143286, 1), (143297, 2), (143308, 3), (143319, 3), (143330, 4), (143341, 5), (143352, 6), (143363, 6), (143374, 5), (143407, 1), (143418, 2), (143429, 3), (143440, 4), (143451, 5), (143462, 6), (143473, 7), (143484, 7), (143495, 7), (143517, 1), (143528, 2), (143539, 3), (143550, 4)]
theorem checkedR06_002 : seen (expandRuns casesR06_002) = true := runs_sound _ (by decide +kernel)
theorem orderR06_002 : certified 143123 143553 (expandRuns casesR06_002) := by unfold certified; decide +kernel
theorem lenR06_002 : (expandRuns casesR06_002).length = 118 := rfl

def casesR06_003 : List Run := [(143561, 5), (143572, 6), (143583, 7), (143594, 8), (143605, 8), (143616, 8), (143638, 1), (143649, 2), (143660, 3), (143671, 4), (143682, 5), (143693, 6), (143704, 7), (143715, 8), (143726, 9), (143737, 9), (144045, 1), (144056, 1), (144067, 1), (144078, 1), (144155, 1), (144166, 1), (144177, 1), (144188, 2), (144199, 2), (144210, 2), (144221, 1), (144265, 1), (144276, 1), (144287, 2), (144298, 2), (144309, 2)]
theorem checkedR06_003 : seen (expandRuns casesR06_003) = true := runs_sound _ (by decide +kernel)
theorem orderR06_003 : certified 143553 144310 (expandRuns casesR06_003) := by unfold certified; decide +kernel
theorem lenR06_003 : (expandRuns casesR06_003).length = 118 := rfl

def casesR06_004 : List Run := [(144320, 3), (144331, 3), (144342, 2), (144375, 1), (144386, 1), (144397, 2), (144408, 2), (144419, 3), (144430, 3), (144441, 4), (144452, 4), (144463, 3), (144496, 1), (144507, 1), (144518, 2), (144529, 3), (144540, 3), (144551, 4), (144562, 4), (144573, 5), (144584, 4), (144617, 1), (144628, 2), (144639, 2), (144650, 3), (144661, 4), (144672, 4), (144683, 5), (144694, 6), (144705, 6), (144738, 1), (144749, 2)]
theorem checkedR06_004 : seen (expandRuns casesR06_004) = true := runs_sound _ (by decide +kernel)
theorem orderR06_004 : certified 144310 144750 (expandRuns casesR06_004) := by unfold certified; decide +kernel
theorem lenR06_004 : (expandRuns casesR06_004).length = 94 := rfl

def casesR06_005 : List Run := [(144760, 3), (144771, 4), (144782, 4), (144793, 5), (144804, 6), (144815, 7), (144826, 7), (144859, 1), (144870, 2), (144881, 3), (144892, 4), (144903, 5), (144914, 6), (144925, 7), (144936, 8), (144947, 8), (144969, 1), (144980, 2), (144991, 3), (145002, 4), (145013, 5), (145024, 6), (145035, 7), (145046, 8), (145057, 9), (145068, 9), (145387, 1), (145398, 1), (145409, 1), (145420, 1), (145431, 1), (145486, 1)]
theorem checkedR06_005 : seen (expandRuns casesR06_005) = true := runs_sound _ (by decide +kernel)
theorem orderR06_005 : certified 144750 145486 (expandRuns casesR06_005) := by unfold certified; decide +kernel
theorem lenR06_005 : (expandRuns casesR06_005).length = 140 := rfl

def casesR06_006 : List Run := [(145497, 1), (145508, 1), (145519, 1), (145530, 2), (145541, 2), (145552, 2), (145596, 1), (145607, 1), (145618, 1), (145629, 2), (145640, 2), (145651, 2), (145662, 3), (145673, 3), (145717, 1), (145728, 1), (145739, 2), (145750, 2), (145761, 3), (145772, 3), (145783, 4), (145794, 4), (145827, 1), (145838, 1), (145849, 2), (145860, 2), (145871, 3), (145882, 3), (145893, 4), (145904, 4), (145915, 5), (145948, 1)]
theorem checkedR06_006 : seen (expandRuns casesR06_006) = true := runs_sound _ (by decide +kernel)
theorem orderR06_006 : certified 145486 145948 (expandRuns casesR06_006) := by unfold certified; decide +kernel
theorem lenR06_006 : (expandRuns casesR06_006).length = 70 := rfl

def casesR06_007 : List Run := [(145959, 1), (145970, 2), (145981, 3), (145992, 3), (146003, 4), (146014, 5), (146025, 5), (146036, 6), (146069, 1), (146080, 2), (146091, 2), (146102, 3), (146113, 4), (146124, 5), (146135, 5), (146146, 6), (146157, 7), (146190, 1), (146201, 2), (146212, 3), (146223, 4), (146234, 4), (146245, 5), (146256, 6), (146267, 7), (146278, 8), (146311, 1), (146322, 2), (146333, 3), (146344, 4), (146355, 5), (146366, 6)]
theorem checkedR06_007 : seen (expandRuns casesR06_007) = true := runs_sound _ (by decide +kernel)
theorem orderR06_007 : certified 145948 146371 (expandRuns casesR06_007) := by unfold certified; decide +kernel
theorem lenR06_007 : (expandRuns casesR06_007).length = 125 := rfl

def casesR06_008 : List Run := [(146377, 7), (146388, 8), (146399, 9), (149446, 1), (149567, 1), (149688, 1), (149809, 2), (149930, 2), (149941, 2), (150051, 2), (150062, 4), (150073, 1), (150172, 3), (150183, 6), (150194, 4), (150205, 2), (150293, 3), (150304, 6), (150315, 7), (150326, 6), (150337, 5), (150348, 4), (150359, 3), (150370, 2), (150381, 1), (150667, 1), (150788, 1), (150898, 1), (150909, 2), (151019, 1), (151030, 2), (151041, 1)]
theorem checkedR06_008 : seen (expandRuns casesR06_008) = true := runs_sound _ (by decide +kernel)
theorem orderR06_008 : certified 146371 151041 (expandRuns casesR06_008) := by unfold certified; decide +kernel
theorem lenR06_008 : (expandRuns casesR06_008).length = 101 := rfl

def casesR06_009 : List Run := [(151140, 1), (151151, 3), (151162, 3), (151261, 1), (151272, 3), (151283, 4), (151294, 2), (151382, 2), (151393, 4), (151404, 6), (151415, 4), (151426, 3), (151437, 1), (151503, 2), (151514, 4), (151525, 6), (151536, 6), (151547, 5), (151558, 4), (151569, 3), (151580, 2), (151591, 1), (151624, 2), (151635, 5), (151646, 7), (151657, 8), (151668, 8), (151679, 7), (151690, 7), (151701, 6), (151712, 6), (151723, 5)]
theorem checkedR06_009 : seen (expandRuns casesR06_009) = true := runs_sound _ (by decide +kernel)
theorem orderR06_009 : certified 151041 151727 (expandRuns casesR06_009) := by unfold certified; decide +kernel
theorem lenR06_009 : (expandRuns casesR06_009).length = 131 := rfl

def casesR06_010 : List Run := [(152009, 1), (152119, 1), (152130, 1), (152240, 1), (152251, 2), (152262, 1), (152350, 1), (152361, 2), (152372, 3), (152383, 2), (152471, 1), (152482, 2), (152493, 3), (152504, 4), (152515, 2), (152592, 1), (152603, 2), (152614, 4), (152625, 5), (152636, 4), (152647, 2), (152658, 1), (152713, 1), (152724, 3), (152735, 4), (152746, 6), (152757, 5), (152768, 4), (152779, 3), (152790, 2), (152801, 1), (152834, 1)]
theorem checkedR06_010 : seen (expandRuns casesR06_010) = true := runs_sound _ (by decide +kernel)
theorem orderR06_010 : certified 151727 152834 (expandRuns casesR06_010) := by unfold certified; decide +kernel
theorem lenR06_010 : (expandRuns casesR06_010).length = 76 := rfl

def casesR06_011 : List Run := [(152845, 3), (152856, 5), (152867, 7), (152878, 7), (152889, 6), (152900, 6), (152911, 5), (152922, 4), (152933, 4), (152955, 2), (152966, 4), (152977, 6), (152988, 8), (152999, 9), (153010, 8), (153021, 8), (153032, 8), (153043, 7), (153054, 7), (153340, 1), (153351, 1), (153450, 1), (153461, 1), (153472, 2), (153571, 1), (153582, 2), (153593, 2), (153604, 2), (153692, 1), (153703, 2), (153714, 3), (153725, 3)]
theorem checkedR06_011 : seen (expandRuns casesR06_011) = true := runs_sound _ (by decide +kernel)
theorem orderR06_011 : certified 152834 153727 (expandRuns casesR06_011) := by unfold certified; decide +kernel
theorem lenR06_011 : (expandRuns casesR06_011).length = 136 := rfl

def casesR06_012 : List Run := [(153736, 1), (153802, 1), (153813, 2), (153824, 3), (153835, 4), (153846, 4), (153857, 3), (153868, 2), (153923, 1), (153934, 2), (153945, 3), (153956, 4), (153967, 5), (153978, 4), (153989, 3), (154000, 2), (154011, 1), (154044, 1), (154055, 2), (154066, 4), (154077, 5), (154088, 6), (154099, 6), (154110, 5), (154121, 4), (154132, 4), (154143, 3), (154165, 1), (154176, 3), (154187, 4), (154198, 6), (154209, 7)]
theorem checkedR06_012 : seen (expandRuns casesR06_012) = true := runs_sound _ (by decide +kernel)
theorem orderR06_012 : certified 153727 154215 (expandRuns casesR06_012) := by unfold certified; decide +kernel
theorem lenR06_012 : (expandRuns casesR06_012).length = 106 := rfl

def casesR06_013 : List Run := [(154220, 7), (154231, 7), (154242, 6), (154253, 6), (154264, 5), (154286, 1), (154297, 3), (154308, 5), (154319, 6), (154330, 8), (154341, 9), (154352, 9), (154363, 8), (154374, 8), (154385, 8), (154682, 1), (154693, 1), (154792, 1), (154803, 1), (154814, 2), (154825, 1), (154902, 1), (154913, 1), (154924, 2), (154935, 2), (154946, 2), (154957, 1), (155023, 1), (155034, 2), (155045, 2), (155056, 3), (155067, 3)]
theorem checkedR06_013 : seen (expandRuns casesR06_013) = true := runs_sound _ (by decide +kernel)
theorem orderR06_013 : certified 154215 155069 (expandRuns casesR06_013) := by unfold certified; decide +kernel
theorem lenR06_013 : (expandRuns casesR06_013).length = 123 := rfl

def casesR06_014 : List Run := [(155078, 2), (155089, 1), (155144, 1), (155155, 2), (155166, 3), (155177, 4), (155188, 4), (155199, 3), (155210, 2), (155221, 1), (155254, 1), (155265, 2), (155276, 3), (155287, 4), (155298, 5), (155309, 6), (155320, 5), (155331, 4), (155342, 3), (155353, 2), (155375, 1), (155386, 2), (155397, 3), (155408, 4), (155419, 5), (155430, 6), (155441, 6), (155452, 6), (155463, 5), (155474, 4), (155496, 1), (155507, 2)]
theorem checkedR06_014 : seen (expandRuns casesR06_014) = true := runs_sound _ (by decide +kernel)
theorem orderR06_014 : certified 155069 155508 (expandRuns casesR06_014) := by unfold certified; decide +kernel
theorem lenR06_014 : (expandRuns casesR06_014).length = 103 := rfl

def casesR06_015 : List Run := [(155518, 3), (155529, 5), (155540, 6), (155551, 7), (155562, 8), (155573, 7), (155584, 7), (155595, 6), (155617, 1), (155628, 2), (155639, 4), (155650, 5), (155661, 7), (155672, 8), (155683, 9), (155694, 9), (155705, 9), (155716, 8), (156013, 1), (156024, 1), (156035, 1), (156123, 1), (156134, 1), (156145, 1), (156156, 2), (156167, 1), (156233, 1), (156244, 1), (156255, 2), (156266, 2), (156277, 3), (156288, 2)]
theorem checkedR06_015 : seen (expandRuns casesR06_015) = true := runs_sound _ (by decide +kernel)
theorem orderR06_015 : certified 155508 156289 (expandRuns casesR06_015) := by unfold certified; decide +kernel
theorem lenR06_015 : (expandRuns casesR06_015).length = 131 := rfl

def casesR06_016 : List Run := [(156299, 1), (156354, 1), (156365, 1), (156376, 2), (156387, 3), (156398, 3), (156409, 3), (156420, 2), (156431, 1), (156475, 1), (156486, 2), (156497, 3), (156508, 3), (156519, 4), (156530, 5), (156541, 4), (156552, 3), (156563, 2), (156596, 1), (156607, 2), (156618, 3), (156629, 4), (156640, 5), (156651, 6), (156662, 5), (156673, 4), (156684, 4), (156706, 1), (156717, 2), (156728, 3), (156739, 4), (156750, 5)]
theorem checkedR06_016 : seen (expandRuns casesR06_016) = true := runs_sound _ (by decide +kernel)
theorem orderR06_016 : certified 156289 156754 (expandRuns casesR06_016) := by unfold certified; decide +kernel
theorem lenR06_016 : (expandRuns casesR06_016).length = 93 := rfl

def casesR06_017 : List Run := [(156761, 6), (156772, 7), (156783, 6), (156794, 6), (156805, 5), (156827, 1), (156838, 2), (156849, 3), (156860, 4), (156871, 5), (156882, 6), (156893, 7), (156904, 8), (156915, 7), (156926, 7), (156948, 1), (156959, 2), (156970, 3), (156981, 5), (156992, 6), (157003, 7), (157014, 8), (157025, 9), (157036, 9), (157047, 9), (157355, 1), (157366, 1), (157377, 1), (157454, 1), (157465, 1), (157476, 1), (157487, 2)]
theorem checkedR06_017 : seen (expandRuns casesR06_017) = true := runs_sound _ (by decide +kernel)
theorem orderR06_017 : certified 156754 157488 (expandRuns casesR06_017) := by unfold certified; decide +kernel
theorem lenR06_017 : (expandRuns casesR06_017).length = 147 := rfl

def casesR06_018 : List Run := [(157498, 2), (157509, 1), (157575, 1), (157586, 1), (157597, 2), (157608, 2), (157619, 3), (157630, 2), (157641, 1), (157685, 1), (157696, 1), (157707, 2), (157718, 2), (157729, 3), (157740, 3), (157751, 4), (157762, 3), (157773, 2), (157806, 1), (157817, 2), (157828, 2), (157839, 3), (157850, 4), (157861, 4), (157872, 5), (157883, 4), (157894, 3), (157927, 1), (157938, 2), (157949, 3), (157960, 3), (157971, 4)]
theorem checkedR06_018 : seen (expandRuns casesR06_018) = true := runs_sound _ (by decide +kernel)
theorem orderR06_018 : certified 157488 157974 (expandRuns casesR06_018) := by unfold certified; decide +kernel
theorem lenR06_018 : (expandRuns casesR06_018).length = 77 := rfl

def casesR06_019 : List Run := [(157982, 5), (157993, 6), (158004, 5), (158015, 5), (158048, 1), (158059, 2), (158070, 3), (158081, 4), (158092, 5), (158103, 6), (158114, 7), (158125, 7), (158136, 6), (158158, 1), (158169, 2), (158180, 3), (158191, 4), (158202, 5), (158213, 6), (158224, 7), (158235, 8), (158246, 8), (158257, 8), (158279, 1), (158290, 2), (158301, 3), (158312, 4), (158323, 5), (158334, 6), (158345, 7), (158356, 8), (158367, 9)]
theorem checkedR06_019 : seen (expandRuns casesR06_019) = true := runs_sound _ (by decide +kernel)
theorem orderR06_019 : certified 157974 158375 (expandRuns casesR06_019) := by unfold certified; decide +kernel
theorem lenR06_019 : (expandRuns casesR06_019).length = 159 := rfl

def casesR06_020 : List Run := [(158378, 9), (158686, 1), (158697, 1), (158708, 1), (158719, 1), (158796, 1), (158807, 1), (158818, 1), (158829, 2), (158840, 2), (158851, 1), (158906, 1), (158917, 1), (158928, 2), (158939, 2), (158950, 2), (158961, 3), (158972, 3), (158983, 2), (159016, 1), (159027, 1), (159038, 2), (159049, 2), (159060, 3), (159071, 3), (159082, 4), (159093, 4), (159104, 3), (159137, 1), (159148, 1), (159159, 2), (159170, 3)]
theorem checkedR06_020 : seen (expandRuns casesR06_020) = true := runs_sound _ (by decide +kernel)
theorem orderR06_020 : certified 158375 159172 (expandRuns casesR06_020) := by unfold certified; decide +kernel
theorem lenR06_020 : (expandRuns casesR06_020).length = 67 := rfl

def casesR06_021 : List Run := [(159181, 3), (159192, 4), (159203, 4), (159214, 5), (159225, 4), (159258, 1), (159269, 2), (159280, 2), (159291, 3), (159302, 4), (159313, 4), (159324, 5), (159335, 6), (159346, 5), (159379, 1), (159390, 2), (159401, 3), (159412, 4), (159423, 4), (159434, 5), (159445, 6), (159456, 7), (159467, 7), (159500, 1), (159511, 2), (159522, 3), (159533, 4), (159544, 5), (159555, 6), (159566, 7), (159577, 8), (159588, 8)]
theorem checkedR06_021 : seen (expandRuns casesR06_021) = true := runs_sound _ (by decide +kernel)
theorem orderR06_021 : certified 159172 159595 (expandRuns casesR06_021) := by unfold certified; decide +kernel
theorem lenR06_021 : (expandRuns casesR06_021).length = 135 := rfl

def casesR06_022 : List Run := [(159610, 1), (159621, 2), (159632, 3), (159643, 4), (159654, 5), (159665, 6), (159676, 7), (159687, 8), (159698, 9), (159709, 9), (160028, 1), (160039, 1), (160050, 1), (160061, 1), (160127, 1), (160138, 1), (160149, 1), (160160, 1), (160171, 2), (160182, 2), (160193, 2), (160237, 1), (160248, 1), (160259, 1), (160270, 2), (160281, 2), (160292, 2), (160303, 3), (160314, 3), (160358, 1), (160369, 1), (160380, 2)]
theorem checkedR06_022 : seen (expandRuns casesR06_022) = true := runs_sound _ (by decide +kernel)
theorem orderR06_022 : certified 159595 160381 (expandRuns casesR06_022) := by unfold certified; decide +kernel
theorem lenR06_022 : (expandRuns casesR06_022).length = 87 := rfl

def casesR06_023 : List Run := [(160391, 2), (160402, 3), (160413, 3), (160424, 4), (160435, 4), (160468, 1), (160479, 1), (160490, 2), (160501, 2), (160512, 3), (160523, 3), (160534, 4), (160545, 4), (160556, 5), (160589, 1), (160600, 1), (160611, 2), (160622, 3), (160633, 3), (160644, 4), (160655, 5), (160666, 5), (160677, 6), (160710, 1), (160721, 2), (160732, 2), (160743, 3), (160754, 4), (160765, 5), (160776, 5), (160787, 6), (160798, 7)]
theorem checkedR06_023 : seen (expandRuns casesR06_023) = true := runs_sound _ (by decide +kernel)
theorem orderR06_023 : certified 160381 160804 (expandRuns casesR06_023) := by unfold certified; decide +kernel
theorem lenR06_023 : (expandRuns casesR06_023).length = 106 := rfl

def chunkR06 : List Nat := ((((expandRuns casesR06_000 ++ (expandRuns casesR06_001 ++ expandRuns casesR06_002)) ++ (expandRuns casesR06_003 ++ (expandRuns casesR06_004 ++ expandRuns casesR06_005))) ++ ((expandRuns casesR06_006 ++ (expandRuns casesR06_007 ++ expandRuns casesR06_008)) ++ (expandRuns casesR06_009 ++ (expandRuns casesR06_010 ++ expandRuns casesR06_011)))) ++ (((expandRuns casesR06_012 ++ (expandRuns casesR06_013 ++ expandRuns casesR06_014)) ++ (expandRuns casesR06_015 ++ (expandRuns casesR06_016 ++ expandRuns casesR06_017))) ++ ((expandRuns casesR06_018 ++ (expandRuns casesR06_019 ++ expandRuns casesR06_020)) ++ (expandRuns casesR06_021 ++ (expandRuns casesR06_022 ++ expandRuns casesR06_023)))))
theorem chunkSoundR06 : seen chunkR06 = true :=
  (seen_append (seen_append (seen_append (seen_append checkedR06_000 (seen_append checkedR06_001 checkedR06_002)) (seen_append checkedR06_003 (seen_append checkedR06_004 checkedR06_005))) (seen_append (seen_append checkedR06_006 (seen_append checkedR06_007 checkedR06_008)) (seen_append checkedR06_009 (seen_append checkedR06_010 checkedR06_011)))) (seen_append (seen_append (seen_append checkedR06_012 (seen_append checkedR06_013 checkedR06_014)) (seen_append checkedR06_015 (seen_append checkedR06_016 checkedR06_017))) (seen_append (seen_append checkedR06_018 (seen_append checkedR06_019 checkedR06_020)) (seen_append checkedR06_021 (seen_append checkedR06_022 checkedR06_023)))))
theorem chunkOrderR06 : certified 141924 160804 chunkR06 :=
  (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR06_000 (certified_append (by decide) (by decide) orderR06_001 orderR06_002)) (certified_append (by decide) (by decide) orderR06_003 (certified_append (by decide) (by decide) orderR06_004 orderR06_005))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR06_006 (certified_append (by decide) (by decide) orderR06_007 orderR06_008)) (certified_append (by decide) (by decide) orderR06_009 (certified_append (by decide) (by decide) orderR06_010 orderR06_011)))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR06_012 (certified_append (by decide) (by decide) orderR06_013 orderR06_014)) (certified_append (by decide) (by decide) orderR06_015 (certified_append (by decide) (by decide) orderR06_016 orderR06_017))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR06_018 (certified_append (by decide) (by decide) orderR06_019 orderR06_020)) (certified_append (by decide) (by decide) orderR06_021 (certified_append (by decide) (by decide) orderR06_022 orderR06_023)))))
theorem chunkLenR06 : chunkR06.length = 2681 := by
  simp only [chunkR06,List.length_append,lenR06_000,lenR06_001,lenR06_002,lenR06_003,lenR06_004,lenR06_005,lenR06_006,lenR06_007,lenR06_008,lenR06_009,lenR06_010,lenR06_011,lenR06_012,lenR06_013,lenR06_014,lenR06_015,lenR06_016,lenR06_017,lenR06_018,lenR06_019,lenR06_020,lenR06_021,lenR06_022,lenR06_023]
end Sylvester
