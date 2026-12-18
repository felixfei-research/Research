import SylvesterQuantRuns

namespace Sylvester
set_option maxRecDepth 2200
set_option maxHeartbeats 8000000

def casesR23_000 : List Run := [(917741, 1), (917807, 1), (917818, 2), (917829, 3), (917840, 3), (917851, 4), (917862, 3), (917873, 1), (917928, 1), (917939, 2), (917950, 3), (917961, 4), (917972, 5), (917983, 5), (917994, 4), (918005, 3), (918016, 2), (918687, 1), (918698, 1), (918709, 1), (918786, 1), (918797, 1), (918808, 1), (918819, 2), (918830, 2), (918907, 1), (918918, 1), (918929, 2), (918940, 2), (918951, 3), (918962, 1), (919017, 1)]
theorem checkedR23_000 : seen (expandRuns casesR23_000) = true := runs_sound _ (by decide +kernel)
theorem orderR23_000 : certified 917732 919017 (expandRuns casesR23_000) := by unfold certified; decide +kernel
theorem lenR23_000 : (expandRuns casesR23_000).length = 68 := rfl

def casesR23_001 : List Run := [(919028, 1), (919039, 2), (919050, 2), (919061, 3), (919072, 3), (919083, 3), (919094, 1), (919138, 1), (919149, 2), (919160, 2), (919171, 3), (919182, 4), (919193, 4), (919204, 4), (919215, 3), (919226, 2), (919259, 1), (919270, 2), (919281, 3), (919292, 3), (919303, 4), (919314, 5), (919325, 6), (919336, 5), (919347, 5), (919380, 1), (919391, 2), (919402, 3), (919413, 4), (919424, 5), (919435, 6), (919446, 7)]
theorem checkedR23_001 : seen (expandRuns casesR23_001) = true := runs_sound _ (by decide +kernel)
theorem orderR23_001 : certified 919017 919452 (expandRuns casesR23_001) := by unfold certified; decide +kernel
theorem lenR23_001 : (expandRuns casesR23_001).length = 102 := rfl

def casesR23_002 : List Run := [(919457, 7), (919468, 7), (920018, 1), (920029, 1), (920040, 1), (920051, 1), (920128, 1), (920139, 1), (920150, 1), (920161, 2), (920172, 2), (920183, 1), (920238, 1), (920249, 1), (920260, 2), (920271, 2), (920282, 2), (920293, 3), (920304, 2), (920315, 1), (920348, 1), (920359, 1), (920370, 2), (920381, 2), (920392, 3), (920403, 3), (920414, 4), (920425, 3), (920436, 2), (920469, 1), (920480, 1), (920491, 2)]
theorem checkedR23_002 : seen (expandRuns casesR23_002) = true := runs_sound _ (by decide +kernel)
theorem orderR23_002 : certified 919452 920492 (expandRuns casesR23_002) := by unfold certified; decide +kernel
theorem lenR23_002 : (expandRuns casesR23_002).length = 65 := rfl

def casesR23_003 : List Run := [(920502, 3), (920513, 3), (920524, 4), (920535, 4), (920546, 5), (920557, 4), (920590, 1), (920601, 2), (920612, 2), (920623, 3), (920634, 4), (920645, 4), (920656, 5), (920667, 6), (920678, 6), (920711, 1), (920722, 2), (920733, 3), (920744, 4), (920755, 4), (920766, 5), (920777, 6), (920788, 7), (920799, 7), (920832, 1), (920843, 2), (920854, 3), (920865, 4), (920876, 5), (920887, 6), (920898, 7), (920909, 8)]
theorem checkedR23_003 : seen (expandRuns casesR23_003) = true := runs_sound _ (by decide +kernel)
theorem orderR23_003 : certified 920492 920916 (expandRuns casesR23_003) := by unfold certified; decide +kernel
theorem lenR23_003 : (expandRuns casesR23_003).length = 131 := rfl

def casesR23_004 : List Run := [(920920, 8), (921360, 1), (921371, 1), (921382, 1), (921393, 1), (921459, 1), (921470, 1), (921481, 1), (921492, 1), (921503, 2), (921514, 2), (921525, 1), (921569, 1), (921580, 1), (921591, 1), (921602, 2), (921613, 2), (921624, 2), (921635, 3), (921646, 2), (921690, 1), (921701, 1), (921712, 2), (921723, 2), (921734, 3), (921745, 3), (921756, 4), (921767, 4), (921800, 1), (921811, 1), (921822, 2), (921833, 2)]
theorem checkedR23_004 : seen (expandRuns casesR23_004) = true := runs_sound _ (by decide +kernel)
theorem orderR23_004 : certified 920916 921834 (expandRuns casesR23_004) := by unfold certified; decide +kernel
theorem lenR23_004 : (expandRuns casesR23_004).length = 61 := rfl

def casesR23_005 : List Run := [(921844, 3), (921855, 3), (921866, 4), (921877, 4), (921888, 5), (921921, 1), (921932, 1), (921943, 2), (921954, 3), (921965, 3), (921976, 4), (921987, 5), (921998, 5), (922009, 6), (922042, 1), (922053, 2), (922064, 2), (922075, 3), (922086, 4), (922097, 5), (922108, 5), (922119, 6), (922130, 7), (922163, 1), (922174, 2), (922185, 3), (922196, 4), (922207, 4), (922218, 5), (922229, 6), (922240, 7), (922251, 8)]
theorem checkedR23_005 : seen (expandRuns casesR23_005) = true := runs_sound _ (by decide +kernel)
theorem orderR23_005 : certified 921834 922258 (expandRuns casesR23_005) := by unfold certified; decide +kernel
theorem lenR23_005 : (expandRuns casesR23_005).length = 124 := rfl

def casesR23_006 : List Run := [(922284, 1), (922295, 2), (922306, 3), (922317, 4), (922328, 5), (922339, 6), (922350, 7), (922361, 8), (922372, 9), (929313, 1), (929423, 1), (929544, 1), (930655, 1), (930765, 1), (930776, 1), (930875, 1), (930886, 1), (930897, 2), (930996, 1), (931007, 2), (931018, 2), (931117, 1), (931128, 2), (931139, 3), (931986, 1), (931997, 1), (932008, 1), (932096, 1), (932107, 1), (932118, 1), (932129, 2), (932206, 1)]
theorem checkedR23_006 : seen (expandRuns casesR23_006) = true := runs_sound _ (by decide +kernel)
theorem orderR23_006 : certified 922258 932206 (expandRuns casesR23_006) := by unfold certified; decide +kernel
theorem lenR23_006 : (expandRuns casesR23_006).length = 75 := rfl

def casesR23_007 : List Run := [(932217, 1), (932228, 2), (932239, 2), (932250, 3), (932327, 1), (932338, 1), (932349, 2), (932360, 3), (932371, 3), (932448, 1), (932459, 2), (932470, 3), (932481, 3), (932492, 4), (932503, 2), (932569, 1), (932580, 2), (932591, 3), (932602, 4), (932613, 5), (932624, 4), (932635, 2), (932679, 1), (932690, 2), (932701, 3), (932712, 4), (932723, 5), (932734, 6), (932745, 6), (932756, 5), (932767, 4), (932778, 3)]
theorem checkedR23_007 : seen (expandRuns casesR23_007) = true := runs_sound _ (by decide +kernel)
theorem orderR23_007 : certified 932206 932780 (expandRuns casesR23_007) := by unfold certified; decide +kernel
theorem lenR23_007 : (expandRuns casesR23_007).length = 93 := rfl

def casesR23_008 : List Run := [(933328, 1), (933339, 1), (933350, 1), (933427, 1), (933438, 1), (933449, 1), (933460, 2), (933471, 2), (933548, 1), (933559, 1), (933570, 2), (933581, 2), (933592, 3), (933603, 1), (933658, 1), (933669, 1), (933680, 2), (933691, 2), (933702, 3), (933713, 3), (933724, 2), (933779, 1), (933790, 2), (933801, 2), (933812, 3), (933823, 4), (933834, 4), (933845, 4), (933856, 2), (933867, 1), (933900, 1), (933911, 2)]
theorem checkedR23_008 : seen (expandRuns casesR23_008) = true := runs_sound _ (by decide +kernel)
theorem orderR23_008 : certified 932780 933912 (expandRuns casesR23_008) := by unfold certified; decide +kernel
theorem lenR23_008 : (expandRuns casesR23_008).length = 60 := rfl

def casesR23_009 : List Run := [(933922, 3), (933933, 3), (933944, 4), (933955, 5), (933966, 5), (933977, 4), (933988, 3), (934021, 1), (934032, 2), (934043, 3), (934054, 4), (934065, 5), (934076, 6), (934087, 7), (934098, 6), (934109, 6), (934131, 1), (934142, 2), (934153, 3), (934164, 4), (934175, 5), (934186, 6), (934197, 7), (934208, 8), (934219, 8), (934230, 8), (934659, 1), (934670, 1), (934681, 1), (934692, 1), (934769, 1), (934780, 1)]
theorem checkedR23_009 : seen (expandRuns casesR23_009) = true := runs_sound _ (by decide +kernel)
theorem orderR23_009 : certified 933912 934780 (expandRuns casesR23_009) := by unfold certified; decide +kernel
theorem lenR23_009 : (expandRuns casesR23_009).length = 125 := rfl

def casesR23_010 : List Run := [(934791, 1), (934802, 2), (934813, 2), (934879, 1), (934890, 1), (934901, 2), (934912, 2), (934923, 2), (934934, 3), (934945, 2), (934989, 1), (935000, 1), (935011, 2), (935022, 2), (935033, 3), (935044, 3), (935055, 4), (935066, 3), (935077, 2), (935110, 1), (935121, 1), (935132, 2), (935143, 3), (935154, 3), (935165, 4), (935176, 4), (935187, 4), (935198, 3), (935231, 1), (935242, 2), (935253, 2), (935264, 3)]
theorem checkedR23_010 : seen (expandRuns casesR23_010) = true := runs_sound _ (by decide +kernel)
theorem orderR23_010 : certified 934780 935266 (expandRuns casesR23_010) := by unfold certified; decide +kernel
theorem lenR23_010 : (expandRuns casesR23_010).length = 72 := rfl

def casesR23_011 : List Run := [(935275, 4), (935286, 4), (935297, 5), (935308, 6), (935319, 5), (935352, 1), (935363, 2), (935374, 3), (935385, 4), (935396, 4), (935407, 5), (935418, 6), (935429, 7), (935440, 7), (935473, 1), (935484, 2), (935495, 3), (935506, 4), (935517, 5), (935528, 6), (935539, 7), (935550, 8), (935561, 8), (935583, 1), (935594, 2), (935605, 3), (935616, 4), (935627, 5), (935638, 6), (935649, 7), (935660, 8), (935671, 9)]
theorem checkedR23_011 : seen (expandRuns casesR23_011) = true := runs_sound _ (by decide +kernel)
theorem orderR23_011 : certified 935266 935679 (expandRuns casesR23_011) := by unfold certified; decide +kernel
theorem lenR23_011 : (expandRuns casesR23_011).length = 152 := rfl

def casesR23_012 : List Run := [(935682, 9), (936001, 1), (936012, 1), (936023, 1), (936034, 1), (936100, 1), (936111, 1), (936122, 1), (936133, 1), (936144, 2), (936155, 2), (936166, 1), (936210, 1), (936221, 1), (936232, 1), (936243, 2), (936254, 2), (936265, 2), (936276, 3), (936287, 2), (936331, 1), (936342, 1), (936353, 2), (936364, 2), (936375, 3), (936386, 3), (936397, 4), (936408, 3), (936441, 1), (936452, 1), (936463, 2), (936474, 2)]
theorem checkedR23_012 : seen (expandRuns casesR23_012) = true := runs_sound _ (by decide +kernel)
theorem orderR23_012 : certified 935679 936475 (expandRuns casesR23_012) := by unfold certified; decide +kernel
theorem lenR23_012 : (expandRuns casesR23_012).length = 61 := rfl

def casesR23_013 : List Run := [(936485, 3), (936496, 3), (936507, 4), (936518, 4), (936529, 5), (936562, 1), (936573, 1), (936584, 2), (936595, 3), (936606, 3), (936617, 4), (936628, 5), (936639, 5), (936650, 6), (936683, 1), (936694, 2), (936705, 2), (936716, 3), (936727, 4), (936738, 5), (936749, 5), (936760, 6), (936771, 7), (936804, 1), (936815, 2), (936826, 3), (936837, 4), (936848, 4), (936859, 5), (936870, 6), (936881, 7), (936892, 8)]
theorem checkedR23_013 : seen (expandRuns casesR23_013) = true := runs_sound _ (by decide +kernel)
theorem orderR23_013 : certified 936475 936899 (expandRuns casesR23_013) := by unfold certified; decide +kernel
theorem lenR23_013 : (expandRuns casesR23_013).length = 124 := rfl

def casesR23_014 : List Run := [(936925, 1), (936936, 2), (936947, 3), (936958, 4), (936969, 5), (936980, 6), (936991, 7), (937002, 8), (937013, 9), (943954, 1), (944064, 1), (944075, 1), (944185, 1), (945296, 1), (945406, 1), (945417, 1), (945516, 1), (945527, 1), (945538, 2), (945637, 1), (945648, 2), (945659, 2), (945758, 1), (945769, 2), (945780, 3), (945868, 1), (945879, 2), (945890, 3), (945901, 4), (946627, 1), (946638, 1), (946649, 1)]
theorem checkedR23_014 : seen (expandRuns casesR23_014) = true := runs_sound _ (by decide +kernel)
theorem orderR23_014 : certified 936899 946649 (expandRuns casesR23_014) := by unfold certified; decide +kernel
theorem lenR23_014 : (expandRuns casesR23_014).length = 80 := rfl

def casesR23_015 : List Run := [(946737, 1), (946748, 1), (946759, 1), (946770, 2), (946847, 1), (946858, 1), (946869, 2), (946880, 2), (946891, 3), (946968, 1), (946979, 1), (946990, 2), (947001, 3), (947012, 3), (947089, 1), (947100, 2), (947111, 3), (947122, 3), (947133, 4), (947144, 1), (947210, 1), (947221, 2), (947232, 3), (947243, 4), (947254, 5), (947265, 3), (947320, 1), (947331, 2), (947342, 3), (947353, 4), (947364, 5), (947375, 6)]
theorem checkedR23_015 : seen (expandRuns casesR23_015) = true := runs_sound _ (by decide +kernel)
theorem orderR23_015 : certified 946649 947380 (expandRuns casesR23_015) := by unfold certified; decide +kernel
theorem lenR23_015 : (expandRuns casesR23_015).length = 77 := rfl

def casesR23_016 : List Run := [(947386, 5), (947397, 3), (947408, 1), (947441, 1), (947452, 2), (947463, 3), (947474, 4), (947485, 5), (947496, 6), (947507, 7), (947518, 6), (947529, 5), (947540, 4), (947969, 1), (947980, 1), (947991, 1), (948068, 1), (948079, 1), (948090, 1), (948101, 2), (948112, 2), (948189, 1), (948200, 1), (948211, 2), (948222, 2), (948233, 3), (948299, 1), (948310, 1), (948321, 2), (948332, 2), (948343, 3), (948354, 3)]
theorem checkedR23_016 : seen (expandRuns casesR23_016) = true := runs_sound _ (by decide +kernel)
theorem orderR23_016 : certified 947380 948356 (expandRuns casesR23_016) := by unfold certified; decide +kernel
theorem lenR23_016 : (expandRuns casesR23_016).length = 83 := rfl

def casesR23_017 : List Run := [(948365, 2), (948420, 1), (948431, 2), (948442, 2), (948453, 3), (948464, 4), (948475, 4), (948486, 3), (948497, 1), (948541, 1), (948552, 2), (948563, 3), (948574, 3), (948585, 4), (948596, 5), (948607, 5), (948618, 3), (948629, 2), (948662, 1), (948673, 2), (948684, 3), (948695, 4), (948706, 5), (948717, 6), (948728, 6), (948739, 5), (948750, 4), (948772, 1), (948783, 2), (948794, 3), (948805, 4), (948816, 5)]
theorem checkedR23_017 : seen (expandRuns casesR23_017) = true := runs_sound _ (by decide +kernel)
theorem orderR23_017 : certified 948356 948820 (expandRuns casesR23_017) := by unfold certified; decide +kernel
theorem lenR23_017 : (expandRuns casesR23_017).length = 101 := rfl

def casesR23_018 : List Run := [(948827, 6), (948838, 7), (948849, 8), (948860, 7), (948871, 7), (948893, 1), (948904, 2), (948915, 3), (948926, 4), (948937, 5), (948948, 6), (948959, 7), (948970, 8), (948981, 9), (948992, 9), (949300, 1), (949311, 1), (949322, 1), (949333, 1), (949410, 1), (949421, 1), (949432, 1), (949443, 2), (949454, 2), (949520, 1), (949531, 1), (949542, 2), (949553, 2), (949564, 2), (949575, 3), (949586, 1), (949630, 1)]
theorem checkedR23_018 : seen (expandRuns casesR23_018) = true := runs_sound _ (by decide +kernel)
theorem orderR23_018 : certified 948820 949630 (expandRuns casesR23_018) := by unfold certified; decide +kernel
theorem lenR23_018 : (expandRuns casesR23_018).length = 113 := rfl

def casesR23_019 : List Run := [(949641, 1), (949652, 2), (949663, 2), (949674, 3), (949685, 3), (949696, 4), (949707, 3), (949718, 1), (949751, 1), (949762, 1), (949773, 2), (949784, 3), (949795, 3), (949806, 4), (949817, 4), (949828, 4), (949839, 3), (949872, 1), (949883, 2), (949894, 2), (949905, 3), (949916, 4), (949927, 4), (949938, 5), (949949, 5), (949960, 4), (949993, 1), (950004, 2), (950015, 3), (950026, 4), (950037, 4), (950048, 5)]
theorem checkedR23_019 : seen (expandRuns casesR23_019) = true := runs_sound _ (by decide +kernel)
theorem orderR23_019 : certified 949630 950052 (expandRuns casesR23_019) := by unfold certified; decide +kernel
theorem lenR23_019 : (expandRuns casesR23_019).length = 93 := rfl

def casesR23_020 : List Run := [(950059, 6), (950070, 7), (950081, 6), (950114, 1), (950125, 2), (950136, 3), (950147, 4), (950158, 5), (950169, 6), (950180, 7), (950191, 8), (950202, 8), (950224, 1), (950235, 2), (950246, 3), (950257, 4), (950268, 5), (950279, 6), (950290, 7), (950301, 8), (950312, 9), (950323, 9), (950642, 1), (950653, 1), (950664, 1), (950675, 1), (950741, 1), (950752, 1), (950763, 1), (950774, 1), (950785, 2), (950796, 2)]
theorem checkedR23_020 : seen (expandRuns casesR23_020) = true := runs_sound _ (by decide +kernel)
theorem orderR23_020 : certified 950052 950797 (expandRuns casesR23_020) := by unfold certified; decide +kernel
theorem lenR23_020 : (expandRuns casesR23_020).length = 129 := rfl

def casesR23_021 : List Run := [(950807, 1), (950851, 1), (950862, 1), (950873, 1), (950884, 2), (950895, 2), (950906, 2), (950917, 3), (950928, 2), (950972, 1), (950983, 1), (950994, 2), (951005, 2), (951016, 3), (951027, 3), (951038, 4), (951049, 3), (951082, 1), (951093, 1), (951104, 2), (951115, 2), (951126, 3), (951137, 3), (951148, 4), (951159, 4), (951170, 4), (951203, 1), (951214, 1), (951225, 2), (951236, 3), (951247, 3), (951258, 4)]
theorem checkedR23_021 : seen (expandRuns casesR23_021) = true := runs_sound _ (by decide +kernel)
theorem orderR23_021 : certified 950797 951261 (expandRuns casesR23_021) := by unfold certified; decide +kernel
theorem lenR23_021 : (expandRuns casesR23_021).length = 72 := rfl

def casesR23_022 : List Run := [(951269, 5), (951280, 5), (951291, 6), (951324, 1), (951335, 2), (951346, 2), (951357, 3), (951368, 4), (951379, 5), (951390, 5), (951401, 6), (951412, 7), (951445, 1), (951456, 2), (951467, 3), (951478, 4), (951489, 4), (951500, 5), (951511, 6), (951522, 7), (951533, 8), (951566, 1), (951577, 2), (951588, 3), (951599, 4), (951610, 5), (951621, 6), (951632, 7), (951643, 8), (951654, 9), (958595, 1), (958705, 1)]
theorem checkedR23_022 : seen (expandRuns casesR23_022) = true := runs_sound _ (by decide +kernel)
theorem orderR23_022 : certified 951261 958705 (expandRuns casesR23_022) := by unfold certified; decide +kernel
theorem lenR23_022 : (expandRuns casesR23_022).length = 138 := rfl

def casesR23_023 : List Run := [(958716, 1), (958826, 1), (958838, 1), (958947, 1), (959057, 1), (959937, 1), (960047, 1), (960058, 1), (960157, 1), (960168, 1), (960179, 2), (960278, 1), (960289, 2), (960300, 2), (960399, 1), (960410, 2), (960421, 3), (960509, 1), (960520, 2), (960531, 3), (960542, 4), (960630, 1), (960641, 2), (960652, 3), (960663, 4), (961268, 1), (961279, 1), (961290, 1), (961378, 1), (961389, 1), (961400, 1), (961411, 2)]
theorem checkedR23_023 : seen (expandRuns casesR23_023) = true := runs_sound _ (by decide +kernel)
theorem orderR23_023 : certified 958705 961412 (expandRuns casesR23_023) := by unfold certified; decide +kernel
theorem lenR23_023 : (expandRuns casesR23_023).length = 51 := rfl

def chunkR23 : List Nat := ((((expandRuns casesR23_000 ++ (expandRuns casesR23_001 ++ expandRuns casesR23_002)) ++ (expandRuns casesR23_003 ++ (expandRuns casesR23_004 ++ expandRuns casesR23_005))) ++ ((expandRuns casesR23_006 ++ (expandRuns casesR23_007 ++ expandRuns casesR23_008)) ++ (expandRuns casesR23_009 ++ (expandRuns casesR23_010 ++ expandRuns casesR23_011)))) ++ (((expandRuns casesR23_012 ++ (expandRuns casesR23_013 ++ expandRuns casesR23_014)) ++ (expandRuns casesR23_015 ++ (expandRuns casesR23_016 ++ expandRuns casesR23_017))) ++ ((expandRuns casesR23_018 ++ (expandRuns casesR23_019 ++ expandRuns casesR23_020)) ++ (expandRuns casesR23_021 ++ (expandRuns casesR23_022 ++ expandRuns casesR23_023)))))
theorem chunkSoundR23 : seen chunkR23 = true :=
  (seen_append (seen_append (seen_append (seen_append checkedR23_000 (seen_append checkedR23_001 checkedR23_002)) (seen_append checkedR23_003 (seen_append checkedR23_004 checkedR23_005))) (seen_append (seen_append checkedR23_006 (seen_append checkedR23_007 checkedR23_008)) (seen_append checkedR23_009 (seen_append checkedR23_010 checkedR23_011)))) (seen_append (seen_append (seen_append checkedR23_012 (seen_append checkedR23_013 checkedR23_014)) (seen_append checkedR23_015 (seen_append checkedR23_016 checkedR23_017))) (seen_append (seen_append checkedR23_018 (seen_append checkedR23_019 checkedR23_020)) (seen_append checkedR23_021 (seen_append checkedR23_022 checkedR23_023)))))
theorem chunkOrderR23 : certified 917732 961412 chunkR23 :=
  (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR23_000 (certified_append (by decide) (by decide) orderR23_001 orderR23_002)) (certified_append (by decide) (by decide) orderR23_003 (certified_append (by decide) (by decide) orderR23_004 orderR23_005))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR23_006 (certified_append (by decide) (by decide) orderR23_007 orderR23_008)) (certified_append (by decide) (by decide) orderR23_009 (certified_append (by decide) (by decide) orderR23_010 orderR23_011)))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR23_012 (certified_append (by decide) (by decide) orderR23_013 orderR23_014)) (certified_append (by decide) (by decide) orderR23_015 (certified_append (by decide) (by decide) orderR23_016 orderR23_017))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR23_018 (certified_append (by decide) (by decide) orderR23_019 orderR23_020)) (certified_append (by decide) (by decide) orderR23_021 (certified_append (by decide) (by decide) orderR23_022 orderR23_023)))))
theorem chunkLenR23 : chunkR23.length = 2250 := by
  simp only [chunkR23,List.length_append,lenR23_000,lenR23_001,lenR23_002,lenR23_003,lenR23_004,lenR23_005,lenR23_006,lenR23_007,lenR23_008,lenR23_009,lenR23_010,lenR23_011,lenR23_012,lenR23_013,lenR23_014,lenR23_015,lenR23_016,lenR23_017,lenR23_018,lenR23_019,lenR23_020,lenR23_021,lenR23_022,lenR23_023]
end Sylvester
