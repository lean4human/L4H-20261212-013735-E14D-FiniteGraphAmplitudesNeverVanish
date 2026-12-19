import ChunkBase

namespace ZeroAmplitude

private theorem cut_1_2_0 : cut (rootChoice 1) (nextChoice 2) (thirdChoice 0) = 0 := by
  decide +kernel

private theorem cut_1_2_1 : cut (rootChoice 1) (nextChoice 2) (thirdChoice 1) = -292 := by
  decide +kernel

private theorem cut_1_2_2 : cut (rootChoice 1) (nextChoice 2) (thirdChoice 2) = 0 := by
  decide +kernel

private theorem cut_1_2_3 : cut (rootChoice 1) (nextChoice 2) (thirdChoice 3) = -292 := by
  decide +kernel

private theorem cut_1_2_4 : cut (rootChoice 1) (nextChoice 2) (thirdChoice 4) = -292 := by
  decide +kernel

private theorem cut_1_2_5 : cut (rootChoice 1) (nextChoice 2) (thirdChoice 5) = -292 := by
  decide +kernel

theorem sum_cut_1_2 : ((localList 2).map (cut (rootChoice 1) (nextChoice 2))).sum = -1168 := by
  rw [thirdChoice_list]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cut_1_2_0, cut_1_2_1, cut_1_2_2, cut_1_2_3, cut_1_2_4, cut_1_2_5]
  decide

end ZeroAmplitude
