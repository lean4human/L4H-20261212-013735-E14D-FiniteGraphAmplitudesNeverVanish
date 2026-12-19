import ChunkBase

namespace ZeroAmplitude

private theorem cut_1_3_0 : cut (rootChoice 1) (nextChoice 3) (thirdChoice 0) = 0 := by
  decide +kernel

private theorem cut_1_3_1 : cut (rootChoice 1) (nextChoice 3) (thirdChoice 1) = 0 := by
  decide +kernel

private theorem cut_1_3_2 : cut (rootChoice 1) (nextChoice 3) (thirdChoice 2) = 0 := by
  decide +kernel

private theorem cut_1_3_3 : cut (rootChoice 1) (nextChoice 3) (thirdChoice 3) = 0 := by
  decide +kernel

private theorem cut_1_3_4 : cut (rootChoice 1) (nextChoice 3) (thirdChoice 4) = 0 := by
  decide +kernel

private theorem cut_1_3_5 : cut (rootChoice 1) (nextChoice 3) (thirdChoice 5) = 0 := by
  decide +kernel

theorem sum_cut_1_3 : ((localList 2).map (cut (rootChoice 1) (nextChoice 3))).sum = 0 := by
  rw [thirdChoice_list]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cut_1_3_0, cut_1_3_1, cut_1_3_2, cut_1_3_3, cut_1_3_4, cut_1_3_5]
  decide

end ZeroAmplitude
