import ChunkBase

namespace ZeroAmplitude

private theorem cut_1_5_0 : cut (rootChoice 1) (nextChoice 5) (thirdChoice 0) = 0 := by
  decide +kernel

private theorem cut_1_5_1 : cut (rootChoice 1) (nextChoice 5) (thirdChoice 1) = 0 := by
  decide +kernel

private theorem cut_1_5_2 : cut (rootChoice 1) (nextChoice 5) (thirdChoice 2) = 0 := by
  decide +kernel

private theorem cut_1_5_3 : cut (rootChoice 1) (nextChoice 5) (thirdChoice 3) = 0 := by
  decide +kernel

private theorem cut_1_5_4 : cut (rootChoice 1) (nextChoice 5) (thirdChoice 4) = 0 := by
  decide +kernel

private theorem cut_1_5_5 : cut (rootChoice 1) (nextChoice 5) (thirdChoice 5) = 0 := by
  decide +kernel

theorem sum_cut_1_5 : ((localList 2).map (cut (rootChoice 1) (nextChoice 5))).sum = 0 := by
  rw [thirdChoice_list]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cut_1_5_0, cut_1_5_1, cut_1_5_2, cut_1_5_3, cut_1_5_4, cut_1_5_5]
  decide

end ZeroAmplitude
