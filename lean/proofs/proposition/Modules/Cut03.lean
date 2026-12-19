import ChunkBase

namespace ZeroAmplitude

private theorem cut_0_3_0 : cut (rootChoice 0) (nextChoice 3) (thirdChoice 0) = 0 := by
  decide +kernel

private theorem cut_0_3_1 : cut (rootChoice 0) (nextChoice 3) (thirdChoice 1) = 0 := by
  decide +kernel

private theorem cut_0_3_2 : cut (rootChoice 0) (nextChoice 3) (thirdChoice 2) = 0 := by
  decide +kernel

private theorem cut_0_3_3 : cut (rootChoice 0) (nextChoice 3) (thirdChoice 3) = 0 := by
  decide +kernel

private theorem cut_0_3_4 : cut (rootChoice 0) (nextChoice 3) (thirdChoice 4) = 0 := by
  decide +kernel

private theorem cut_0_3_5 : cut (rootChoice 0) (nextChoice 3) (thirdChoice 5) = 0 := by
  decide +kernel

theorem sum_cut_0_3 : ((localList 2).map (cut (rootChoice 0) (nextChoice 3))).sum = 0 := by
  rw [thirdChoice_list]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cut_0_3_0, cut_0_3_1, cut_0_3_2, cut_0_3_3, cut_0_3_4, cut_0_3_5]
  decide

end ZeroAmplitude
