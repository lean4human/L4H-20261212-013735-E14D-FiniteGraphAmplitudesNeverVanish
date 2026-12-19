import ChunkBase

namespace ZeroAmplitude

private theorem cut_0_2_0 : cut (rootChoice 0) (nextChoice 2) (thirdChoice 0) = 0 := by
  decide +kernel

private theorem cut_0_2_1 : cut (rootChoice 0) (nextChoice 2) (thirdChoice 1) = -584 := by
  decide +kernel

private theorem cut_0_2_2 : cut (rootChoice 0) (nextChoice 2) (thirdChoice 2) = 0 := by
  decide +kernel

private theorem cut_0_2_3 : cut (rootChoice 0) (nextChoice 2) (thirdChoice 3) = -584 := by
  decide +kernel

private theorem cut_0_2_4 : cut (rootChoice 0) (nextChoice 2) (thirdChoice 4) = -584 := by
  decide +kernel

private theorem cut_0_2_5 : cut (rootChoice 0) (nextChoice 2) (thirdChoice 5) = -584 := by
  decide +kernel

theorem sum_cut_0_2 : ((localList 2).map (cut (rootChoice 0) (nextChoice 2))).sum = -2336 := by
  rw [thirdChoice_list]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cut_0_2_0, cut_0_2_1, cut_0_2_2, cut_0_2_3, cut_0_2_4, cut_0_2_5]
  decide

end ZeroAmplitude
