import ChunkBase

namespace ZeroAmplitude

private theorem cut_0_4_0 : cut (rootChoice 0) (nextChoice 4) (thirdChoice 0) = -584 := by
  decide +kernel

private theorem cut_0_4_1 : cut (rootChoice 0) (nextChoice 4) (thirdChoice 1) = -584 := by
  decide +kernel

private theorem cut_0_4_2 : cut (rootChoice 0) (nextChoice 4) (thirdChoice 2) = -584 := by
  decide +kernel

private theorem cut_0_4_3 : cut (rootChoice 0) (nextChoice 4) (thirdChoice 3) = -584 := by
  decide +kernel

private theorem cut_0_4_4 : cut (rootChoice 0) (nextChoice 4) (thirdChoice 4) = -584 := by
  decide +kernel

private theorem cut_0_4_5 : cut (rootChoice 0) (nextChoice 4) (thirdChoice 5) = -584 := by
  decide +kernel

theorem sum_cut_0_4 : ((localList 2).map (cut (rootChoice 0) (nextChoice 4))).sum = -3504 := by
  rw [thirdChoice_list]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cut_0_4_0, cut_0_4_1, cut_0_4_2, cut_0_4_3, cut_0_4_4, cut_0_4_5]
  decide

end ZeroAmplitude
