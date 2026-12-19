import Cut00
import Cut01
import Cut02
import Cut03
import Cut04
import Cut05
import Cut10
import Cut11
import Cut12
import Cut13
import Cut14
import Cut15

open scoped BigOperators

namespace ZeroAmplitude

theorem integer_sum_eval : integerSum=0 := by
  rw [←shortIntegerSum_eq,shortSum_cuts,rootChoice_list,nextChoice_list]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sum_cut_0_0, sum_cut_0_1, sum_cut_0_2, sum_cut_0_3, sum_cut_0_4, sum_cut_0_5, sum_cut_1_0, sum_cut_1_1, sum_cut_1_2, sum_cut_1_3, sum_cut_1_4, sum_cut_1_5]
  decide

theorem num_eval : gaussianNumerator=0 := by
  rw [←intNum_cast,integer_sum_eval,Int.cast_zero]

theorem den_eval : gaussianDenominator=(⟨160,0⟩ : GaussianInt) := by
  rw [den_permutations]
  decide

end ZeroAmplitude
