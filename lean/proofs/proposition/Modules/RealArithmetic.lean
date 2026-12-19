import FastLocal

open scoped BigOperators

namespace ZeroAmplitude

def integers (e : Dart) : ℤ × ℤ :=
  if e.val.1<e.val.2 then
    let i := Fin.ofNat 11 (e.val.2.val-1)
    ((uInt i).1,(vInt i).1)
  else
    let i := Fin.ofNat 11 (e.val.1.val-1)
    (-(vInt i).1,(uInt i).1)

def gaussianPsiFast (e : Dart) : GaussianInt × GaussianInt :=
  if e.val.1<e.val.2 then rawGaussian (Fin.ofNat 11 (e.val.2.val-1))
  else backwardsGaussian (rawGaussian (Fin.ofNat 11 (e.val.1.val-1)))

theorem ofNat_succ_pred (i : Fin 11) : Fin.ofNat 11 (i.succ.val-1)=i := by
  fin_cases i <;> decide

theorem fast_spec (e : Dart) : gaussianPsiFast e=gaussianPsi e := by
  rcases dart_cases e with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [gaussianPsiFast,ite_eq_left (up_lt i),gaussian_up]
    exact congrArg rawGaussian (ofNat_succ_pred i)
  · have hn : ¬ (reverse (up i)).val.1 < (reverse (up i)).val.2 := not_lt_of_gt (up_lt i)
    rw [gaussianPsiFast,ite_eq_right hn,gaussian_rev]
    exact congrArg (fun j => backwardsGaussian (rawGaussian j)) (ofNat_succ_pred i)

theorem raw_int (i : Fin 11) : rawGaussian i = (((uInt i).1 : GaussianInt),((vInt i).1 : GaussianInt)) := by
  fin_cases i <;> decide

theorem int_spec (e : Dart) :
    gaussianPsiFast e = (((integers e).1 : GaussianInt),((integers e).2 : GaussianInt)) := by
  by_cases h : e.val.1<e.val.2
  · simp only [gaussianPsiFast,integers,h,ite_true,raw_int]
  · simp only [gaussianPsiFast,integers,h,ite_false,raw_int,backwardsGaussian,star_intCast,Int.cast_neg]

def integerBracket (u v : ℤ × ℤ) : ℤ := u.1*v.2-u.2*v.1

theorem intBracket_cast (e f : Dart) :
    (integerBracket (integers e) (integers f) : GaussianInt) = gbracket (gaussianPsi e) (gaussianPsi f) := by
  rw [←fast_spec e,←fast_spec f,int_spec e,int_spec f]
  simp [integerBracket,gbracket]

def integerTerm (p : LocalPerm) : ℤ :=
  ∏ i : Fin 11, integerBracket (integers ((assemble p).val (up i))) (integers ((assemble p).val (reverse (up i))))

def integerSum : ℤ := nestedListSum (fun i => Equiv.Perm (Neighbor i)) localList integerTerm

theorem intNum_cast : (integerSum : GaussianInt)=gaussianNumerator := by
  unfold integerSum
  rw [nestedListSum_eq _ _ localList_nodup all_localList,nestedSum_eq,num_permutations]
  simp only [integerTerm,Int.cast_sum,Int.cast_prod,intBracket_cast]

end ZeroAmplitude
