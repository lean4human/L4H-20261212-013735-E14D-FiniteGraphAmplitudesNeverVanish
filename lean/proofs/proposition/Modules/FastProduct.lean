import RealArithmetic

open scoped BigOperators

namespace ZeroAmplitude

def edgeTerm (p : LocalPerm) (i : Fin 11) : ℤ :=
  integerBracket (integers ((assemble p).val (up i))) (integers ((assemble p).val (reverse (up i))))

def shortProduct : {n : ℕ} → (Fin n → ℤ) → ℤ
  | 0, _ => 1
  | _+1, f =>
      let a := f 0
      if a=0 then 0 else a*shortProduct (fun i => f i.succ)

theorem shortProduct_eq : ∀ {n : ℕ} (f : Fin n → ℤ), shortProduct f = ∏ i, f i := by
  intro n
  induction n with
  | zero => intro f; simp [shortProduct]
  | succ n ih =>
    intro f
    rw [shortProduct,Fin.prod_univ_succ,ih]
    split
    · next h => rw [h,zero_mul]
    · rfl

def shortIntegerSum : ℤ :=
  nestedListSum (fun i => Equiv.Perm (Neighbor i)) localList (fun p => shortProduct (edgeTerm p))

theorem shortIntegerSum_eq : shortIntegerSum = integerSum := by
  unfold shortIntegerSum integerSum
  simp_rw [shortProduct_eq,edgeTerm]
  rfl

end ZeroAmplitude
