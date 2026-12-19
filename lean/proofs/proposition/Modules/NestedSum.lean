import LocalPermutations
import Mathlib.Data.Fin.Tuple.Basic

open scoped BigOperators

namespace ZeroAmplitude

def nestedSum {M : Type*} [AddCommMonoid M] :
    {n : ℕ} → (α : Fin n → Type) → (∀ i, Fintype (α i)) → ((∀ i, α i) → M) → M
  | 0, _, _, f => f (fun i => i.elim0)
  | n+1, α, inst, f =>
    @Finset.sum _ _ _ (@Finset.univ _ (inst 0)) fun v =>
      nestedSum (fun i : Fin n => α i.succ) (fun i => inst i.succ) (fun tail => f (Fin.cons v tail))

theorem nestedSum_eq {M : Type*} [AddCommMonoid M] :
    ∀ {n : ℕ} (α : Fin n → Type) [inst : ∀ i, Fintype (α i)] (f : (∀ i, α i) → M),
       nestedSum α inst f = ∑ k : ∀ i, α i, f k := by
  classical
  intro n
  induction n with
  | zero =>
    intro α inst f
    have h : ∀ (k : ∀ i, α i), k = fun i => i.elim0 := by
      intro k
      funext i
      exact i.elim0
    rw [nestedSum,Finset.sum_congr rfl (fun k _ => congrArg f (h k))]
    simp
  | succ n ih =>
    intro α inst f
    rw [nestedSum]
    have he := Fintype.sum_equiv (Fin.consEquiv α) (fun t => f (Fin.cons t.1 t.2)) f (fun _ => rfl)
    rw [Fintype.sum_prod_type] at he
    rw [←he]
    apply Finset.sum_congr rfl
    intro i _
    exact ih (fun i : Fin n => α i.succ) _

end ZeroAmplitude
