import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Pi

open scoped BigOperators

namespace BoundaryRank

theorem exists_common_kernel {K R J : Type*} [Field K] [Fintype R] [Fintype J]
    (forms : J → (R → K) →ₗ[K] K) (hcard : Fintype.card J < Fintype.card R) :
    ∃ x : R → K, x ≠ 0 ∧ ∀ j, forms j x = 0 := by
  classical
  by_contra! h
  let L : (R → K) →ₗ[K] J → K := LinearMap.pi forms
  have hinj : Function.Injective L := by
    intro x y hxy
    apply sub_eq_zero.mp
    by_contra hne
    obtain ⟨j, hj⟩ := h (x - y) hne
    apply hj
    have hz := congrFun hxy j
    change forms j x = forms j y at hz
    rw [map_sub, hz, sub_self]
  have hd := L.finrank_le_finrank_of_injective hinj
  simp [Module.finrank_fintype_fun_eq_card] at hd
  exact (not_le_of_gt hcard) hd

def rowForm {K R : Type*} [Field K] [Fintype R] (weights : R → K) :
    (R → K) →ₗ[K] K where
  toFun x := ∑ i, x i * weights i
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [mul_assoc, Finset.mul_sum]

theorem rowForm_single {K R : Type*} [Field K] [Fintype R] [DecidableEq R]
    (weights : R → K) (r : R) : rowForm weights (Pi.single r 1) = weights r := by
  classical
  simp [rowForm, Pi.single_apply, ite_mul]

theorem omit_one {K J : Type*} [Field K] [Fintype J] [DecidableEq J]
    (w f : J → K) (p : J) (hp : w p ≠ 0)
    (hsum : ∑ i, w i * f i = 0) (hzero : ∀ i, i ≠ p → f i = 0) :
    ∀ i, f i = 0 := by
  have hq : w p * f p = 0 := by
    simpa [Finset.sum_eq_single p (fun b _ hb => mul_eq_zero_of_right _ (hzero b hb))
      (by simp : p ∉ (Finset.univ : Finset J) → w p * f p = 0)] using hsum
  have hq' := (mul_eq_zero.mp hq).resolve_left hp
  intro i
  by_cases hi : i = p
  · simpa only [hi] using hq'
  · exact hzero i hi

def Other {J : Type*} (p : J) := {i : J // i ≠ p}

noncomputable instance {J : Type*} [Fintype J] (p : J) : Fintype (Other p) := by
  classical
  unfold Other
  infer_instance

theorem card_other {J : Type*} [Fintype J] (p : J) :
    Fintype.card (Other p) = Fintype.card J - 1 := by
  classical
  change Fintype.card {i : J // ¬ (fun t => t = p) i} = _
  rw [Fintype.card_subtype_compl (fun i : J => i = p)]
  simp

theorem update_product {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    {J : I → Type*} (base : ∀ i, J i → K)
    (a : I) (v : J a → K) (ind : ∀ i, J i) :
    (∏ i, Function.update base a v i (ind i)) =
      v (ind a) * (∏ i ∈ (Finset.univ : Finset I).erase a, base i (ind i)) := by
  have eq_erase : (∏ i ∈ (Finset.univ : Finset I).erase a, Function.update base a v i (ind i)) =
      ∏ i ∈ (Finset.univ : Finset I).erase a, base i (ind i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), eq_erase, Function.update_self]

theorem linear_on_basis {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (L : (I → K) →ₗ[K] K) (v : I → K) :
    L v = ∑ i, v i * L (Pi.single i 1) := by
  have h : (∑ i : I, v i • Pi.single i (1 : K)) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  simpa using congrArg L h.symm

theorem exists_nonzero_coordinate {K I : Type*} [Zero K] (v : I → K) (h : v ≠ 0) :
    ∃ j, v j ≠ 0 := by
  classical
  by_contra! e
  exact h (funext e)

end BoundaryRank
