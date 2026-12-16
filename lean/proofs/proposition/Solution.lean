import Target
import BoundaryRankHelpers

open scoped BigOperators
open BoundaryRank

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro F _ s _ d degrees
  dsimp only
  intro entries
  let K := AlgebraicClosure F
  let R := Fin (d + ∑ i, degrees i + 1)
  let C := Fin (d + 1)
  let J (i : Fin s) := Fin (degrees i + 1)
  let Z := (i : Fin s) → J i → K
  let M (z : Z) (r : R) (b : C) : K :=
    ∑ ind : (i : Fin s) → J i, algebraMap F K (entries r b ind) * (∏ i, z i (ind i))
  let E (x : R → K) (y : C → K) (z : Z) : K :=
    ∑ r, ∑ b, x r * M z r b * y b
  change (¬ ∃ (x : R → K) (y : C → K) (z : Z), x ≠ 0 ∧ y ≠ 0 ∧
    (∀ i, z i ≠ 0) ∧ (∀ u, E u y z = 0) ∧ (∀ v, E x v z = 0) ∧
    (∀ i v, E x y (Function.update z i v) = 0)) ↔
    ∀ (z : Z), (∀ i, z i ≠ 0) → ∀ (y : C → K),
      (∀ r, ∑ b, M z r b * y b = 0) → y = 0
  have expandRow (x : R → K) (y : C → K) (z : Z) :
      E x y z = rowForm (fun r => ∑ b, M z r b * y b) x := by
    simp only [E, rowForm, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
  constructor
  · intro nd z hz y hy
    by_contra hyne
    obtain ⟨yPivot, hyPivot⟩ := exists_nonzero_coordinate y hyne
    choose zPivot hzPivot using fun i : Fin s => exists_nonzero_coordinate (z i) (hz i)
    let W := Other yPivot ⊕ (Σ i : Fin s, Other (zPivot i))
    let forms : W → (R → K) →ₗ[K] K := fun
      | .inl b => rowForm (fun r => ∑ k, M z r k * (Pi.single b.val 1 : C → K) k)
      | .inr t => rowForm (fun r => ∑ k,
          M (Function.update z t.1 (Pi.single t.2.val 1)) r k * y k)
    have hdim : Fintype.card W < Fintype.card R := by
      have hR : Fintype.card R = d + (∑ i, degrees i) + 1 := Fintype.card_fin _
      have hC : Fintype.card C = d + 1 := Fintype.card_fin _
      have haxes : ∑ i : Fin s, Fintype.card (Other (zPivot i)) = ∑ i, degrees i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [card_other]
        have hJ : Fintype.card (J i) = degrees i + 1 := Fintype.card_fin _
        rw [hJ, Nat.add_sub_cancel]
      change Fintype.card (Other yPivot ⊕ (Σ i : Fin s, Other (zPivot i))) <
        Fintype.card R
      rw [Fintype.card_sum, Fintype.card_sigma, card_other, hC, haxes, hR]
      omega
    obtain ⟨x, hx, hforms⟩ := exists_common_kernel forms hdim
    have allRows (u : R → K) : E u y z = 0 := by
      rw [expandRow]
      simp [rowForm, hy]
    let lp : (C → K) →ₗ[K] K :=
      { toFun := fun v => E x v z
        map_add' := by
          intro u v
          simp [E, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro c v
          simp only [E, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring }
    have col_basis (b : C) : E x (Pi.single b 1) z = 0 := by
      apply omit_one y (fun k => E x (Pi.single k 1) z) yPivot hyPivot
      · exact (linear_on_basis lp y).symm.trans (allRows x)
      · intro k hk
        rw [expandRow]
        exact hforms (.inl ⟨k, hk⟩)
    have allColumns (u : C → K) : E x u z = 0 := by
      have hu : E x u z = ∑ b, u b * E x (Pi.single b 1) z := linear_on_basis lp u
      simp [col_basis] at hu
      exact hu
    have allAxes (i : Fin s) (v : J i → K) :
        E x y (Function.update z i v) = 0 := by
      let ai : (J i → K) →ₗ[K] K :=
        { toFun := fun u => E x y (Function.update z i u)
          map_add' := by
            intro u v
            simp only [E, M]
            simp_rw [update_product (K := K) (J := J) z i]
            simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
          map_smul' := by
            intro c u
            have scale (r : R) (b : C) :
                M (Function.update z i (c • u)) r b =
                  c * M (Function.update z i u) r b := by
              simp only [M]
              simp_rw [update_product (K := K) (J := J) z i]
              simp only [Pi.smul_apply, smul_eq_mul]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro ind _
              ring
            simp only [E, RingHom.id_apply, smul_eq_mul, scale]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro r _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            ring }
      have hbasis (j : J i) : ai (Pi.single j 1) = 0 := by
        apply omit_one (z i) (fun k => ai (Pi.single k 1)) (zPivot i) (hzPivot i)
        · rw [← linear_on_basis ai]
          change E x y (Function.update z i (z i)) = 0
          rw [Function.update_eq_self]
          exact allRows x
        · intro k hk
          change E x y (Function.update z i (Pi.single k 1)) = 0
          rw [expandRow]
          exact hforms (.inr ⟨i, ⟨k, hk⟩⟩)
      change ai v = 0
      rw [linear_on_basis ai]
      simp [hbasis]
    exact nd ⟨x, y, z, hx, hyne, hz, allRows, allColumns, allAxes⟩
  · intro full w
    obtain ⟨x, y, z, _, hy, hz, hrows, _, _⟩ := w
    apply hy
    apply full z hz y
    intro r
    have e := hrows (Pi.single r 1)
    rw [expandRow, rowForm_single] at e
    exact e
