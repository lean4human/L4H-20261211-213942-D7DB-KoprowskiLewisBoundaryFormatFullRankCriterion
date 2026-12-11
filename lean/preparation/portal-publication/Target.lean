import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (F : Type*) [Field F] (s : ℕ), 2 ≤ s →
    ∀ (columnDegree : ℕ) (degrees : Fin s → ℕ),
      let K := AlgebraicClosure F
      let Rows := Fin (columnDegree + Finset.sum (Finset.univ : Finset (Fin s)) degrees + 1)
      let Columns := Fin (columnDegree + 1)
      let Indices := (axis : Fin s) → Fin (degrees axis + 1)
      let Coefficients := (axis : Fin s) → Fin (degrees axis + 1) → K
      ∀ (entries : Rows → Columns → Indices → F),
        let contracted : Coefficients → Rows → Columns → K :=
          fun coefficients row column =>
            Finset.sum (Finset.univ : Finset Indices) fun indices =>
              algebraMap F K (entries row column indices) *
                Finset.prod (Finset.univ : Finset (Fin s)) fun axis =>
                  coefficients axis (indices axis)
        let evaluate : (Rows → K) → (Columns → K) → Coefficients → K :=
          fun rowVector columnVector coefficients =>
            Finset.sum (Finset.univ : Finset Rows) fun row =>
              Finset.sum (Finset.univ : Finset Columns) fun column =>
                rowVector row * contracted coefficients row column * columnVector column
        (¬ ∃ (rowVector : Rows → K) (columnVector : Columns → K)
            (coefficients : Coefficients),
          rowVector ≠ 0 ∧ columnVector ≠ 0 ∧ (∀ axis, coefficients axis ≠ 0) ∧
          (∀ replacement : Rows → K, evaluate replacement columnVector coefficients = 0) ∧
          (∀ replacement : Columns → K, evaluate rowVector replacement coefficients = 0) ∧
          (∀ (axis : Fin s) (replacement : Fin (degrees axis + 1) → K),
            evaluate rowVector columnVector (Function.update coefficients axis replacement) = 0)) ↔
        ∀ (coefficients : Coefficients), (∀ axis, coefficients axis ≠ 0) →
          ∀ (columnVector : Columns → K),
            (∀ row, Finset.sum (Finset.univ : Finset Columns) (fun column =>
              contracted coefficients row column * columnVector column) = 0) →
            columnVector = 0
