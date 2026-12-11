-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalCompletenessRefutation

open D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalCompletenessRefutation

private theorem fixedCount_eq {n : ℕ} (edges : Finset (Fin n × Fin n))
    (permutation : Equiv.Perm (Fin n)) (x y : ℕ) :
    fixedCount edges permutation x y = (by
      classical
      exact (Finset.univ.filter fun coloring : Fin n → Fin x =>
        (∀ e ∈ edges, ¬ (coloring e.1 = coloring e.2 ∧ (coloring e.1).val < y)) ∧
          ∀ v, coloring (permutation v) = coloring v).card) := by
  unfold fixedCount
  apply congrArg Finset.card
  ext coloring
  simp only [Finset.mem_filter] <;> rfl

private theorem evaluate_multiorbital {G : Type} [Group G] [Fintype G]
    {n x y : ℕ} (A : GraphAction G n) (admissible : y ≤ x) :
    evaluate x y (multiorbital A) = (by
      classical
      letI : Fintype (Subgroup G) := Fintype.ofInjective SetLike.coe SetLike.coe_injective
      exact ∑ H : Subgroup G, (Nat.card H : ℚ)⁻¹ *
        ∑ g ∈ Finset.univ.filter (· ∈ H),
          ((Finset.univ.filter fun coloring : Fin n → Fin x =>
            (∀ e ∈ A.edges, ¬ (coloring e.1 = coloring e.2 ∧ (coloring e.1).val < y)) ∧
              ∀ v, coloring (A.action g v) = coloring v).card : ℚ)) := by
  classical
  have evaluate_scalar (r : ℚ) : evaluate x y (Polynomial.C (Polynomial.C r)) = r := by
    simp [evaluate]
  unfold multiorbital
  simp only [map_sum, map_mul, evaluate_cyclePolynomial _ _ admissible,
    evaluate_scalar, fixedCount_eq]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  by_contra noPair
  apply result
  unfold claim
  intro n m A B _ _ faithfulA faithfulB equalPolynomials
  by_contra noIso
  apply noPair
  unfold wishpool_target_prop
  refine ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, n, m,
    A.edges, B.edges, A.action, B.action, A.ordered, B.ordered,
    A.preserves, B.preserves, faithfulA, faithfulB, ?_, noIso⟩
  intro x y admissible
  have equalEvaluations := congrArg (evaluate x y) equalPolynomials
  rw [evaluate_multiorbital A admissible, evaluate_multiorbital B admissible] at equalEvaluations
  exact equalEvaluations
