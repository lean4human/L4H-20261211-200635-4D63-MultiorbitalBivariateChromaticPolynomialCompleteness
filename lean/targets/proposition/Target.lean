import Mathlib

def wishpool_target_prop : Prop := by
  classical
  let graph {n : ℕ} (edges : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) :=
    SimpleGraph.fromRel (fun u v => (u, v) ∈ edges)
  let fixedCount {n : ℕ} (edges : Finset (Fin n × Fin n))
      (permutation : Equiv.Perm (Fin n)) (x y : ℕ) : ℕ :=
    (Finset.univ.filter fun coloring : Fin n → Fin x =>
      (∀ e ∈ edges, ¬ (coloring e.1 = coloring e.2 ∧ (coloring e.1).val < y)) ∧
        ∀ v, coloring (permutation v) = coloring v).card
  exact
    ∃ (G : Type) (groupStructure : Group G) (groupFintype : Fintype G),
      letI : Group G := groupStructure
      letI : Fintype G := groupFintype
      let multiorbitalAt {n : ℕ} (edges : Finset (Fin n × Fin n))
          (action : G →* Equiv.Perm (Fin n)) (x y : ℕ) : ℚ :=
        letI : Fintype (Subgroup G) := Fintype.ofInjective SetLike.coe SetLike.coe_injective
        ∑ H : Subgroup G, (Nat.card H : ℚ)⁻¹ *
          ∑ g ∈ Finset.univ.filter (· ∈ H), (fixedCount edges (action g) x y : ℚ)
      ∃ (n m : ℕ) (edgesA : Finset (Fin n × Fin n)) (edgesB : Finset (Fin m × Fin m))
        (actionA : G →* Equiv.Perm (Fin n)) (actionB : G →* Equiv.Perm (Fin m)),
        (∀ e ∈ edgesA, e.1 < e.2) ∧
        (∀ e ∈ edgesB, e.1 < e.2) ∧
        (∀ g u v, (graph edgesA).Adj (actionA g u) (actionA g v) ↔ (graph edgesA).Adj u v) ∧
        (∀ g u v, (graph edgesB).Adj (actionB g u) (actionB g v) ↔ (graph edgesB).Adj u v) ∧
        Function.Injective actionA ∧ Function.Injective actionB ∧
        (∀ x y : ℕ, y ≤ x → multiorbitalAt edgesA actionA x y =
          multiorbitalAt edgesB actionB x y) ∧
        ¬ (∃ e : graph edgesA ≃g graph edgesB, ∀ g v, e (actionA g v) = actionB g (e v))
