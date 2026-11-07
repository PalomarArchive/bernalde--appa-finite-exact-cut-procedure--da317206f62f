module

public import AppendixAMonolithic
public import AppendixAProcedureControls

@[expose] public section

/-! Exact aliases of accepted source statements; no import of Challenge. -/
noncomputable section
open scoped BigOperators
open Classical Filter Function Set

namespace AppendixAPaths
open scoped BigOperators

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_connectedCheck_eq_true_iff {n : ℕ} (E : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) : connectedCheck E S = true ↔ AppendixA.connected E S := by
  exact AppendixAPaths.connectedCheck_eq_true_iff (n := n) (E := E) (S := S)

end AppendixAPaths

namespace AppendixATheory


/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_allFiberCheck_eq_true_iff {n m : ℕ} (E : Finset (Fin n × Fin n))
    (A : Alpha n m) : allFiberCheck E A = true ↔ ∀ j, AppendixA.connected E (fiber A j) := by
  exact AppendixATheory.allFiberCheck_eq_true_iff (n := n) (m := m) (E := E) (A := A)

end AppendixATheory

namespace AppendixATheory
open scoped BigOperators

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_cutHolds_iff_sourceCutRow {n m : ℕ} (E : Finset (Fin n × Fin n))
    (c : FiberCut n m) (A : Alpha n m) : cutHolds E c A ↔ sourceCutRow E c A := by
  exact AppendixATheory.cutHolds_iff_sourceCutRow (n := n) (m := m) (E := E) (c := c) (A := A)

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_rejectedCut_valid {n m : ℕ} (E : Finset (Fin n × Fin n)) (A : Alpha n m)
    (hbad : ¬ ∀ j, AppendixA.connected E (fiber A j)) : validCut E (rejectedCut E A hbad) := by
  exact AppendixATheory.rejectedCut_valid (n := n) (m := m) (E := E) (A := A) (hbad := hbad)

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_retainCut_card_lt {n m : ℕ} (E : Finset (Fin n × Fin n))
    (pool : Finset (Alpha n m)) (A : Alpha n m) (hA : A ∈ pool)
    (hbad : ¬ ∀ j, AppendixA.connected E (fiber A j)) :
    (retainCut E (rejectedCut E A hbad) pool).card < pool.card := by
  exact AppendixATheory.retainCut_card_lt (n := n) (m := m) (E := E) (pool := pool) (A := A) (hA := hA) (hbad := hbad)

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_cutRun_correct {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (check : Alpha n m → Bool)
    (hcheck : ∀ A, check A = true ↔ ∀ j, AppendixA.connected E (fiber A j))
    (fuel : ℕ) (pool : Finset (Alpha n m)) (history : List (FiberCut n m))
    (hsize : pool.card ≤ fuel)
    (hmaster : ∀ A ∈ pool, RelaxedMaster E L k A)
    (hretain : ∀ A, Embedding E L k A → A ∈ pool)
    (hh : ∀ c ∈ history, validCut E c) :
    AnswerCorrect E L k (cutRun E check hcheck fuel pool history).answer ∧
    (∀ c ∈ (cutRun E check hcheck fuel pool history).history, validCut E c) ∧
    (cutRun E check hcheck fuel pool history).steps ≤ pool.card := by
  exact AppendixATheory.cutRun_correct (n := n) (m := m) (E := E) (L := L) (k := k) (check := check) (hcheck := hcheck) (fuel := fuel) (pool := pool) (history := history) (hsize := hsize) (hmaster := hmaster) (hretain := hretain) (hh := hh)

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_masterPool_iff_source_rows {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (history : List (FiberCut n m))
    (A : Alpha n m) : A ∈ masterPool E L k history ↔
      ∃ Z w, RepairedMasterRows E L k A Z w ∧ ∀ c ∈ history, sourceCutRow E c A := by
  exact AppendixATheory.masterPool_iff_source_rows (n := n) (m := m) (E := E) (L := L) (k := k) (history := history) (A := A)

end AppendixATheory

namespace AppendixATheory


/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_solveEmbedding_correct {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) :
    AnswerCorrect E L k (solveEmbedding E L k).answer ∧
    (∀ c ∈ (solveEmbedding E L k).history, validCut E c) ∧
    (solveEmbedding E L k).steps ≤ (masterPool E L k []).card := by
  exact AppendixATheory.solveEmbedding_correct (n := n) (m := m) (E := E) (L := L) (k := k)

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_solveEmbedding_none_iff {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) :
    (solveEmbedding E L k).answer = none ↔ ¬ ∃ A, Embedding E L k A := by
  exact AppendixATheory.solveEmbedding_none_iff (n := n) (m := m) (E := E) (L := L) (k := k)

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_solveEmbedding_some_optimal {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (A : Alpha n m)
    (ha : (solveEmbedding E L k).answer = some A) :
    Embedding E L k A ∧ ∀ B, Embedding E L k B → footprint A ≤ footprint B := by
  exact AppendixATheory.solveEmbedding_some_optimal (n := n) (m := m) (E := E) (L := L) (k := k) (A := A) (ha := ha)

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_solveEmbedding_terminal : ∀ {n m : Nat} (E : Finset.{0} (Prod.{0, 0} (Fin n) (Fin n)))
  (L : Finset.{0} (Prod.{0, 0} (Fin m) (Fin m))) (k : Nat),
  @AppendixATheory.solveEmbedding_terminal.match_1.{1} n m (fun (x : Option.{0} (AppendixATheory.Alpha n m)) => Prop)
    (@AppendixATheory.ProcedureResult.answer n m (@AppendixATheory.solveEmbedding n m E L k))
    (fun (_ : Unit) =>
      @Eq.{1} (Finset.{0} (AppendixATheory.Alpha n m))
        (@AppendixATheory.masterPool n m E L k
          (@AppendixATheory.ProcedureResult.history n m (@AppendixATheory.solveEmbedding n m E L k)))
        (@EmptyCollection.emptyCollection.{0} (Finset.{0} (AppendixATheory.Alpha n m))
          (@Finset.instEmptyCollection.{0} (AppendixATheory.Alpha n m))))
    fun (A : AppendixATheory.Alpha n m) =>
    And
      (@Membership.mem.{0, 0} (AppendixATheory.Alpha n m) (Finset.{0} (AppendixATheory.Alpha n m))
        (@SetLike.instMembership.{0, 0} (Finset.{0} (AppendixATheory.Alpha n m)) (AppendixATheory.Alpha n m)
          (@Finset.instSetLike.{0} (AppendixATheory.Alpha n m)))
        (@AppendixATheory.masterPool n m E L k
          (@AppendixATheory.ProcedureResult.history n m (@AppendixATheory.solveEmbedding n m E L k)))
        A)
      (@Eq.{1} Bool (@AppendixATheory.allFiberCheck n m E A) Bool.true) := by
  exact AppendixATheory.solveEmbedding_terminal

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_solveEmbedding_history_preserves {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (A : Alpha n m) (hA : Embedding E L k A) :
    A ∈ masterPool E L k (solveEmbedding E L k).history ∧
    ∀ c ∈ (solveEmbedding E L k).history, sourceCutRow E c A := by
  exact AppendixATheory.solveEmbedding_history_preserves (n := n) (m := m) (E := E) (L := L) (k := k) (A := A) (hA := hA)

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_solveEmbedding_rejection_bound {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) :
    (solveEmbedding E L k).steps ≤ 2 ^ (n * m) := by
  exact AppendixATheory.solveEmbedding_rejection_bound (n := n) (m := m) (E := E) (L := L) (k := k)

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_solveEmbedding_full_cap_none_iff {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) :
    (solveEmbedding E L n).answer = none ↔ ¬ ∃ A k, Embedding E L k A := by
  exact AppendixATheory.solveEmbedding_full_cap_none_iff (n := n) (m := m) (E := E) (L := L)

end AppendixATheory

namespace AppendixATheory
open scoped BigOperators

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_returned_monolithic_optimum {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (hl : LoopFree L) (A : Alpha n m)
    (ha : (solveEmbedding E L k).answer = some A) :
    ∃ D G, MonolithicOptimal E L k A D G := by
  exact AppendixATheory.returned_monolithic_optimum (n := n) (m := m) (E := E) (L := L) (k := k) (hl := hl) (A := A) (ha := ha)

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_returned_none_iff_monolithic_infeasible {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (hl : LoopFree L) :
    (solveEmbedding E L k).answer = none ↔ ¬ ∃ A D G, MonolithicRows E L k A D G := by
  exact AppendixATheory.returned_none_iff_monolithic_infeasible (n := n) (m := m) (E := E) (L := L) (k := k) (hl := hl)

end AppendixATheory

namespace AppendixATheory


/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_exactMin_singleton {n m : ℕ} (A : Alpha n m)
    (h : ({A} : Finset (Alpha n m)).Nonempty) : exactMin {A} h = A := by
  exact AppendixATheory.exactMin_singleton (n := n) (m := m) (A := A) (h := h)

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_singleton_rejection_control {n m : ℕ} (E : Finset (Fin n × Fin n))
    (check : Alpha n m → Bool)
    (hcheck : ∀ A, check A = true ↔ ∀ j, AppendixA.connected E (fiber A j))
    (A : Alpha n m) (hc : check A = false) :
    (cutRun E check hcheck 1 {A} []).answer = none ∧
    (cutRun E check hcheck 1 {A} []).steps = 1 ∧
    (cutRun E check hcheck 1 {A} []).history.length = 1 := by
  exact AppendixATheory.singleton_rejection_control (n := n) (m := m) (E := E) (check := check) (hcheck := hcheck) (A := A) (hc := hc)

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_disconnected_checker_rejects : allFiberCheck twoEdges allOneFiber = false := by
  exact AppendixATheory.disconnected_checker_rejects 

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_disconnected_actual_one_rejection :
    (cutRun twoEdges (allFiberCheck twoEdges) (allFiberCheck_eq_true_iff twoEdges)
      1 {allOneFiber} []).answer = none ∧
    (cutRun twoEdges (allFiberCheck twoEdges) (allFiberCheck_eq_true_iff twoEdges)
      1 {allOneFiber} []).steps = 1 ∧
    (cutRun twoEdges (allFiberCheck twoEdges) (allFiberCheck_eq_true_iff twoEdges)
      1 {allOneFiber} []).history.length = 1 := by
  exact AppendixATheory.disconnected_actual_one_rejection 

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_reversed_procedure_optimum : ∃ A,
    (solveEmbedding reversedPhysical twoLogical 1).answer = some A ∧ footprint A = 2 := by
  exact AppendixATheory.reversed_procedure_optimum 

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_empty_logical_procedure {n : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin 0 × Fin 0)) (k : ℕ) : ∃ A,
    (solveEmbedding E L k).answer = some A ∧ footprint A = 0 := by
  exact AppendixATheory.empty_logical_procedure (n := n) (E := E) (L := L) (k := k)

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_zero_cap_procedure {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (hm : 0 < m) : (solveEmbedding E L 0).answer = none := by
  exact AppendixATheory.zero_cap_procedure (n := n) (m := m) (E := E) (L := L) (hm := hm)

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_impossible_size_procedure {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (hsize : n < m) :
    (solveEmbedding E L k).answer = none := by
  exact AppendixATheory.impossible_size_procedure (n := n) (m := m) (E := E) (L := L) (k := k) (hsize := hsize)

end AppendixATheory

