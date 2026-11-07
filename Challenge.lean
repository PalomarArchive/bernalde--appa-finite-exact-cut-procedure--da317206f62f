module

public import Mathlib

@[expose] public section

/-! Independent source-definition surface for the exact advertised obligations.
Computational definitions retain their full source bodies. Only the advertised
theorems contain deliberate holes. Solution never imports this module. -/
noncomputable section
open scoped BigOperators
open Classical Filter Function Set

namespace Chapter10
open scoped BigOperators

def bit (b : Bool) : ℝ := if b then 1 else 0

end Chapter10

namespace AppendixA
open scoped BigOperators

def adjacent {n : ℕ} (E : Finset (Fin n × Fin n)) (a b : Fin n) : Prop :=
  (a,b) ∈ E ∨ (b,a) ∈ E

def fiberStep {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a b : Fin n) : Prop := a ∈ S ∧ b ∈ S ∧ adjacent E a b

def connected {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (fiberStep E S) a b

def boundary {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun b => b ∉ S ∧ ∃ a ∈ S, adjacent E a b)

end AppendixA

namespace AppendixATheory
open scoped BigOperators

abbrev Alpha (n m : ℕ) := Fin n → Fin m → Bool

def fiber {n m : ℕ} (A : Alpha n m) (j : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun i => A i j = true)

def RowBounds {n m : ℕ} (k : ℕ) (A : Alpha n m) : Prop :=
  (∀ i, (Finset.univ.filter (fun j => A i j = true)).card ≤ 1) ∧
  ∀ j, (fiber A j).Nonempty ∧ (fiber A j).card ≤ k

def EdgeCoverage {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (A : Alpha n m) : Prop :=
  ∀ j l, AppendixA.adjacent L j l →
    ∃ a ∈ fiber A j, ∃ b ∈ fiber A l, AppendixA.adjacent E a b

def NeighborRows {n m : ℕ} (E : Finset (Fin n × Fin n)) (A : Alpha n m) : Prop :=
  ∀ j, 1 < (fiber A j).card → ∀ a ∈ fiber A j,
    ∃ b ∈ fiber A j, AppendixA.adjacent E a b

def RelaxedMaster {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (A : Alpha n m) : Prop :=
  RowBounds k A ∧ EdgeCoverage E L A ∧ NeighborRows E A

def Embedding {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (A : Alpha n m) : Prop :=
  RowBounds k A ∧ EdgeCoverage E L A ∧
    ∀ j, AppendixA.connected E (fiber A j)

def footprint {n m : ℕ} (A : Alpha n m) : ℕ :=
  (Finset.univ.filter (fun i => ∃ j, A i j = true)).card

def LoopFree {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ a, ¬ AppendixA.adjacent E a a

abbrev OrientedEdge (n : ℕ) := (Fin n × Fin n) × Bool

def edgeOptions {n : ℕ} (E : Finset (Fin n × Fin n)) : Finset (OrientedEdge n) :=
  E.product Finset.univ

def firstEnd {n : ℕ} (x : OrientedEdge n) : Fin n := if x.2 then x.1.2 else x.1.1

def secondEnd {n : ℕ} (x : OrientedEdge n) : Fin n := if x.2 then x.1.1 else x.1.2

def ProductRows (a b g : Bool) : Prop :=
  Chapter10.bit g ≤ Chapter10.bit a ∧ Chapter10.bit g ≤ Chapter10.bit b ∧
    Chapter10.bit a + Chapter10.bit b - 1 ≤ Chapter10.bit g

abbrev EdgeAux (n m : ℕ) := (Fin m × Fin m) → OrientedEdge n → Bool

def DeltaRows {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (A : Alpha n m) (D : EdgeAux n m) : Prop :=
  (∀ l ∈ L, ∀ x ∈ edgeOptions E,
    ProductRows (A (firstEnd x) l.1) (A (secondEnd x) l.2) (D l x)) ∧
  ∀ l ∈ L, (1 : ℝ) ≤ ∑ x ∈ edgeOptions E, Chapter10.bit (D l x)

def SelectedEdgeRows {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (A : Alpha n m) (Z : EdgeAux n m) : Prop :=
  ∀ l ∈ L, (∑ x ∈ edgeOptions E, Chapter10.bit (Z l x)) = 1 ∧
    ∀ x ∈ edgeOptions E,
      Chapter10.bit (Z l x) ≤ Chapter10.bit (A (firstEnd x) l.1) ∧
      Chapter10.bit (Z l x) ≤ Chapter10.bit (A (secondEnd x) l.2)

def incidentBit {n m : ℕ} (E : Finset (Fin n × Fin n)) (A : Alpha n m)
    (j : Fin m) (a : Fin n) (x : Fin n × Bool) : Bool :=
  decide ((if x.2 then (x.1,a) else (a,x.1)) ∈ E) && A x.1 j

def incidentSum {n m : ℕ} (E : Finset (Fin n × Fin n)) (A : Alpha n m)
    (j : Fin m) (a : Fin n) : ℝ :=
  ∑ x : Fin n × Bool, Chapter10.bit (incidentBit E A j a x)

def WRows {n m : ℕ} (E : Finset (Fin n × Fin n)) (A : Alpha n m)
    (w : Fin m → Bool) : Prop :=
  ∀ j, ((fiber A j).card : ℝ) - (n : ℝ) * Chapter10.bit (w j) ≤ 1 ∧
    ∀ a, (n : ℝ) * (1 - Chapter10.bit (A a j)) + incidentSum E A j a ≥
      Chapter10.bit (w j)

def RepairedMasterRows {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (A : Alpha n m)
    (Z : EdgeAux n m) (w : Fin m → Bool) : Prop :=
  RowBounds k A ∧ SelectedEdgeRows E L A Z ∧ WRows E A w

def DeltaExclusiveRows {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (D : EdgeAux n m) : Prop :=
  ∀ l ∈ L, ∀ e ∈ E,
    Chapter10.bit (D l (e,false)) + Chapter10.bit (D l (e,true)) ≤ 1

def FullDeltaRows {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (A : Alpha n m) (D : EdgeAux n m) : Prop :=
  DeltaRows E L A D ∧ DeltaExclusiveRows E L D

def LiteralAlphaRows {n m : ℕ} (k : ℕ) (A : Alpha n m) : Prop :=
  (∀ i, (∑ j, Chapter10.bit (A i j)) ≤ 1) ∧
  ∀ j, (1 : ℝ) ≤ (∑ i, Chapter10.bit (A i j)) ∧
    (∑ i, Chapter10.bit (A i j)) ≤ (k : ℝ)

end AppendixATheory

namespace AppendixAPaths
open scoped BigOperators

abbrev NodupVertices (n : ℕ) := {l : List (Fin n) // l.Nodup}

def PathPredicate {n : ℕ} (E : Finset (Fin n × Fin n)) (k : ℕ)
    (a b : Fin n) (p : NodupVertices n) : Prop :=
  a ≠ b ∧ p.val.head? = some a ∧ p.val.getLast? = some b ∧
    List.IsChain (AppendixA.adjacent E) p.val ∧ p.val.length ≤ k

instance pathPredicateDecidable {n : ℕ} (E : Finset (Fin n × Fin n)) (k : ℕ)
    (a b : Fin n) (p : NodupVertices n) : Decidable (PathPredicate E k a b p) := by
  unfold PathPredicate AppendixA.adjacent
  infer_instance

def catalogue {n : ℕ} (E : Finset (Fin n × Fin n)) (k : ℕ)
    (a b : Fin n) : Finset (NodupVertices n) :=
  Finset.univ.filter (PathPredicate E k a b)

def Contains {n : ℕ} (S : Finset (Fin n)) (p : NodupVertices n) : Prop :=
  ∀ v ∈ p.val, v ∈ S

def interior {n : ℕ} (a b : Fin n) (p : NodupVertices n) : Finset (Fin n) :=
  p.val.toFinset \ {a,b}

instance containsDecidable {n : ℕ} (S : Finset (Fin n)) (p : NodupVertices n) :
    Decidable (Contains S p) := by unfold Contains; infer_instance

def connectedCheck {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : Bool :=
  decide (∀ a ∈ S, ∀ b ∈ S, a = b ∨
    ∃ p ∈ catalogue E n a b, Contains S p)

def selected {n : ℕ} (S : Finset (Fin n)) (v : Fin n) : ℝ := if v ∈ S then 1 else 0

abbrev Gamma (n : ℕ) := Fin n → Fin n → NodupVertices n → Bool

def gammaMass {n : ℕ} (E : Finset (Fin n × Fin n)) (k : ℕ)
    (a b : Fin n) (g : Gamma n) : ℝ :=
  ∑ p ∈ catalogue E k a b, Chapter10.bit (g a b p)

def GammaRows {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (k : ℕ) (g : Gamma n) : Prop :=
  ∀ a b p, p ∈ catalogue E k a b →
    (∀ v ∈ interior a b p, Chapter10.bit (g a b p) ≤ selected S v) ∧
    1 - ((k : ℝ) - 1) + (∑ v ∈ interior a b p, selected S v) ≤ Chapter10.bit (g a b p)

def StaticPairRows {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (k : ℕ) (g : Gamma n) : Prop :=
  ∀ a b, a ≠ b →
    (¬ (catalogue E k a b).Nonempty → selected S a + selected S b ≤ 1) ∧
    (a ∈ S → b ∈ S → selected S a + selected S b + (gammaMass E k a b g - 1) ≤ 2) ∧
    ((catalogue E k a b).Nonempty → ¬ AppendixA.adjacent E a b →
      selected S a + selected S b - gammaMass E k a b g ≤ 1)

def SelectorRows {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (k : ℕ) (g : Gamma n) : Prop := GammaRows E S k g ∧ StaticPairRows E S k g

def LiteralUpperRows {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (k : ℕ) (g : Gamma n) : Prop := ∀ a b, a ≠ b →
  selected S a + selected S b + (gammaMass E k a b g - 1) ≤ 2

def FullSelectorRows {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (k : ℕ) (g : Gamma n) : Prop := SelectorRows E S k g ∧ LiteralUpperRows E S k g

end AppendixAPaths

namespace AppendixATheory
open scoped BigOperators

structure FiberCut (n m : ℕ) where
  index : Fin m
  rejected : Finset (Fin n)

def cutHolds {n m : ℕ} (E : Finset (Fin n × Fin n)) (c : FiberCut n m)
    (A : Alpha n m) : Prop :=
  1 ≤ c.rejected.card - (c.rejected ∩ fiber A c.index).card +
    (AppendixA.boundary E c.rejected ∩ fiber A c.index).card

def validCut {n m : ℕ} (E : Finset (Fin n × Fin n)) (c : FiberCut n m) : Prop :=
  ¬ AppendixA.connected E c.rejected

def sourceCutRow {n m : ℕ} (E : Finset (Fin n × Fin n)) (c : FiberCut n m)
    (A : Alpha n m) : Prop :=
  (1 : ℝ) ≤ (∑ v ∈ c.rejected, (1 - Chapter10.bit (A v c.index))) +
    ∑ v ∈ AppendixA.boundary E c.rejected, Chapter10.bit (A v c.index)

def historyHolds {n m : ℕ} (E : Finset (Fin n × Fin n))
    (history : List (FiberCut n m)) (A : Alpha n m) : Prop :=
  ∀ c ∈ history, cutHolds E c A

def masterPool {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (history : List (FiberCut n m)) :
    Finset (Alpha n m) := by
  classical
  exact Finset.univ.filter (fun A => RelaxedMaster E L k A ∧ historyHolds E history A)

def retainCut {n m : ℕ} (E : Finset (Fin n × Fin n)) (c : FiberCut n m)
    (pool : Finset (Alpha n m)) : Finset (Alpha n m) := by
  classical
  exact pool.filter (cutHolds E c)

def rejectedCut {n m : ℕ} (E : Finset (Fin n × Fin n)) (A : Alpha n m)
    (hbad : ¬ ∀ j, AppendixA.connected E (fiber A j)) : FiberCut n m :=
  ⟨Classical.choose (not_forall.mp hbad),
    fiber A (Classical.choose (not_forall.mp hbad))⟩

def exactMin {n m : ℕ} (pool : Finset (Alpha n m)) (h : pool.Nonempty) : Alpha n m :=
  Classical.choose (Finset.exists_min_image pool footprint h)

/-- One recursive execution records all cuts, including those present initially.
`steps` counts rejected master assignments, not numerical solver calls. -/
structure ProcedureResult (n m : ℕ) where
  answer : Option (Alpha n m)
  history : List (FiberCut n m)
  steps : ℕ

def cutRun {n m : ℕ} (E : Finset (Fin n × Fin n))
    (check : Alpha n m → Bool)
    (hcheck : ∀ A, check A = true ↔ ∀ j, AppendixA.connected E (fiber A j)) :
    ℕ → Finset (Alpha n m) → List (FiberCut n m) → ProcedureResult n m
  | 0, _, history => ⟨none, history, 0⟩
  | fuel + 1, pool, history => by
      classical
      exact if hp : pool.Nonempty then
        let A := exactMin pool hp
        if hc : check A = true then ⟨some A, history, 0⟩ else
          let bad : ¬ ∀ j, AppendixA.connected E (fiber A j) := fun h => hc ((hcheck A).mpr h)
          let c := rejectedCut E A bad
          let result := cutRun E check hcheck fuel (retainCut E c pool) (c :: history)
          ⟨result.answer, result.history, result.steps + 1⟩
      else ⟨none, history, 0⟩

def AnswerCorrect {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) : Option (Alpha n m) → Prop
  | none => ¬ ∃ A, Embedding E L k A
  | some A => Embedding E L k A ∧ ∀ B, Embedding E L k B → footprint A ≤ footprint B

end AppendixATheory

namespace AppendixATheory


def allFiberCheck {n m : ℕ} (E : Finset (Fin n × Fin n)) (A : Alpha n m) : Bool :=
  decide (∀ j, AppendixAPaths.connectedCheck E (fiber A j) = true)

theorem allFiberCheck_eq_true_iff {n m : ℕ} (E : Finset (Fin n × Fin n))
    (A : Alpha n m) : allFiberCheck E A = true ↔ ∀ j, AppendixA.connected E (fiber A j) := by
  sorry

def solveEmbedding {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) : ProcedureResult n m :=
  cutRun E (allFiberCheck E) (allFiberCheck_eq_true_iff E)
    (masterPool E L k []).card (masterPool E L k []) []

abbrev solveEmbedding_terminal.match_1.{u_1} : {n m : Nat} →
  (motive : Option.{0} (AppendixATheory.Alpha n m) → Sort u_1) →
    (x : Option.{0} (AppendixATheory.Alpha n m)) →
      (h_1 : (_ : Unit) → motive (@Option.none.{0} (AppendixATheory.Alpha n m))) →
        (h_2 : (A : AppendixATheory.Alpha n m) → motive (@Option.some.{0} (AppendixATheory.Alpha n m) A)) → motive x :=
fun {n m : Nat} (motive : Option.{0} (AppendixATheory.Alpha n m) → Sort u_1)
    (x : Option.{0} (AppendixATheory.Alpha n m))
    (h_1 : (_ : Unit) → motive (@Option.none.{0} (AppendixATheory.Alpha n m)))
    (h_2 : (A : AppendixATheory.Alpha n m) → motive (@Option.some.{0} (AppendixATheory.Alpha n m) A)) =>
  @Option.casesOn.{u_1, 0} (AppendixATheory.Alpha n m) (fun (x : Option.{0} (AppendixATheory.Alpha n m)) => motive x) x
    (h_1 Unit.unit) fun (val : AppendixATheory.Alpha n m) => h_2 val

theorem solveEmbedding_terminal : ∀ {n m : Nat} (E : Finset.{0} (Prod.{0, 0} (Fin n) (Fin n)))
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
  sorry

end AppendixATheory

namespace AppendixATheory
open scoped BigOperators

abbrev FiberGamma (n m : ℕ) := Fin m → AppendixAPaths.Gamma n

def MonolithicRows {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (A : Alpha n m)
    (D : EdgeAux n m) (G : FiberGamma n m) : Prop :=
  LiteralAlphaRows k A ∧ FullDeltaRows E L A D ∧
    ∀ j, AppendixAPaths.FullSelectorRows E (fiber A j) k (G j)

def totalSize {n m : ℕ} (A : Alpha n m) : ℝ := ∑ i, ∑ j, Chapter10.bit (A i j)

def MonolithicOptimal {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (A : Alpha n m)
    (D : EdgeAux n m) (G : FiberGamma n m) : Prop :=
  MonolithicRows E L k A D G ∧ ∀ B D' G', MonolithicRows E L k B D' G' → totalSize A ≤ totalSize B

def reversedPhysical : Finset (Fin 3 × Fin 3) := {(1,0)}

def twoLogical : Finset (Fin 2 × Fin 2) := {(0,1)}

def twoEdges : Finset (Fin 4 × Fin 4) := {(0,1),(2,3)}

def allOneFiber : Alpha 4 1 := fun _ _ => true

end AppendixATheory

namespace AppendixAPaths
open scoped BigOperators

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_connectedCheck_eq_true_iff {n : ℕ} (E : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) : connectedCheck E S = true ↔ AppendixA.connected E S := by
  sorry

end AppendixAPaths

namespace AppendixATheory


/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_allFiberCheck_eq_true_iff {n m : ℕ} (E : Finset (Fin n × Fin n))
    (A : Alpha n m) : allFiberCheck E A = true ↔ ∀ j, AppendixA.connected E (fiber A j) := by
  sorry

end AppendixATheory

namespace AppendixATheory
open scoped BigOperators

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_cutHolds_iff_sourceCutRow {n m : ℕ} (E : Finset (Fin n × Fin n))
    (c : FiberCut n m) (A : Alpha n m) : cutHolds E c A ↔ sourceCutRow E c A := by
  sorry

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_rejectedCut_valid {n m : ℕ} (E : Finset (Fin n × Fin n)) (A : Alpha n m)
    (hbad : ¬ ∀ j, AppendixA.connected E (fiber A j)) : validCut E (rejectedCut E A hbad) := by
  sorry

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_retainCut_card_lt {n m : ℕ} (E : Finset (Fin n × Fin n))
    (pool : Finset (Alpha n m)) (A : Alpha n m) (hA : A ∈ pool)
    (hbad : ¬ ∀ j, AppendixA.connected E (fiber A j)) :
    (retainCut E (rejectedCut E A hbad) pool).card < pool.card := by
  sorry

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
  sorry

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_masterPool_iff_source_rows {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (history : List (FiberCut n m))
    (A : Alpha n m) : A ∈ masterPool E L k history ↔
      ∃ Z w, RepairedMasterRows E L k A Z w ∧ ∀ c ∈ history, sourceCutRow E c A := by
  sorry

end AppendixATheory

namespace AppendixATheory


/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_solveEmbedding_correct {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) :
    AnswerCorrect E L k (solveEmbedding E L k).answer ∧
    (∀ c ∈ (solveEmbedding E L k).history, validCut E c) ∧
    (solveEmbedding E L k).steps ≤ (masterPool E L k []).card := by
  sorry

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_solveEmbedding_none_iff {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) :
    (solveEmbedding E L k).answer = none ↔ ¬ ∃ A, Embedding E L k A := by
  sorry

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_solveEmbedding_some_optimal {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (A : Alpha n m)
    (ha : (solveEmbedding E L k).answer = some A) :
    Embedding E L k A ∧ ∀ B, Embedding E L k B → footprint A ≤ footprint B := by
  sorry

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
  sorry

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_solveEmbedding_history_preserves {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (A : Alpha n m) (hA : Embedding E L k A) :
    A ∈ masterPool E L k (solveEmbedding E L k).history ∧
    ∀ c ∈ (solveEmbedding E L k).history, sourceCutRow E c A := by
  sorry

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_solveEmbedding_rejection_bound {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) :
    (solveEmbedding E L k).steps ≤ 2 ^ (n * m) := by
  sorry

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_solveEmbedding_full_cap_none_iff {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) :
    (solveEmbedding E L n).answer = none ↔ ¬ ∃ A k, Embedding E L k A := by
  sorry

end AppendixATheory

namespace AppendixATheory
open scoped BigOperators

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_returned_monolithic_optimum {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (hl : LoopFree L) (A : Alpha n m)
    (ha : (solveEmbedding E L k).answer = some A) :
    ∃ D G, MonolithicOptimal E L k A D G := by
  sorry

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_returned_none_iff_monolithic_infeasible {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (hl : LoopFree L) :
    (solveEmbedding E L k).answer = none ↔ ¬ ∃ A D G, MonolithicRows E L k A D G := by
  sorry

end AppendixATheory

namespace AppendixATheory


/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_exactMin_singleton {n m : ℕ} (A : Alpha n m)
    (h : ({A} : Finset (Alpha n m)).Nonempty) : exactMin {A} h = A := by
  sorry

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_singleton_rejection_control {n m : ℕ} (E : Finset (Fin n × Fin n))
    (check : Alpha n m → Bool)
    (hcheck : ∀ A, check A = true ↔ ∀ j, AppendixA.connected E (fiber A j))
    (A : Alpha n m) (hc : check A = false) :
    (cutRun E check hcheck 1 {A} []).answer = none ∧
    (cutRun E check hcheck 1 {A} []).steps = 1 ∧
    (cutRun E check hcheck 1 {A} []).history.length = 1 := by
  sorry

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_disconnected_checker_rejects : allFiberCheck twoEdges allOneFiber = false := by
  sorry

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_disconnected_actual_one_rejection :
    (cutRun twoEdges (allFiberCheck twoEdges) (allFiberCheck_eq_true_iff twoEdges)
      1 {allOneFiber} []).answer = none ∧
    (cutRun twoEdges (allFiberCheck twoEdges) (allFiberCheck_eq_true_iff twoEdges)
      1 {allOneFiber} []).steps = 1 ∧
    (cutRun twoEdges (allFiberCheck twoEdges) (allFiberCheck_eq_true_iff twoEdges)
      1 {allOneFiber} []).history.length = 1 := by
  sorry

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_reversed_procedure_optimum : ∃ A,
    (solveEmbedding reversedPhysical twoLogical 1).answer = some A ∧ footprint A = 2 := by
  sorry

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_empty_logical_procedure {n : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin 0 × Fin 0)) (k : ℕ) : ∃ A,
    (solveEmbedding E L k).answer = some A ∧ footprint A = 0 := by
  sorry

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_zero_cap_procedure {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (hm : 0 < m) : (solveEmbedding E L 0).answer = none := by
  sorry

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_impossible_size_procedure {n m : ℕ} (E : Finset (Fin n × Fin n))
    (L : Finset (Fin m × Fin m)) (k : ℕ) (hsize : n < m) :
    (solveEmbedding E L k).answer = none := by
  sorry

end AppendixATheory

