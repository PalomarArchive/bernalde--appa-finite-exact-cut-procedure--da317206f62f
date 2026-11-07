module

public import Solution
public import Lean

#print axioms AppendixATheory.allFiberCheck_eq_true_iff
#print axioms AppendixATheory.solveEmbedding_terminal
#print axioms AppendixAPaths.palomar_connectedCheck_eq_true_iff
#print axioms AppendixATheory.palomar_allFiberCheck_eq_true_iff
#print axioms AppendixATheory.palomar_cutHolds_iff_sourceCutRow
#print axioms AppendixATheory.palomar_rejectedCut_valid
#print axioms AppendixATheory.palomar_retainCut_card_lt
#print axioms AppendixATheory.palomar_cutRun_correct
#print axioms AppendixATheory.palomar_masterPool_iff_source_rows
#print axioms AppendixATheory.palomar_solveEmbedding_correct
#print axioms AppendixATheory.palomar_solveEmbedding_none_iff
#print axioms AppendixATheory.palomar_solveEmbedding_some_optimal
#print axioms AppendixATheory.palomar_solveEmbedding_terminal
#print axioms AppendixATheory.palomar_solveEmbedding_history_preserves
#print axioms AppendixATheory.palomar_solveEmbedding_rejection_bound
#print axioms AppendixATheory.palomar_solveEmbedding_full_cap_none_iff
#print axioms AppendixATheory.palomar_returned_monolithic_optimum
#print axioms AppendixATheory.palomar_returned_none_iff_monolithic_infeasible
#print axioms AppendixATheory.palomar_exactMin_singleton
#print axioms AppendixATheory.palomar_singleton_rejection_control
#print axioms AppendixATheory.palomar_disconnected_checker_rejects
#print axioms AppendixATheory.palomar_disconnected_actual_one_rejection
#print axioms AppendixATheory.palomar_reversed_procedure_optimum
#print axioms AppendixATheory.palomar_empty_logical_procedure
#print axioms AppendixATheory.palomar_zero_cap_procedure
#print axioms AppendixATheory.palomar_impossible_size_procedure

open Lean Elab Command
/- Full native Expr.BEq checks at default import trust zero. Reuse one immutable
Challenge IO environment. No expression rewriting, data substitution, environment
insertion, Prop-only motive or computational-body exemption is permitted. -/
run_cmd liftCoreM do
  let solutionEnv ← getEnv
  let sourceEnv ← Lean.Core.liftIOCore <| importModules #[{module := `AppendixAMonolithic}, {module := `AppendixAProcedureControls}] {}
  let independentEnv ← Lean.Core.liftIOCore <| importModules #[{module := `Challenge}] {}
  for (sourceName, aliasName) in #[(`AppendixAPaths.connectedCheck_eq_true_iff, `AppendixAPaths.palomar_connectedCheck_eq_true_iff), (`AppendixATheory.allFiberCheck_eq_true_iff, `AppendixATheory.palomar_allFiberCheck_eq_true_iff), (`AppendixATheory.cutHolds_iff_sourceCutRow, `AppendixATheory.palomar_cutHolds_iff_sourceCutRow), (`AppendixATheory.rejectedCut_valid, `AppendixATheory.palomar_rejectedCut_valid), (`AppendixATheory.retainCut_card_lt, `AppendixATheory.palomar_retainCut_card_lt), (`AppendixATheory.cutRun_correct, `AppendixATheory.palomar_cutRun_correct), (`AppendixATheory.masterPool_iff_source_rows, `AppendixATheory.palomar_masterPool_iff_source_rows), (`AppendixATheory.solveEmbedding_correct, `AppendixATheory.palomar_solveEmbedding_correct), (`AppendixATheory.solveEmbedding_none_iff, `AppendixATheory.palomar_solveEmbedding_none_iff), (`AppendixATheory.solveEmbedding_some_optimal, `AppendixATheory.palomar_solveEmbedding_some_optimal), (`AppendixATheory.solveEmbedding_terminal, `AppendixATheory.palomar_solveEmbedding_terminal), (`AppendixATheory.solveEmbedding_history_preserves, `AppendixATheory.palomar_solveEmbedding_history_preserves), (`AppendixATheory.solveEmbedding_rejection_bound, `AppendixATheory.palomar_solveEmbedding_rejection_bound), (`AppendixATheory.solveEmbedding_full_cap_none_iff, `AppendixATheory.palomar_solveEmbedding_full_cap_none_iff), (`AppendixATheory.returned_monolithic_optimum, `AppendixATheory.palomar_returned_monolithic_optimum), (`AppendixATheory.returned_none_iff_monolithic_infeasible, `AppendixATheory.palomar_returned_none_iff_monolithic_infeasible), (`AppendixATheory.exactMin_singleton, `AppendixATheory.palomar_exactMin_singleton), (`AppendixATheory.singleton_rejection_control, `AppendixATheory.palomar_singleton_rejection_control), (`AppendixATheory.disconnected_checker_rejects, `AppendixATheory.palomar_disconnected_checker_rejects), (`AppendixATheory.disconnected_actual_one_rejection, `AppendixATheory.palomar_disconnected_actual_one_rejection), (`AppendixATheory.reversed_procedure_optimum, `AppendixATheory.palomar_reversed_procedure_optimum), (`AppendixATheory.empty_logical_procedure, `AppendixATheory.palomar_empty_logical_procedure), (`AppendixATheory.zero_cap_procedure, `AppendixATheory.palomar_zero_cap_procedure), (`AppendixATheory.impossible_size_procedure, `AppendixATheory.palomar_impossible_size_procedure)] do
    let some source := sourceEnv.find? sourceName | throwError "Canonical main missing"
    let some solution := solutionEnv.find? aliasName | throwError "Source alias missing"
    let some independent := independentEnv.find? aliasName | throwError "Independent main missing"
    unless source.type == solution.type && source.levelParams == solution.levelParams do
      throwError "Complete Source to Solution type/universe mismatch at {aliasName}"
    logInfo ("SOURCE_FULL_TYPE_EQ " ++ aliasName.toString)
    unless source.type == independent.type && source.levelParams == independent.levelParams do
      throwError "Complete Source to Challenge type/universe mismatch at {aliasName}"
    logInfo ("SOURCE_CHALLENGE_FULL_TYPE_EQ " ++ aliasName.toString)
  let selectedProps : Array Name := #[`AppendixATheory.allFiberCheck_eq_true_iff, `AppendixATheory.solveEmbedding_terminal]
  let mut todo : Array Name := #[`Chapter10.bit, `AppendixA.adjacent, `AppendixA.fiberStep, `AppendixA.connected, `AppendixA.boundary, `AppendixATheory.Alpha, `AppendixATheory.fiber, `AppendixATheory.RowBounds, `AppendixATheory.EdgeCoverage, `AppendixATheory.NeighborRows, `AppendixATheory.RelaxedMaster, `AppendixATheory.Embedding, `AppendixATheory.footprint, `AppendixATheory.LoopFree, `AppendixATheory.OrientedEdge, `AppendixATheory.edgeOptions, `AppendixATheory.firstEnd, `AppendixATheory.secondEnd, `AppendixATheory.ProductRows, `AppendixATheory.EdgeAux, `AppendixATheory.DeltaRows, `AppendixATheory.SelectedEdgeRows, `AppendixATheory.incidentBit, `AppendixATheory.incidentSum, `AppendixATheory.WRows, `AppendixATheory.RepairedMasterRows, `AppendixATheory.DeltaExclusiveRows, `AppendixATheory.FullDeltaRows, `AppendixATheory.LiteralAlphaRows, `AppendixAPaths.NodupVertices, `AppendixAPaths.PathPredicate, `AppendixAPaths.pathPredicateDecidable, `AppendixAPaths.catalogue, `AppendixAPaths.Contains, `AppendixAPaths.interior, `AppendixAPaths.containsDecidable, `AppendixAPaths.connectedCheck, `AppendixAPaths.selected, `AppendixAPaths.Gamma, `AppendixAPaths.gammaMass, `AppendixAPaths.GammaRows, `AppendixAPaths.StaticPairRows, `AppendixAPaths.SelectorRows, `AppendixAPaths.LiteralUpperRows, `AppendixAPaths.FullSelectorRows, `AppendixATheory.FiberCut, `AppendixATheory.cutHolds, `AppendixATheory.validCut, `AppendixATheory.sourceCutRow, `AppendixATheory.historyHolds, `AppendixATheory.masterPool, `AppendixATheory.retainCut, `AppendixATheory.rejectedCut, `AppendixATheory.exactMin, `AppendixATheory.ProcedureResult, `AppendixATheory.cutRun, `AppendixATheory.AnswerCorrect, `AppendixATheory.allFiberCheck, `AppendixATheory.allFiberCheck_eq_true_iff, `AppendixATheory.solveEmbedding, `AppendixATheory.solveEmbedding_terminal, `AppendixATheory.FiberGamma, `AppendixATheory.MonolithicRows, `AppendixATheory.totalSize, `AppendixATheory.MonolithicOptimal, `AppendixATheory.reversedPhysical, `AppendixATheory.twoLogical, `AppendixATheory.twoEdges, `AppendixATheory.allOneFiber, `AppendixATheory.solveEmbedding_terminal.match_1, `AppendixATheory.allFiberCheck_eq_true_iff, `AppendixATheory.solveEmbedding_terminal]
  let mut seen : Std.HashSet Name := {}
  let mut checked : Nat := 0
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some source := sourceEnv.find? n | throwError "Canonical computational/support closure missing {n}"
    let some independent := independentEnv.find? n | throwError "Independent computational/support closure missing {n}"
    unless source.type == independent.type && source.levelParams == independent.levelParams do
      throwError "Complete canonical closure type/universe mismatch at {n}"
    checked := checked + 1
    let selectedProof := selectedProps.contains n
    match source, independent with
    | .defnInfo src, .defnInfo other =>
      unless src.value == other.value && src.hints == other.hints &&
          src.safety == other.safety && src.all == other.all do
        throwError "Complete computational VALUE/metadata mismatch at {n}"
      logInfo ("SOURCE_COMPUTATIONAL_VALUE_TYPE_EQ " ++ n.toString)
    | .thmInfo src, .thmInfo other =>
      unless selectedProof || (src.value == other.value && src.all == other.all) do
        throwError "Unselected theorem/generated helper full proof VALUE mismatch at {n}"
      logInfo ((if selectedProof then "SOURCE_SUPPORT_FULL_TYPE_EQ " else "SOURCE_UNSELECTED_PROOF_VALUE_TYPE_EQ ") ++ n.toString)
    | _, _ =>
      unless source == independent do
        throwError "Full inductive/constructor/recursor metadata mismatch at {n}"
      logInfo ("SOURCE_CONSTRUCTOR_FULL_EQ " ++ n.toString)
    let mut dependencies := source.type.getUsedConstants
    if let some value := source.value? (!selectedProof) then
      dependencies := dependencies ++ value.getUsedConstants
    if let .inductInfo val := source then
      dependencies := dependencies ++ val.ctors.toArray ++ #[n.appendCore `rec]
    if let .recInfo val := source then
      for rule in val.rules do dependencies := dependencies ++ rule.rhs.getUsedConstants
    for dep in dependencies do
      if dep.toString.startsWith "AppendixA" || dep.toString.startsWith "Chapter" ||
          dep.toString.startsWith "_private.AppendixA" || dep.toString.startsWith "_private.Chapter" || dep.toString.startsWith "Migration" || dep.toString.startsWith "_private.Migration" then
        todo := todo.push dep
  logInfo ("SOURCE_NATIVE_COMPLETE_CLOSURE_PASS " ++ toString checked)
