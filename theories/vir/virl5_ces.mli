(* O95 VIR L5, the MetaPRL arm: CE, the step half (G4). *)
extends Virl5_step
extends Virl5_ceq
extends Virl2_rules

open Basic_tactics

topval splitOneT : tactic -> tactic
topval splitAllT : tactic -> tactic
topval prodHypsT : tactic
topval sqHypSubstT : int -> tactic
