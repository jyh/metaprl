(* O95 VIR L4, the MetaPRL arm: the programs F4, N4, N2. *)
extends Virl4_typing
extends Virl3_typ
extends Virl2_sem

open Basic_tactics

declare l4_F4
declare l4_N4
declare l4_N2

topval occAbsT : tactic
topval absBindT : tactic -> tactic -> tactic
topval absBindDbgT : tactic -> tactic -> tactic
topval parWfT : tactic -> tactic
