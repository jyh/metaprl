(* O95 VIR L4, the MetaPRL arm: the erasure rules (DECLARATIONS-L4 F13). *)
extends Virl4_tot

open Basic_tactics

declare setinv{'sk; 'i}
declare lkE{'k}
declare skE{'sk}
declare cfgE{'c}
declare CfgE

topval splitOneT : tactic -> tactic
topval splitAllT : tactic -> tactic
topval prodHypsT : tactic
topval sqHypSubstT : int -> tactic
