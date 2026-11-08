(* O95 VIR L4, the MetaPRL arm: the triple's rules (DECLARATIONS-L4 F6, Q5's six), derived from virl4_tri's definition. *)
extends Virl4_tri

open Basic_tactics

topval instFstT : int -> int -> tactic
topval decSumT : tactic
topval instLetT : tactic
topval rwHypsT : conv -> tactic
topval termCasesT : int -> tactic
topval retCasesT : int -> tactic
topval nofaultTT : int -> tactic
topval instParT : tactic
topval instSoT : tactic
topval starIntroT : int -> int -> tactic
