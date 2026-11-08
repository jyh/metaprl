(* O95 VIR L4, the MetaPRL arm: the triple, DEFINED from the step (DECLARATIONS-L4 F6). *)
extends Virl4_tot
extends Virl2_triple
extends Virl2_rules

open Basic_tactics

declare InvT
declare rcont{'h; 'p; 'n}
declare lkfree{'k; 'l}
declare invs{'J; 'k; 'si}
declare st_union3{'s0; 's; 'si; 'sf}
declare safe4{'n; 'e; 's; 'J; 'Q}
declare triple4{'J; 'P; 'e; 'Q}

topval sqHypT : int -> int -> tactic
topval memDestMkT : int -> tactic
topval instVarT : int -> int -> tactic
topval introVarT : int -> tactic
