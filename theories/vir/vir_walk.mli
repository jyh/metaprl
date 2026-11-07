(* O95 VIR, the MetaPRL arm's TOOLING (amend-22 D4: its own ledger line, never C5): hypotheses addressed by TERM, not number. *)
extends Itt_hoas_bterm

open Basic_tactics

topval atHypT : term -> (int -> tactic) -> tactic
topval rwHypT : term -> int -> tactic
topval walkT : (int -> tactic) -> conv -> term -> tactic -> tactic
topval kidsIHT : tactic -> tactic list -> tactic -> tactic -> conv -> term -> tactic
topval showHypsT : tactic
