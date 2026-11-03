(*
 * O95 VIR L1, the MetaPRL arm: the revived Lang{Operator} is the framework's
 * BTerm (Itt_hoas_bterm).  Both are Union n:nat of the same iteration over
 * the same domain, so the two unfold to the same term; this rewrite lets L1
 * use the BTerm library (bind, subst, BTerm{n}) on L1 terms.
 *)
extends Virl1_hoas_lang
extends Itt_hoas_bterm

open Basic_tactics

interactive_rw lang_operator_bterm : Lang{Operator} <--> BTerm

interactive lang_sub_bterm {| intro [] |} :
   sequent { <H> >- 'sop subtype Operator } -->
   sequent { <H> >- Lang{'sop} subtype BTerm }
