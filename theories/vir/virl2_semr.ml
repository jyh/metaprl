(*
 * O95 VIR L2, the MetaPRL arm: sem (Y5) part 4, LOCAL UNCOUNTED DRAFT.  The runtime checker tc2r is
 * equivariant under an injective renaming of capability names that shifts the name counter: the
 * renaming lemma alloc (a_cvar{n} -> capv{p}) and store (n -> k) instantiate.  Names are read by tc2r
 * only through integer equality (beq_int, lmem, lrem, occ2), so the list facts below are the core.
 *)
extends Virl2_sems

open Basic_tactics

(* No literal type token occurs in t (true of every L2Run term: tvar_op is not in l2run_ops). *)
define unfold_ntv : ntv{'t} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      ifthenelse{is_same_op{'op; tvar_op}; bfalse;
         list_ind{map{x. 'f 'x; 'st}; btrue; h, tl, r. band{'h; 'r}}}}}} 't

interactive ntv_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- ntv{'t} in bool }

interactive ntv_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- ntv{'t} in bool }

(* Integer equality is preserved by a renaming injective on the pair. *)
interactive beq_ren :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- 'rho 'a = 'rho 'b in int => 'a = 'b in int } -->
   sequent { <H> >- beq_int{'rho 'a; 'rho 'b} ~ beq_int{'a; 'b} }

(* One step of the name-list readers. *)
interactive_rw lmem_cons : lmem{'k; 'h :: 't} <--> bor{beq_int{'h; 'k}; lmem{'k; 't}}
interactive_rw lrem_cons : lrem{'k; 'h :: 't} <--> ifthenelse{beq_int{'h; 'k}; lrem{'k; 't}; 'h :: lrem{'k; 't}}

(* Membership and removal commute with a renaming injective on the list and the name. *)
interactive lmem_ren_aux :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all dl: list{int}. ((all a: int. ("assert"{lmem{'a; 'dl}} => ('rho 'a = 'rho 'k in int => 'a = 'k in int))) =>
      lmem{'rho 'k; map{x. 'rho 'x; 'dl}} = lmem{'k; 'dl} in bool) }

interactive lmem_ren :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all a: int. ("assert"{lmem{'a; 'dl}} => ('rho 'a = 'rho 'k in int => 'a = 'k in int)) } -->
   sequent { <H> >- lmem{'rho 'k; map{x. 'rho 'x; 'dl}} ~ lmem{'k; 'dl} }

interactive lrem_ren_aux :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all dl: list{int}. ((all a: int. ("assert"{lmem{'a; 'dl}} => ('rho 'a = 'rho 'k in int => 'a = 'k in int))) =>
      lrem{'rho 'k; map{x. 'rho 'x; 'dl}} = map{x. 'rho 'x; lrem{'k; 'dl}} in list{int}) }

interactive lrem_ren :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all a: int. ("assert"{lmem{'a; 'dl}} => ('rho 'a = 'rho 'k in int => 'a = 'k in int)) } -->
   sequent { <H> >- lrem{'rho 'k; map{x. 'rho 'x; 'dl}} ~ map{x. 'rho 'x; lrem{'k; 'dl}} }
