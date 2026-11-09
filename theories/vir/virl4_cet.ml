(*
 * O95 VIR L4, the MetaPRL arm: CE's typing half (F9; DECLARATIONS F16, amended 2026-11-08 17:38): tc4 = tc2 on a closed
 * L2Run term.  This file starts with owed lemma (2), LOCK-FREENESS: lockfree{t} is btrue when no lock_op occurs anywhere
 * in t.  Every L2Run term is lock-free (lock_op is not in l2run_ops), and on a lock-free FIRST argument ty_eq4 is ty_eq2;
 * on a lock-free type no_cap4 is no_cap; on a lock-free function type tc_arrow4 is tc_arrow2.  Stated as squiggles
 * (ty_eq4 has no typing lemma, and needs none here).
 *)
extends Virl4_tc2t

open Basic_tactics

define unfold_lockfree : lockfree{'t} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      ifthenelse{is_same_op{'op; lock_op}; bfalse; list_ind{map{x. 'f 'x; 'st}; btrue; h, tl, r. band{'h; 'r}}}}}} 't

interactive_rw lockfree_var :
   ('l in nat) --> ('r in nat) -->
   lockfree{var{'l; 'r}} <--> btrue

interactive_rw lockfree_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   lockfree{mk_bterm{'d; 'op; 'st}} <-->
      ifthenelse{is_same_op{'op; lock_op}; bfalse; list_ind{map{x. lockfree{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}}

interactive lockfree_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- lockfree{'t} in bool }

interactive lockfree_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- lockfree{'t} in bool }

(* No operator of L2Run is the lock TYPE's operator. *)
interactive l2run_not_lockty :
   [wf] sequent { <H> >- 'op in SubOp{l2run_ops} } -->
   sequent { <H> >- is_same_op{'op; lock_op} = bfalse in bool }

(* A band over the subterms' lock-freeness is btrue exactly when every subterm is lock-free. *)
interactive lockfree_list_wf {| intro [] |} :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- list_ind{map{x. lockfree{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}} in bool }

interactive lockfree_list_all_aux :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- all_list{'st; c. lockfree{'c} = btrue in bool} => list_ind{map{x. lockfree{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}} = btrue in bool }

interactive lockfree_list_all :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- all_list{'st; c. lockfree{'c} = btrue in bool} } -->
   sequent { <H> >- list_ind{map{x. lockfree{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}} = btrue in bool }

interactive lockfree_list_kids_aux :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- list_ind{map{x. lockfree{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}} = btrue in bool => all_list{'st; c. lockfree{'c} = btrue in bool} }

interactive lockfree_list_kids :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- list_ind{map{x. lockfree{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}} = btrue in bool } -->
   sequent { <H> >- all_list{'st; c. lockfree{'c} = btrue in bool} }

(* Every L2Run term is lock-free. *)
interactive lockfree_l2run :
   [wf] sequent { <H> >- 't in L2Run } -->
   sequent { <H> >- lockfree{'t} = btrue in bool }

(* On a lock-free first argument, L4's type equality is L2's (the lock clause never fires). *)
interactive ty_eq4_lf_aux :
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- all b: BTerm. (lockfree{'a} = btrue in bool => ty_eq4{'a; 'b} ~ ty_eq2{'a; 'b}) }

interactive ty_eq4_lf :
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- lockfree{'a} = btrue in bool } -->
   sequent { <H> >- ty_eq4{'a; 'b} ~ ty_eq2{'a; 'b} }

(* On a lock-free type, L4's cap test is L2's. *)
interactive no_cap4_lf_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- lockfree{'t} = btrue in bool => no_cap4{'t} ~ no_cap{'t} }

interactive no_cap4_lf :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- lockfree{'t} = btrue in bool } -->
   sequent { <H> >- no_cap4{'t} ~ no_cap{'t} }

(* On a lock-free function type, L4's application check is L2's. *)
interactive tc_arrow4_lf_aux :
   [wf] sequent { <H> >- 'tfun in BTerm } -->
   sequent { <H> >- all targ: BTerm. (lockfree{'tfun} = btrue in bool => tc_arrow4{'tfun; 'targ} ~ tc_arrow2{'tfun; 'targ}) }

interactive tc_arrow4_lf :
   [wf] sequent { <H> >- 'tfun in BTerm } -->
   [wf] sequent { <H> >- 'targ in BTerm } -->
   sequent { <H> >- lockfree{'tfun} = btrue in bool } -->
   sequent { <H> >- tc_arrow4{'tfun; 'targ} ~ tc_arrow2{'tfun; 'targ} }
