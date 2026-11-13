(*
 * O95 VIR L5, the MetaPRL arm: CE's typing half (G4), first slice, a PORT of virl4_cet (lock-freeness) with
 * lock_op -> {arrow5_op, lent_op}: l5free{t} is btrue when no arrow5_op and no lent_op occurs anywhere in t.  Every
 * L2Run term is l5-free (neither operator is in l2run_ops); on an l5-free FIRST argument ty_eq5 is ty_eq2, on an
 * l5-free type no_cap5 is no_cap and is_lent is bfalse, and on an l5-free function type tc_arrow5 is tc_arrow2.
 * virl4_cet is not edited.
 *)
extends Virl5_typing
extends Virl1_tot4

open Basic_tactics

(* virl4_cons's lcompat_itt, restated here so that L5 imports no L4 module: the two compatible_shapes are one all2. *)
interactive lcompat5_itt :
   sequent { <H> >- Virl1_hoas_lang!compatible_shapes{'d; 'sh; 'st} } -->
   sequent { <H> >- Itt_hoas_bterm!compatible_shapes{'d; 'sh; 'st} }

define unfold_l5free : l5free{'t} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      ifthenelse{is_same_op{'op; arrow5_op}; bfalse; ifthenelse{is_same_op{'op; lent_op}; bfalse; list_ind{map{x. 'f 'x; 'st}; btrue; h, tl, r. band{'h; 'r}}}}}}} 't

interactive_rw l5free_var :
   ('l in nat) --> ('r in nat) -->
   l5free{var{'l; 'r}} <--> btrue

interactive_rw l5free_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   l5free{mk_bterm{'d; 'op; 'st}} <-->
      ifthenelse{is_same_op{'op; arrow5_op}; bfalse; ifthenelse{is_same_op{'op; lent_op}; bfalse; list_ind{map{x. l5free{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}}}

interactive l5free_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l5free{'t} in bool }

interactive l5free_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l5free{'t} in bool }

(* No operator of L2Run is the annotated arrow's or the lending type's operator. *)
interactive l2run_not_arrow5 :
   [wf] sequent { <H> >- 'op in SubOp{l2run_ops} } -->
   sequent { <H> >- is_same_op{'op; arrow5_op} = bfalse in bool }

interactive l2run_not_lent :
   [wf] sequent { <H> >- 'op in SubOp{l2run_ops} } -->
   sequent { <H> >- is_same_op{'op; lent_op} = bfalse in bool }

(* A band over the subterms' l5-freeness is btrue exactly when every subterm is l5-free. *)
interactive l5free_list_wf {| intro [] |} :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- list_ind{map{x. l5free{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}} in bool }

interactive l5free_list_all_aux :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- all_list{'st; c. l5free{'c} = btrue in bool} => list_ind{map{x. l5free{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}} = btrue in bool }

interactive l5free_list_all :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- all_list{'st; c. l5free{'c} = btrue in bool} } -->
   sequent { <H> >- list_ind{map{x. l5free{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}} = btrue in bool }

interactive l5free_list_kids_aux :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- list_ind{map{x. l5free{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}} = btrue in bool => all_list{'st; c. l5free{'c} = btrue in bool} }

interactive l5free_list_kids :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- list_ind{map{x. l5free{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}} = btrue in bool } -->
   sequent { <H> >- all_list{'st; c. l5free{'c} = btrue in bool} }

(* Every L2Run term is l5-free. *)
interactive l5free_l2run :
   [wf] sequent { <H> >- 't in L2Run } -->
   sequent { <H> >- l5free{'t} = btrue in bool }

(* On a l5-free first argument, L5's type equality is L2's (the arrow5 and lent clauses never fire). *)
interactive ty_eq5_lf_aux :
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- all b: BTerm. (l5free{'a} = btrue in bool => ty_eq5{'a; 'b} ~ ty_eq2{'a; 'b}) }

interactive ty_eq5_lf :
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- l5free{'a} = btrue in bool } -->
   sequent { <H> >- ty_eq5{'a; 'b} ~ ty_eq2{'a; 'b} }

(* On a l5-free type, L5's cap test is L2's. *)
interactive no_cap5_lf_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l5free{'t} = btrue in bool => no_cap5{'t} ~ no_cap{'t} }

interactive no_cap5_lf :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l5free{'t} = btrue in bool } -->
   sequent { <H> >- no_cap5{'t} ~ no_cap{'t} }

(* On a l5-free function type, L5's application check is L2's. *)
interactive tc_arrow5_lf_aux :
   [wf] sequent { <H> >- 'tfun in BTerm } -->
   sequent { <H> >- all targ: BTerm. (l5free{'tfun} = btrue in bool => tc_arrow5{'tfun; 'targ} ~ tc_arrow2{'tfun; 'targ}) }

interactive tc_arrow5_lf :
   [wf] sequent { <H> >- 'tfun in BTerm } -->
   [wf] sequent { <H> >- 'targ in BTerm } -->
   sequent { <H> >- l5free{'tfun} = btrue in bool } -->
   sequent { <H> >- tc_arrow5{'tfun; 'targ} ~ tc_arrow2{'tfun; 'targ} }

(* On an l5-free type, is_lent is bfalse (A3's let condition never fires on an L2 result). *)
interactive is_lent_lf_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l5free{'t} = btrue in bool => is_lent{'t} ~ bfalse }

interactive is_lent_lf :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l5free{'t} = btrue in bool } -->
   sequent { <H> >- is_lent{'t} = bfalse in bool }
