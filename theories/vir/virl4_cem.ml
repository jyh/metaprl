(*
 * O95 VIR L4, the MetaPRL arm: CE's typing half (F9; DECLARATIONS F16 and its amendments of 2026-11-08), the MAIN
 * statement tc4m ~ tc2m.  Its induction takes virl2_sems's shape (tc2m ~ tc2r): raw bterm induction, source tokens,
 * and a boolean condition on the instance.  sems's condition is capv-free (cvf); here it is l2ok: no L4-only operator
 * (is_l4op) and no lock_op anywhere.  This first slice ports sems's cvf lemmas to l2ok; virl2_sems is not edited.
 *)
extends Virl4_cet

open Basic_tactics

(* No runtime capability occurs in t. *)
define unfold_l2ok : l2ok{'t} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      ifthenelse{bor{is_l4op{'op}; is_same_op{'op; lock_op}}; bfalse;
         list_ind{map{x. 'f 'x; 'st}; btrue; h, tl, r. band{'h; 'r}}}}}} 't

interactive l2ok_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l2ok{'t} in bool }

interactive l2ok_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l2ok{'t} in bool }

(* A l2ok node's children are l2ok. *)
interactive l2ok_kids_aux :
   sequent { <H> >- all st: list{BTerm}. ("assert"{list_ind{map{x. l2ok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} =>
      all_list{'st; c. "assert"{l2ok{'c}}}) }

interactive l2ok_kids :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- "assert"{list_ind{map{x. l2ok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} } -->
   sequent { <H> >- all_list{'st; c. "assert"{l2ok{'c}}} }

(* Binding keeps l2okness (the substitution of a variable by a token reaches bind{r; token}). *)
define unfold_l2okB : l2okB{'c} <--> l2ok{bind{x. 'c}} = l2ok{'c} in bool

interactive l2okB_map_aux :
   sequent { <H> >- all st: list{BTerm}. (all_list{'st; c. l2okB{'c}} =>
      map{x. l2ok{'x}; bind_list{'st}} = map{x. l2ok{'x}; 'st} in list{bool}) }

interactive l2ok_bind_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l2okB{'t} }

interactive l2ok_bind_sq :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l2ok{bind{x. 't}} ~ l2ok{'t} }

interactive l2ok_bindn :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l2ok{bind{'n; 't}} ~ l2ok{'t} }

(* Instantiating outer binders by l2ok closed terms keeps a l2ok term l2ok. *)
interactive l2ok_substl_kids :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all st: list{BTerm}. all sh: list{nat}. all d: nat. (length{'s} <= 'd =>
      (all2{'sh; 'st; x, y. ('d +@ 'x) = bdepth{'y} in int} =>
      (all_list{'st; c. (length{'s} <= bdepth{'c} => ("assert"{l2ok{'c}} => l2ok{substl{'c; 's}} = btrue in bool))} =>
      (all_list{'st; c. "assert"{l2ok{'c}}} =>
      list_ind{map{x. l2ok{'x}; map{y. substl{'y; 's}; 'st}}; btrue; h, tl, r. band{'h; 'r}} = btrue in bool)))) }

interactive l2ok_substl_aux :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all_list{'s; y. "assert"{l2ok{'y}}} } -->
   sequent { <H> >- all x: BTerm. (length{'s} <= bdepth{'x} => ("assert"{l2ok{'x}} => l2ok{substl{'x; 's}} = btrue in bool)) }

(* One closed l2ok instantiation (the motive's token cases). *)
interactive l2ok_subst :
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- 1 <= bdepth{'t} } -->
   sequent { <H> >- "assert"{l2ok{'t}} } -->
   sequent { <H> >- "assert"{l2ok{'v}} } -->
   sequent { <H> >- l2ok{subst{'t; 'v}} = btrue in bool }

(* Numerals are l2ok (a capability name token carries one). *)
interactive l2ok_numz :
   sequent { <H> >- "assert"{l2ok{num_z}} }

interactive l2ok_b0 :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- "assert"{l2ok{'t}} } -->
   sequent { <H> >- "assert"{l2ok{num_b0{'t}}} }

interactive l2ok_b1 :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- "assert"{l2ok{'t}} } -->
   sequent { <H> >- "assert"{l2ok{num_b1{'t}}} }

interactive l2ok_neg :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- "assert"{l2ok{'t}} } -->
   sequent { <H> >- "assert"{l2ok{num_neg{'t}}} }

interactive l2ok_vencn :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- l2ok{vencn{'n}} = btrue in bool }

interactive l2ok_venc :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- "assert"{l2ok{venc{'i}}} }

(* Source tokens are l2ok (a type token when its type is). *)
interactive l2ok_tokS_tvar :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- "assert"{l2ok{'T}} } -->
   sequent { <H> >- "assert"{l2ok{tokS{inl{'T}}}} }

interactive l2ok_tokS_cvar :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- "assert"{l2ok{tokS{inr{'k}}}} }

(* The fix branch's first token is an arrow type over two l2ok kids. *)
interactive l2ok_arrow :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   sequent { <H> >- "assert"{l2ok{'a}} } -->
   sequent { <H> >- "assert"{l2ok{'b}} } -->
   sequent { <H> >- "assert"{l2ok{ty_arrow{'a; 'b}}} }

interactive l2ok_tyint :
   sequent { <H> >- "assert"{l2ok{ty_int}} }

interactive l2ok_tyunit :
   sequent { <H> >- "assert"{l2ok{ty_unit}} }
