(*
 * O95 VIR L1, the MetaPRL arm, OBJECT-L1 sections 4-5, plan group B:
 * canonical forms of closed values, then atom soundness (a well-typed closed
 * program atom evaluates to a value of its type).  Every statement is a type
 * because tc and aeval are typed on closed terms (virl1_tot3, virl1_tot4).
 *)
extends Virl1_tot4

open Basic_tactics

(* Value predicates are booleans. *)
interactive is_bool_wf {| intro [] |} :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- is_bool{'v} in bool }

interactive is_fun_wf {| intro [] |} :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- is_fun{'v} in bool }

interactive is_val_wf {| intro [] |} :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- is_val{'v} in bool }

interactive ty_arrow_bt {| intro [] |} :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   sequent { <H> >- ty_arrow{'a; 'b} in BTerm }

(* A type term is an arrow. *)
define unfold_is_arrow_ty : is_arrow_ty{'t} <--> dest_bterm{'t; l, r. bfalse; d, op, st. is_same_op{'op; arrow_op}}

interactive is_arrow_ty_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- is_arrow_ty{'t} in bool }

(* What a value's type says about its form.  Stated with boolean equations only, so it is
   squash-stable and survives the set type below. *)
define unfold_canonQ : canonQ{'v; 'x} <-->
   all t: BTerm{0}. ('x = inl{'t} in BTerm{0} + unit =>
      ((ty_eq{'t; ty_int} = btrue in bool => is_num{'v} = btrue in bool) &
       (ty_eq{'t; ty_bool} = btrue in bool => is_bool{'v} = btrue in bool) &
       (is_arrow_ty{'t} = btrue in bool => is_fun{'v} = btrue in bool)))

interactive canonQ_wf {| intro [] |} :
   [wf] sequent { <H> >- 'v in BTerm } -->
   [wf] sequent { <H> >- 'x in BTerm{0} + unit } -->
   sequent { <H> >- canonQ{'v; 'x} Type }

(* Two closed substitutions into a depth-2 body (the fix case). *)
interactive subst2_closed :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 't2 in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} = 2 in int } -->
   sequent { <H> >- subst{subst{'e; 't1}; 't2} in BTerm{0} }

(* On a closed value the checker's atom result carries canonQ: each branch of tc supplies
   its own facts, and a token or a prim node is not a value. *)
interactive tc_canon_aux :
   sequent { <H> >- all v: BTerm{0}. (is_val{'v} = btrue in bool =>
      tc{bfalse; 'v} in { x: BTerm{0} + unit | canonQ{'v; 'x} }) }

(* Canonical forms of closed values (OBJECT-L1 section 5): an int-typed value is a numeral,
   a bool-typed value a boolean, an arrow-typed value a lam or fix. *)
interactive val_int 't :
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- is_val{'v} = btrue in bool } -->
   sequent { <H> >- tc{bfalse; 'v} = inl{'t} in BTerm{0} + unit } -->
   sequent { <H> >- ty_eq{'t; ty_int} = btrue in bool } -->
   sequent { <H> >- is_num{'v} = btrue in bool }

interactive val_bool 't :
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- is_val{'v} = btrue in bool } -->
   sequent { <H> >- tc{bfalse; 'v} = inl{'t} in BTerm{0} + unit } -->
   sequent { <H> >- ty_eq{'t; ty_bool} = btrue in bool } -->
   sequent { <H> >- is_bool{'v} = btrue in bool }

interactive val_fun 't :
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- is_val{'v} = btrue in bool } -->
   sequent { <H> >- tc{bfalse; 'v} = inl{'t} in BTerm{0} + unit } -->
   sequent { <H> >- is_arrow_ty{'t} = btrue in bool } -->
   sequent { <H> >- is_fun{'v} = btrue in bool }

(* The checker on interp's results: a numeral is int-typed, a boolean bool-typed. *)
interactive tc_isnum :
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- is_num{'v} = btrue in bool } -->
   sequent { <H> >- tc{bfalse; 'v} = inl{ty_int} in BTerm{0} + unit }

interactive tc_vbool :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- tc{bfalse; vbool{'b}} = inl{ty_bool} in BTerm{0} + unit }

interactive is_val_vbool :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- is_val{vbool{'b}} = btrue in bool }

(* A closed value of type tau, as the witness interp's soundness asks for. *)
interactive res_ok :
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- tc{bfalse; 'x} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- is_val{'x} = btrue in bool } -->
   sequent { <H> >- exst v: BTerm{0}. (inl{'x} = inl{'v} in BTerm{0} + unit &
      tc{bfalse; 'v} = inl{'tau} in BTerm{0} + unit & is_val{'v} = btrue in bool) }

(* P1's binary operators are sound: arguments of the types pty asks for give a value of the
   type pty returns. *)
interactive interp_sound2 't1 't2 :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'v1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'v2 in BTerm{0} } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 't2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- is_val{'v1} = btrue in bool } -->
   sequent { <H> >- is_val{'v2} = btrue in bool } -->
   sequent { <H> >- tc{bfalse; 'v1} = inl{'t1} in BTerm{0} + unit } -->
   sequent { <H> >- tc{bfalse; 'v2} = inl{'t2} in BTerm{0} + unit } -->
   sequent { <H> >- pty{'p; 't1; 't2} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- exst v: BTerm{0}. (interp{'p; 'v1; 'v2} = inl{'v} in BTerm{0} + unit &
      tc{bfalse; 'v} = inl{'tau} in BTerm{0} + unit & is_val{'v} = btrue in bool) }

(* The unary operator (not), as aeval applies it: interp{p; v1; v1}. *)
interactive interp_sound1 't1 :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'v1 in BTerm{0} } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- is_val{'v1} = btrue in bool } -->
   sequent { <H> >- tc{bfalse; 'v1} = inl{'t1} in BTerm{0} + unit } -->
   sequent { <H> >- pty1{'p; 't1} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- exst v: BTerm{0}. (interp{'p; 'v1; 'v1} = inl{'v} in BTerm{0} + unit &
      tc{bfalse; 'v} = inl{'tau} in BTerm{0} + unit & is_val{'v} = btrue in bool) }
