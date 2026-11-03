(*
 * O95 VIR L1, the MetaPRL arm, OBJECT-L1 sections 4-5 foundation, part 4:
 * the checker tc is total on closed terms.  tc recurses on subst{body;
 * a_tvar{ty}}, not on a subterm, so the induction is Tait-style: on a term t
 * with ALL its outer binders instantiated by typed tokens.  This file starts
 * with the substitution facts that motive needs (none are in the library).
 *)
extends Virl1_tot3

open Basic_tactics

(* map fusion, as a squiggle equality. *)
interactive map_map_sq :
   [wf] sequent { <H> >- 'l in list } -->
   sequent { <H> >- map{x. 'f['x]; map{y. 'g['y]; 'l}} ~ map{y. 'f['g['y]]; 'l} }

(* Pushing a list substitution through a node. *)
interactive substl_mk_aux :
   [wf] sequent { <H> >- 's in list } -->
   sequent { <H> >- all k: nat. all st: list.
      substl{mk_bterm{length{'s} +@ 'k; 'op; 'st}; 's} ~ mk_bterm{'k; 'op; map{x. substl{'x; 's}; 'st}} }

(* A variable picks its token. *)
interactive substl_var_aux :
   [wf] sequent { <H> >- 'r in nat } -->
   [wf] sequent { <H> >- 'l in nat } -->
   sequent { <H> >- all s: list. (length{'s} = 'l +@ 'r +@ 1 in int =>
      substl{var{'l; 'r}; 's} ~ nth{'s; 'l}) }

(* Instantiating every outer binder with closed terms gives a closed term. *)
interactive substl_closed_aux :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all x: BTerm. (bdepth{'x} = length{'s} in int => substl{'x; 's} in BTerm{0}) }

(* Instantiating a node's outer binders keeps its children a well-shaped list. *)
interactive substl_shapes_aux :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all k: nat. all st: list{BTerm}. all sh: list{nat}.
      (compatible_shapes{length{'s} +@ 'k; 'sh; 'st} =>
         (map{x. substl{'x; 's}; 'st} in list{BTerm} & compatible_shapes{'k; 'sh; map{x. substl{'x; 's}; 'st}})) }

(* Tokens. *)
interactive tvar0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} } -->
   sequent { <H> >- a_tvar{'y} in BTerm{0} }

interactive tvars0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l in list{BTerm{0}} } -->
   sequent { <H> >- map{y. a_tvar{'y}; 'l} in list{BTerm{0}} }

(* A node's children, by position. *)
interactive hd_nth_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 1 <= length{'st} } -->
   sequent { <H> >- hd{'st} ~ nth{'st; 0} }

interactive hd_tl_nth_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 2 <= length{'st} } -->
   sequent { <H> >- hd{tl{'st}} ~ nth{'st; 1} }

interactive hd_tl_tl_nth_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 3 <= length{'st} } -->
   sequent { <H> >- hd{tl{tl{'st}}} ~ nth{'st; 2} }

interactive op_len 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- length{shape{'op}} = length{'st} in int }

interactive op_kids 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- length{shape{'X}} = length{'st} in int }

interactive kid_depth 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   [wf] sequent { <H> >- 'k in Index{shape{'X}} } -->
   sequent { <H> >- 'd +@ nth{shape{'X}; 'k} = bdepth{nth{'st; 'k}} in int }

(* Type equality is a boolean on all terms (it recurses on the two arrow components). *)
interactive ty_eq_aux :
   [wf] sequent { <H> >- 't1 in BTerm } -->
   sequent { <H> >- all t2: BTerm. ty_eq{'t1; 't2} in bool }

(* A conditional on a conjunction tests its first conjunct first. *)
interactive_rw ite_band :
   ('a in bool) -->
   ifthenelse{band{'a; 'b}; 'x; 'y} <--> ifthenelse{'a; ifthenelse{'b; 'x; 'y}; 'y}

interactive ty_eq_wf {| intro [] |} :
   [wf] sequent { <H> >- 't1 in BTerm } -->
   [wf] sequent { <H> >- 't2 in BTerm } -->
   sequent { <H> >- ty_eq{'t1; 't2} in bool }

interactive pty_wf :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm } -->
   [wf] sequent { <H> >- 't2 in BTerm } -->
   sequent { <H> >- pty{'p; 't1; 't2} in BTerm + unit }

interactive pty1_wf :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm } -->
   sequent { <H> >- pty1{'p; 't1} in BTerm + unit }

interactive tc_arrow_wf :
   [wf] sequent { <H> >- 'tfun in BTerm } -->
   [wf] sequent { <H> >- 'targ in BTerm } -->
   sequent { <H> >- tc_arrow{'tfun; 'targ} in BTerm + unit }

(* Results are closed: the checker builds ty_arrow{ty; t2} from a result t2. *)
interactive ty_int0_wf {| intro [] |} :
   sequent { <H> >- ty_int in BTerm{0} }

interactive ty_bool0_wf {| intro [] |} :
   sequent { <H> >- ty_bool in BTerm{0} }

interactive ty_int_bt {| intro [] |} :
   sequent { <H> >- ty_int in BTerm }

interactive ty_bool_bt {| intro [] |} :
   sequent { <H> >- ty_bool in BTerm }

interactive ty_arrow0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   sequent { <H> >- ty_arrow{'a; 'b} in BTerm{0} }

interactive pty0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm } -->
   [wf] sequent { <H> >- 't2 in BTerm } -->
   sequent { <H> >- pty{'p; 't1; 't2} in BTerm{0} + unit }

interactive pty10_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm } -->
   sequent { <H> >- pty1{'p; 't1} in BTerm{0} + unit }

interactive tc_arrow0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'tfun in BTerm{0} } -->
   [wf] sequent { <H> >- 'targ in BTerm } -->
   sequent { <H> >- tc_arrow{'tfun; 'targ} in BTerm{0} + unit }

(* The motive: tc lands in BTerm{0} + unit on t with ALL its outer binders instantiated
   by typed tokens.  Tokens, not arbitrary closed terms: at a variable the instantiation
   is the token itself, which the induction never sees, and tc on a token is inl or inr. *)
define unfold_tcP : tcP{'t} <-->
   all tau: list{BTerm{0}}. (length{'tau} = bdepth{'t} in int =>
      all m: bool. tc{'m; substl{'t; map{y. a_tvar{'y}; 'tau}}} in BTerm{0} + unit)

(* The checker on a token. *)
interactive tc_tok {| intro [] |} :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- tc{'m; a_tvar{'ty}} in BTerm{0} + unit }

(* A variable instantiates to a token. *)
interactive tcP_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- tcP{var{'l; 'r}} }

(* The motive, instantiated where the checker's recursive calls land. *)
interactive tcP_inst0 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   sequent { <H> >- tcP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} in int } -->
   sequent { <H> >- tc{'m; substl{'c; map{y. a_tvar{'y}; 'tau}}} in BTerm{0} + unit }

interactive tcP_inst1 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   sequent { <H> >- tcP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 1 in int } -->
   sequent { <H> >- tc{'m; subst{substl{'c; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty}}} in BTerm{0} + unit }

interactive tcP_inst2 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   sequent { <H> >- tcP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 2 in int } -->
   sequent { <H> >- tc{'m; subst{subst{substl{'c; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty1}}; a_tvar{'ty2}}} in BTerm{0} + unit }

(* Closed instances by tokens, as an intro rule for the branch goals. *)
interactive substl_tok0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- bdepth{'x} = length{'tau} in int } -->
   sequent { <H> >- substl{'x; map{y. a_tvar{'y}; 'tau}} in BTerm{0} }

(* The checker's branches, each over abstract children. *)
interactive tc_let_case :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- tc{btrue; 'e1} in BTerm{0} + unit } -->
   sequent { <H> >- tc{btrue; subst{'b; a_tvar{'ty}}} in BTerm{0} + unit } -->
   sequent { <H> >- decide{tc{btrue; 'e1}; t1. ifthenelse{ty_eq{'t1; 'ty}; tc{btrue; subst{'b; a_tvar{'ty}}}; inr{it}}; x. inr{it}} in BTerm{0} + unit }

interactive tc_app_case :
   sequent { <H> >- tc{bfalse; 'a1} in BTerm{0} + unit } -->
   sequent { <H> >- tc{bfalse; 'a2} in BTerm{0} + unit } -->
   sequent { <H> >- decide{tc{bfalse; 'a1}; tfun. decide{tc{bfalse; 'a2}; targ. tc_arrow{'tfun; 'targ}; x. inr{it}}; x. inr{it}} in BTerm{0} + unit }

interactive tc_if_case :
   sequent { <H> >- tc{bfalse; 'a} in BTerm{0} + unit } -->
   sequent { <H> >- tc{btrue; 'e1} in BTerm{0} + unit } -->
   sequent { <H> >- tc{btrue; 'e2} in BTerm{0} + unit } -->
   sequent { <H> >- decide{tc{bfalse; 'a}; tb. decide{tc{btrue; 'e1}; t1. decide{tc{btrue; 'e2}; t2.
      ifthenelse{band{ty_eq{'tb; ty_bool}; ty_eq{'t1; 't2}}; inl{'t1}; inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}} in BTerm{0} + unit }

interactive tc_lam_case :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- tc{btrue; subst{'b; a_tvar{'ty}}} in BTerm{0} + unit } -->
   sequent { <H> >- decide{tc{btrue; subst{'b; a_tvar{'ty}}}; t2. inl{ty_arrow{'ty; 't2}}; x. inr{it}} in BTerm{0} + unit }

interactive tc_fix_case :
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   sequent { <H> >- tc{btrue; subst{subst{'b; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}} in BTerm{0} + unit } -->
   sequent { <H> >- decide{tc{btrue; subst{subst{'b; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}}; t2.
      ifthenelse{ty_eq{'t2; 'ty2}; inl{ty_arrow{'ty1; 'ty2}}; inr{it}}; x. inr{it}} in BTerm{0} + unit }

(* The prim branch checks the argument list and its tail by dest_bterm, so the motive
   also carries those two bodies for every term: the case analysis then always lands on
   the induction's own variable, and the induction needs children only. *)
define unfold_restP : restP{'t} <-->
   all tau: list{BTerm{0}}. (length{'tau} = bdepth{'t} in int =>
      all p: Operator. all t1: BTerm{0}.
         dest_bterm{substl{'t; map{y. a_tvar{'y}; 'tau}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc{bfalse; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} in BTerm{0} + unit)

define unfold_argsP : argsP{'t} <-->
   all tau: list{BTerm{0}}. (length{'tau} = bdepth{'t} in int =>
      all p: Operator.
         dest_bterm{substl{'t; map{y. a_tvar{'y}; 'tau}}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc{bfalse; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc{bfalse; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} in BTerm{0} + unit)

interactive restP_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- restP{var{'l; 'r}} }

interactive argsP_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- argsP{var{'l; 'r}} }

interactive restP_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. tcP{'c}} } -->
   sequent { <H> >- restP{mk_bterm{'d; 'op; 'st}} }

interactive argsP_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. tcP{'c}} } -->
   sequent { <H> >- all_list{'st; c. restP{'c}} } -->
   sequent { <H> >- argsP{mk_bterm{'d; 'op; 'st}} }

(* A node, given the three motives on its children. *)
interactive tcP_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. tcP{'c}} } -->
   sequent { <H> >- all_list{'st; c. argsP{'c}} } -->
   sequent { <H> >- all_list{'st; c. restP{'c}} } -->
   sequent { <H> >- tcP{mk_bterm{'d; 'op; 'st}} }

(* The induction. *)
interactive tc_tait :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- tcP{'t} & restP{'t} & argsP{'t} }

(* A4: the checker is total on closed terms. *)
interactive tc0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- tc{'m; 'e} in BTerm{0} + unit }
