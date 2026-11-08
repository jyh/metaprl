(*
 * O95 VIR L2, the MetaPRL arm: sem (Y5) part 2, LOCAL UNCOUNTED DRAFT.  tc2r is total on closed
 * terms (the Tait-style motive of virl1_tot4, over L2's operators).  This part starts with the
 * well-formedness of the type readers and name-list helpers tc2r calls.
 *)
extends Virl2_semc

open Basic_tactics

(* L2 type equality is a boolean on all terms (it recurses on the two arrow components). *)
interactive ty_eq2_aux :
   [wf] sequent { <H> >- 't1 in BTerm } -->
   sequent { <H> >- all t2: BTerm. ty_eq2{'t1; 't2} in bool }

interactive ty_eq2_wf {| intro [] |} :
   [wf] sequent { <H> >- 't1 in BTerm } -->
   [wf] sequent { <H> >- 't2 in BTerm } -->
   sequent { <H> >- ty_eq2{'t1; 't2} in bool }

interactive no_cap_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- no_cap{'t} in bool }

interactive tc_arrow2_wf :
   [wf] sequent { <H> >- 'tfun in BTerm } -->
   [wf] sequent { <H> >- 'targ in BTerm } -->
   sequent { <H> >- tc_arrow2{'tfun; 'targ} in BTerm + unit }

interactive tc_arrow20_wf {| intro [] |} :
   [wf] sequent { <H> >- 'tfun in BTerm{0} } -->
   [wf] sequent { <H> >- 'targ in BTerm } -->
   sequent { <H> >- tc_arrow2{'tfun; 'targ} in BTerm{0} + unit }

interactive lmem_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'l in list{int} } -->
   sequent { <H> >- lmem{'k; 'l} in bool }

interactive lrem_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'l in list{int} } -->
   sequent { <H> >- lrem{'k; 'l} in list{int} }

(* Tokens, three-sorted: a type placeholder, a capability placeholder, a runtime capability. *)
define unfold_tok2 : tok2{'y} <--> decide{'y; ty. a_tvar{'ty}; r. decide{'r; k. a_cvar{'k}; p. capv{'p}}}

(* The motive: tc2r lands in BTerm{0} + unit on t with ALL its outer binders instantiated by tokens,
   for every mode, name counter and live-name list. *)
define unfold_tc2rP : tc2rP{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int =>
      all m: bool. all n: int. all dl: list{int}.
         tc2r{'m; 'n; 'dl; substl{'t; map{y. tok2{'y}; 'tau}}} in BTerm{0} + unit)

interactive tok20_wf {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- tok2{'y} in BTerm{0} }

interactive toks20_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l in list{BTerm{0} + (int + int)} } -->
   sequent { <H> >- map{y. tok2{'y}; 'l} in list{BTerm{0}} }

(* The checker on a token. *)
interactive tc2r_tok {| intro [] |} :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- tc2r{'m; 'n; 'dl; tok2{'y}} in BTerm{0} + unit }

(* A variable instantiates to a token. *)
interactive tc2rP_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- tc2rP{var{'l; 'r}} }

(* The motive, instantiated where the checker's recursive calls land. *)
interactive tc2rP_inst0 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tc2rP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} in int } -->
   sequent { <H> >- tc2r{'m; 'n; 'dl; substl{'c; map{y. tok2{'y}; 'tau}}} in BTerm{0} + unit }

interactive tc2rP_inst1 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tc2rP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 1 in int } -->
   sequent { <H> >- tc2r{'m; 'n; 'dl; subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y}}} in BTerm{0} + unit }

interactive tc2rP_inst2 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y1 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tc2rP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 2 in int } -->
   sequent { <H> >- tc2r{'m; 'n; 'dl; subst{subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y1}}; tok2{'y2}}} in BTerm{0} + unit }

(* The two token forms the checker substitutes, as tokens. *)
interactive_rw tok2_tvar : a_tvar{'ty} <--> tok2{inl{'ty}}
interactive_rw tok2_cvar : a_cvar{'k} <--> tok2{inr{inl{'k}}}

(* Closed instances by tokens, as an intro rule for the branch goals. *)
interactive substl_tok20_wf {| intro [] |} :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- bdepth{'x} = length{'tau} in int } -->
   sequent { <H> >- substl{'x; map{y. tok2{'y}; 'tau}} in BTerm{0} }

(* The checker's branches, each over abstract children. *)
interactive tc2r_ret_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- tc2r{bfalse; 'n; nil; 'a} in BTerm{0} + unit } -->
   sequent { <H> >- decide{cn2{'a};
      k. ifthenelse{band{beq_int{length{'dl}; 1}; beq_int{hd{'dl}; 'k}}; inl{ty_cap}; inr{it}};
      x. ifthenelse{beq_int{length{'dl}; 0}; tc2r{bfalse; 'n; nil; 'a}; inr{it}}} in BTerm{0} + unit }

interactive tc2r_let_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'e1 in BTerm } -->
   sequent { <H> >- tc2r{btrue; 'n +@ 1; lfilt2{'e1; 'dl}; 'e1} in BTerm{0} + unit } -->
   sequent { <H> >- tc2r{btrue; 'n +@ 1; append{lfiltn2{'e1; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}} in BTerm{0} + unit } -->
   sequent { <H> >- tc2r{btrue; 'n +@ 1; lfiltn2{'e1; 'dl}; subst{'b; a_tvar{'ty}}} in BTerm{0} + unit } -->
   sequent { <H> >- decide{tc2r{btrue; 'n +@ 1; lfilt2{'e1; 'dl}; 'e1}; t1.
      ifthenelse{ty_eq2{'t1; 'ty};
         ifthenelse{ty_eq2{'t1; ty_cap};
            tc2r{btrue; 'n +@ 1; append{lfiltn2{'e1; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}};
            tc2r{btrue; 'n +@ 1; lfiltn2{'e1; 'dl}; subst{'b; a_tvar{'ty}}}};
         inr{it}}; x. inr{it}} in BTerm{0} + unit }

interactive tc2r_app_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tc2r{bfalse; 'n; nil; 'a1} in BTerm{0} + unit } -->
   sequent { <H> >- tc2r{bfalse; 'n; nil; 'a2} in BTerm{0} + unit } -->
   sequent { <H> >- ifthenelse{beq_int{length{'dl}; 0};
      decide{tc2r{bfalse; 'n; nil; 'a1}; tfun. decide{tc2r{bfalse; 'n; nil; 'a2}; targ.
         tc_arrow2{'tfun; 'targ}; x. inr{it}}; x. inr{it}}; inr{it}} in BTerm{0} + unit }

interactive tc2r_if_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tc2r{bfalse; 'n; nil; 'a} in BTerm{0} + unit } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; 'e1} in BTerm{0} + unit } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; 'e2} in BTerm{0} + unit } -->
   sequent { <H> >- decide{tc2r{bfalse; 'n; nil; 'a}; tb. decide{tc2r{btrue; 'n; 'dl; 'e1}; t1. decide{tc2r{btrue; 'n; 'dl; 'e2}; t2.
      ifthenelse{band{ty_eq2{'tb; ty_bool}; ty_eq2{'t1; 't2}}; inl{'t1}; inr{it}};
      x. inr{it}}; x. inr{it}}; x. inr{it}} in BTerm{0} + unit }

interactive tc2r_lam_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- tc2r{btrue; 'n; nil; subst{'b; a_tvar{'ty}}} in BTerm{0} + unit } -->
   sequent { <H> >- ifthenelse{no_cap{'ty};
      decide{tc2r{btrue; 'n; nil; subst{'b; a_tvar{'ty}}}; t2.
         ifthenelse{no_cap{'t2}; inl{ty_arrow{'ty; 't2}}; inr{it}}; x. inr{it}}; inr{it}} in BTerm{0} + unit }

interactive tc2r_fix_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   sequent { <H> >- tc2r{btrue; 'n; nil; subst{subst{'b; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}} in BTerm{0} + unit } -->
   sequent { <H> >- ifthenelse{band{no_cap{'ty1}; no_cap{'ty2}};
      decide{tc2r{btrue; 'n; nil; subst{subst{'b; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}}; t2.
         ifthenelse{ty_eq2{'t2; 'ty2}; inl{ty_arrow{'ty1; 'ty2}}; inr{it}}; x. inr{it}}; inr{it}} in BTerm{0} + unit }

(* The argument list reader is total on terms. *)
interactive argl_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- Virl2_typing!argl{'t} in list{BTerm} + unit }

interactive argl_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- Virl2_typing!argl{'t} in list{BTerm} + unit }

(* The eff branch's two structural steps: the effect child's operator, and the argument list. *)
interactive tc2r_dest_case :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H>; o: Operator >- 'F['o] in BTerm{0} + unit } -->
   sequent { <H> >- dest_bterm{'t; l, r. inr{it}; d, o, st. 'F['o]} in BTerm{0} + unit }

interactive tc2r_argl_case :
   [wf] sequent { <H> >- 'A in BTerm } -->
   sequent { <H>; xs: list{BTerm}; w: Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit >- 'G['xs] in BTerm{0} + unit } -->
   sequent { <H> >- decide{Virl2_typing!argl{'A}; xs. 'G['xs]; x. inr{it}} in BTerm{0} + unit }

(* The eff branch's body, over an abstract operator and argument list.  Each argument call is a premise
   guarded EXACTLY by the code's own arity-and-type test; each continuation by the motive. *)
interactive tc2r_eff_body :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 1}; ty_eq2{'ty; ty_cap}}} >- tc2r{bfalse; 'n; nil; hd{'xs}} in BTerm{0} + unit } -->
   sequent { <H> >- tc2r{btrue; 'n +@ 1; append{'dl; 'n :: nil}; subst{'K; a_cvar{'n}}} in BTerm{0} + unit } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 2}; ty_eq2{'ty; ty_int}}} >- tc2r{bfalse; 'n; nil; hd{tl{'xs}}} in BTerm{0} + unit } -->
   sequent { <H> >- tc2r{btrue; 'n +@ 1; 'dl; subst{'K; a_tvar{ty_int}}} in BTerm{0} + unit } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 3}; ty_eq2{'ty; ty_cap}}} >- tc2r{bfalse; 'n; nil; hd{tl{'xs}}} in BTerm{0} + unit } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 3}; ty_eq2{'ty; ty_cap}}} >- tc2r{bfalse; 'n; nil; hd{tl{tl{'xs}}}} in BTerm{0} + unit } -->
   sequent { <H>; k: int >- tc2r{btrue; 'n +@ 1; append{lrem{'k; 'dl}; 'n :: nil}; subst{'K; a_cvar{'n}}} in BTerm{0} + unit } -->
   sequent { <H>; k: int >- tc2r{btrue; 'n +@ 1; lrem{'k; 'dl}; subst{'K; a_tvar{ty_unit}}} in BTerm{0} + unit } -->
   sequent { <H> >-
         ifthenelse{is_same_op{'o; alloc_op};
            ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq2{'ty; ty_cap}};
               decide{tc2r{bfalse; 'n; nil; hd{'xs}}; targ0. ifthenelse{ty_eq2{'targ0; ty_int};
                  tc2r{btrue; 'n +@ 1; append{'dl; 'n :: nil}; subst{'K; a_cvar{'n}}}; inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; load_op};
            ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq2{'ty; ty_int}};
               decide{cn2{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  decide{tc2r{bfalse; 'n; nil; hd{tl{'xs}}}; tidx. ifthenelse{ty_eq2{'tidx; ty_int};
                     tc2r{btrue; 'n +@ 1; 'dl; subst{'K; a_tvar{ty_int}}}; inr{it}}; x. inr{it}};
                  inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; store_op};
            ifthenelse{band{beq_int{length{'xs}; 3}; ty_eq2{'ty; ty_cap}};
               decide{cn2{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  decide{tc2r{bfalse; 'n; nil; hd{tl{'xs}}}; tidx. decide{tc2r{bfalse; 'n; nil; hd{tl{tl{'xs}}}}; tval.
                     ifthenelse{band{ty_eq2{'tidx; ty_int}; ty_eq2{'tval; ty_int}};
                        tc2r{btrue; 'n +@ 1; append{lrem{'k; 'dl}; 'n :: nil}; subst{'K; a_cvar{'n}}}; inr{it}};
                     x. inr{it}}; x. inr{it}};
                  inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; free_op};
            ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq2{'ty; ty_unit}};
               decide{cn2{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  tc2r{btrue; 'n +@ 1; lrem{'k; 'dl}; subst{'K; a_tvar{ty_unit}}}; inr{it}}; x. inr{it}};
               inr{it}};
         inr{it}}}}} in BTerm{0} + unit }

(* The prim branch checks the argument list and its tail by dest_bterm (L1's restP/argsP), so the
   motive also carries those two bodies, over tc2r in argument mode (bfalse, nil) for every counter. *)
define unfold_prestP : prestP{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int =>
      all p: Operator. all t1: BTerm{0}. all n: int.
         dest_bterm{substl{'t; map{y. tok2{'y}; 'tau}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc2r{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} in BTerm{0} + unit)

define unfold_pargP : pargP{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int =>
      all p: Operator. all n: int.
         dest_bterm{substl{'t; map{y. tok2{'y}; 'tau}}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc2r{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc2r{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} in BTerm{0} + unit)

(* The two bodies on a token (no token is a nil or cons node). *)
interactive prest_tok {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- dest_bterm{tok2{'y}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc2r{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} in BTerm{0} + unit }

interactive parg_tok {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- dest_bterm{tok2{'y}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc2r{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc2r{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} in BTerm{0} + unit }

interactive prestP_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- prestP{var{'l; 'r}} }

interactive pargP_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- pargP{var{'l; 'r}} }

interactive prestP_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. tc2rP{'c}} } -->
   sequent { <H> >- prestP{mk_bterm{'d; 'op; 'st}} }

interactive pargP_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. tc2rP{'c}} } -->
   sequent { <H> >- all_list{'st; c. prestP{'c}} } -->
   sequent { <H> >- pargP{mk_bterm{'d; 'op; 'st}} }

(* The eff branch reads its argument list by argl, which is RECURSIVE, so the motive carries every position:
   the k-th argument, when it exists, is total under tc2r in argument mode. *)
define unfold_effaP : effaP{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int =>
      all n: int. all k: nat.
         decide{Virl2_typing!argl{substl{'t; map{y. tok2{'y}; 'tau}}}; xs.
            ifthenelse{lt_bool{'k; length{'xs}}; tc2r{bfalse; 'n; nil; nth{'xs; 'k}}; inr{it}}; x. inr{it}} in BTerm{0} + unit)

(* No token is an argument list. *)
interactive effa_tok {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- decide{Virl2_typing!argl{tok2{'y}}; xs.
            ifthenelse{lt_bool{'k; length{'xs}}; tc2r{bfalse; 'n; nil; nth{'xs; 'k}}; inr{it}}; x. inr{it}} in BTerm{0} + unit }

interactive effaP_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- effaP{var{'l; 'r}} }

(* Case analysis through a conditional and through an injecting case. *)
interactive_rw decide_ite :
   ('b in bool) -->
   decide{ifthenelse{'b; 'x; 'y}; u. 'A['u]; v. 'B['v]} <--> ifthenelse{'b; decide{'x; u. 'A['u]; v. 'B['v]}; decide{'y; u. 'A['u]; v. 'B['v]}}

interactive_rw decide_decide :
   ('X in list{BTerm} + unit) -->
   decide{decide{'X; u. inl{'f['u]}; v. inr{it}}; a. 'A['a]; b. inr{it}} <--> decide{'X; u. 'A['f['u]]; v. inr{it}}

(* One position past the head of an argument list. *)
interactive effa_cons :
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- tc2r{bfalse; 'n; nil; 'a} in BTerm{0} + unit } -->
   sequent { <H>; j: nat >- ifthenelse{lt_bool{'j; length{'xs}}; tc2r{bfalse; 'n; nil; nth{'xs; 'j}}; inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- ifthenelse{lt_bool{'k; length{'a :: 'xs}}; tc2r{bfalse; 'n; nil; nth{'a :: 'xs; 'k}}; inr{it}} in BTerm{0} + unit }

interactive effaP_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. tc2rP{'c}} } -->
   sequent { <H> >- all_list{'st; c. effaP{'c}} } -->
   sequent { <H> >- effaP{mk_bterm{'d; 'op; 'st}} }

(* A position of a named argument list, from the eff motive at that position. *)
interactive effa_at 'A :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- 'k < length{'xs} } -->
   sequent { <H> >- decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'k; length{'ys}}; tc2r{bfalse; 'n; nil; nth{'ys; 'k}}; inr{it}}; x. inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- tc2r{bfalse; 'n; nil; nth{'xs; 'k}} in BTerm{0} + unit }

(* The eff code's band-guarded argument reads, from the eff motive. *)
interactive effa_b1 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 1}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2r{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- tc2r{bfalse; 'n; nil; hd{'xs}} in BTerm{0} + unit }

interactive effa_b2 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 2}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2r{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- tc2r{bfalse; 'n; nil; hd{tl{'xs}}} in BTerm{0} + unit }

interactive effa_b3a 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 3}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2r{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- tc2r{bfalse; 'n; nil; hd{tl{'xs}}} in BTerm{0} + unit }

interactive effa_b3b 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 3}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2r{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- tc2r{bfalse; 'n; nil; hd{tl{tl{'xs}}}} in BTerm{0} + unit }

(* The node case of the Tait induction. *)
interactive tc2rP_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. tc2rP{'c}} } -->
   sequent { <H> >- all_list{'st; c. pargP{'c}} } -->
   sequent { <H> >- all_list{'st; c. prestP{'c}} } -->
   sequent { <H> >- all_list{'st; c. effaP{'c}} } -->
   sequent { <H> >- tc2rP{mk_bterm{'d; 'op; 'st}} }

(* The induction: all four motives at once. *)
interactive tc2r_tait :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- tc2rP{'t} & prestP{'t} & pargP{'t} & effaP{'t} }

(* The runtime checker is total on closed terms. *)
interactive tc2r0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- tc2r{'m; 'n; 'dl; 'e} in BTerm{0} + unit }
