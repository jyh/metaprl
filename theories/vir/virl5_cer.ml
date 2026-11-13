(*
 * O95 VIR L5, the MetaPRL arm: CE's typing half (G4), third slice, a PORT of virl4_cer (A4): on a closed l5ok term,
 * every inl result of L2's checker tc2m is l5ok, so ty_eq5 / no_cap5 / tc_arrow5 / is_lent meet an l5-free first
 * argument in the main statement's node case.  virl4_cer is not edited.  virl4_cer's own header reads:
 * O95 VIR L4, the MetaPRL arm: CE's typing half (F16; DECLARATIONS amendment 2026-11-08 19:03), the RESULT fact: on a closed
 * l2ok term, every inl result of L2's checker tc2m is l2ok (so ty_eq4 / no_cap4 / tc_arrow4 meet a lock-free first argument
 * in the main statement's node case).  A port of virl4_tc2t (tc2m total) with the result type refined to
 * {rr: BTerm{0} | l2ok rr} + unit and an l2ok antecedent on each motive's instance.  virl4_tc2t is not edited.
 *)
extends Virl5_cem
extends Virl2_semr

open Basic_tactics


(* The checker's constant results are l5ok, and so are L1's primitive typings and the application check's result. *)
interactive l5ok_tycap :
   sequent { <H> >- "assert"{l5ok{ty_cap}} }

interactive l5ok_tybool :
   sequent { <H> >- "assert"{l5ok{ty_bool}} }

(* The checker's tokens are l5ok (a type token when its type is), and so is one or two token instantiations of an l5ok child. *)
interactive l5ok_tok2_tvar :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- "assert"{l5ok{'T}} } -->
   sequent { <H> >- "assert"{l5ok{tok2{inl{'T}}}} }

interactive l5ok_tok2_cvar :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- "assert"{l5ok{tok2{inr{inl{'k}}}}} }

interactive l5ok_inst1 :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- length{'tau} +@ 1 <= bdepth{'x} } -->
   sequent { <H> >- "assert"{l5ok{substl{'x; map{y. tok2{'y}; 'tau}}}} } -->
   sequent { <H> >- "assert"{l5ok{tok2{'y}}} } -->
   sequent { <H> >- l5ok{subst{substl{'x; map{y. tok2{'y}; 'tau}}; tok2{'y}}} = btrue in bool }

interactive l5ok_inst2 :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'y1 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   sequent { <H> >- length{'tau} +@ 2 <= bdepth{'x} } -->
   sequent { <H> >- "assert"{l5ok{substl{'x; map{y. tok2{'y}; 'tau}}}} } -->
   sequent { <H> >- "assert"{l5ok{tok2{'y1}}} } -->
   sequent { <H> >- "assert"{l5ok{tok2{'y2}}} } -->
   sequent { <H> >- l5ok{subst{subst{substl{'x; map{y. tok2{'y}; 'tau}}; tok2{'y1}}; tok2{'y2}}} = btrue in bool }

interactive cer_pty {| intro [] |} :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 't2 in BTerm{0} } -->
   sequent { <H> >- pty{'p; 't1; 't2} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

interactive cer_pty1 {| intro [] |} :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   sequent { <H> >- pty1{'p; 't1} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

(* The motive: tc2m lands in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit on t with ALL its outer binders instantiated by tokens,
   for every mode, name counter and live-name list. *)
define unfold_cerP : cerP{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int =>
      all m: bool. all n: int. all dl: list{int}.
         (l5ok{substl{'t; map{y. tok2{'y}; 'tau}}} = btrue in bool => tc2m{'m; 'n; 'dl; substl{'t; map{y. tok2{'y}; 'tau}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit))

(* A type token's payload is l5ok when the token is. *)
interactive l5ok_tvar_inv :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- "assert"{l5ok{a_tvar{'T}}} } -->
   sequent { <H> >- "assert"{l5ok{'T}} }

(* One node of l5ok (l5free_mk's twin). *)
interactive_rw l5ok_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   l5ok{mk_bterm{'d; 'op; 'st}} <-->
      ifthenelse{bor{is_l5op{'op}; bor{is_same_op{'op; arrow5_op}; is_same_op{'op; lent_op}}}; bfalse; list_ind{map{x. l5ok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}}

(* A child of an l5ok node is l5ok. *)
interactive l5ok_kid 'd 'op 'st :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- l5ok{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- "assert"{l5ok{nth{'st; 'i}}} }

interactive cer_arrow_aux :
   [wf] sequent { <H> >- 'targ in BTerm{0} } -->
   sequent { <H> >- all tfun: BTerm{0}. ("assert"{l5ok{'tfun}} => tc_arrow2{'tfun; 'targ} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit) }

interactive cer_arrow :
   [wf] sequent { <H> >- 'tfun in BTerm{0} } -->
   [wf] sequent { <H> >- 'targ in BTerm{0} } -->
   sequent { <H> >- "assert"{l5ok{'tfun}} } -->
   sequent { <H> >- tc_arrow2{'tfun; 'targ} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

interactive cer_tok_aux :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- all y: BTerm{0} + (int + int). ("assert"{l5ok{tok2{'y}}} => tc2m{'m; 'n; 'dl; tok2{'y}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit) }

(* The checker on a token. *)
interactive cer_tok :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- "assert"{l5ok{tok2{'y}}} } -->
   sequent { <H> >- tc2m{'m; 'n; 'dl; tok2{'y}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

(* A variable instantiates to a token. *)
interactive cerP_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- cerP{var{'l; 'r}} }

(* The motive, instantiated where the checker's recursive calls land. *)
interactive cerP_inst0 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- cerP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} in int } -->
   sequent { <H> >- l5ok{substl{'c; map{y. tok2{'y}; 'tau}}} = btrue in bool } -->
   sequent { <H> >- tc2m{'m; 'n; 'dl; substl{'c; map{y. tok2{'y}; 'tau}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

interactive cerP_inst1 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- cerP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 1 in int } -->
   sequent { <H> >- l5ok{subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y}}} = btrue in bool } -->
   sequent { <H> >- tc2m{'m; 'n; 'dl; subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

interactive cerP_inst2 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y1 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- cerP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 2 in int } -->
   sequent { <H> >- l5ok{subst{subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y1}}; tok2{'y2}}} = btrue in bool } -->
   sequent { <H> >- tc2m{'m; 'n; 'dl; subst{subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y1}}; tok2{'y2}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

(* The checker's branches, each over abstract children. *)
interactive cer_ret_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; 'a} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- decide{cvar_name{'a};
      k. ifthenelse{band{beq_int{length{'dl}; 1}; beq_int{hd{'dl}; 'k}}; inl{ty_cap}; inr{it}};
      x. ifthenelse{beq_int{length{'dl}; 0}; tc2m{bfalse; 'n; nil; 'a}; inr{it}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

interactive cer_let_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'e1 in BTerm } -->
   sequent { <H> >- tc2m{btrue; 'n +@ 1; lfilt{'e1; 'dl}; 'e1} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- tc2m{btrue; 'n +@ 1; append{lfiltn{'e1; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- tc2m{btrue; 'n +@ 1; lfiltn{'e1; 'dl}; subst{'b; a_tvar{'ty}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- decide{tc2m{btrue; 'n +@ 1; lfilt{'e1; 'dl}; 'e1}; t1.
      ifthenelse{ty_eq2{'t1; 'ty};
         ifthenelse{ty_eq2{'t1; ty_cap};
            tc2m{btrue; 'n +@ 1; append{lfiltn{'e1; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}};
            tc2m{btrue; 'n +@ 1; lfiltn{'e1; 'dl}; subst{'b; a_tvar{'ty}}}};
         inr{it}}; x. inr{it}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

interactive cer_app_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; 'a1} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; 'a2} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- ifthenelse{beq_int{length{'dl}; 0};
      decide{tc2m{bfalse; 'n; nil; 'a1}; tfun. decide{tc2m{bfalse; 'n; nil; 'a2}; targ.
         tc_arrow2{'tfun; 'targ}; x. inr{it}}; x. inr{it}}; inr{it}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

interactive cer_if_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; 'a} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- tc2m{btrue; 'n; 'dl; 'e1} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- tc2m{btrue; 'n; 'dl; 'e2} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- decide{tc2m{bfalse; 'n; nil; 'a}; tb. decide{tc2m{btrue; 'n; 'dl; 'e1}; t1. decide{tc2m{btrue; 'n; 'dl; 'e2}; t2.
      ifthenelse{band{ty_eq2{'tb; ty_bool}; ty_eq2{'t1; 't2}}; inl{'t1}; inr{it}};
      x. inr{it}}; x. inr{it}}; x. inr{it}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

interactive cer_lam_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- "assert"{l5ok{'ty}} } -->
   sequent { <H> >- tc2m{btrue; 'n; nil; subst{'b; a_tvar{'ty}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- ifthenelse{no_cap{'ty};
      decide{tc2m{btrue; 'n; nil; subst{'b; a_tvar{'ty}}}; t2.
         ifthenelse{no_cap{'t2}; inl{ty_arrow{'ty; 't2}}; inr{it}}; x. inr{it}}; inr{it}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

interactive cer_fix_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   sequent { <H> >- "assert"{l5ok{'ty1}} } -->
   sequent { <H> >- "assert"{l5ok{'ty2}} } -->
   sequent { <H> >- tc2m{btrue; 'n; nil; subst{subst{'b; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- ifthenelse{band{no_cap{'ty1}; no_cap{'ty2}};
      decide{tc2m{btrue; 'n; nil; subst{subst{'b; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}}; t2.
         ifthenelse{ty_eq2{'t2; 'ty2}; inl{ty_arrow{'ty1; 'ty2}}; inr{it}}; x. inr{it}}; inr{it}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

(* The eff branch's two structural steps: the effect child's operator, and the argument list. *)
interactive cer_dest_case :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H>; o: Operator >- 'F['o] in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- dest_bterm{'t; l, r. inr{it}; d, o, st. 'F['o]} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

interactive cer_argl_case :
   [wf] sequent { <H> >- 'A in BTerm } -->
   sequent { <H>; xs: list{BTerm}; w: Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit >- 'G['xs] in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- decide{Virl2_typing!argl{'A}; xs. 'G['xs]; x. inr{it}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

(* The eff branch's body, over an abstract operator and argument list.  Each argument call is a premise
   guarded EXACTLY by the code's own arity-and-type test; each continuation by the motive. *)
interactive cer_eff_body :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 1}; ty_eq2{'ty; ty_cap}}} >- tc2m{bfalse; 'n; nil; hd{'xs}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- tc2m{btrue; 'n +@ 1; append{'dl; 'n :: nil}; subst{'K; a_cvar{'n}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 2}; ty_eq2{'ty; ty_int}}} >- tc2m{bfalse; 'n; nil; hd{tl{'xs}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- tc2m{btrue; 'n +@ 1; 'dl; subst{'K; a_tvar{ty_int}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 3}; ty_eq2{'ty; ty_cap}}} >- tc2m{bfalse; 'n; nil; hd{tl{'xs}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 3}; ty_eq2{'ty; ty_cap}}} >- tc2m{bfalse; 'n; nil; hd{tl{tl{'xs}}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H>; k: int >- tc2m{btrue; 'n +@ 1; append{lrem{'k; 'dl}; 'n :: nil}; subst{'K; a_cvar{'n}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H>; k: int >- tc2m{btrue; 'n +@ 1; lrem{'k; 'dl}; subst{'K; a_tvar{ty_unit}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >-
         ifthenelse{is_same_op{'o; alloc_op};
            ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq2{'ty; ty_cap}};
               decide{tc2m{bfalse; 'n; nil; hd{'xs}}; targ0. ifthenelse{ty_eq2{'targ0; ty_int};
                  tc2m{btrue; 'n +@ 1; append{'dl; 'n :: nil}; subst{'K; a_cvar{'n}}}; inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; load_op};
            ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq2{'ty; ty_int}};
               decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  decide{tc2m{bfalse; 'n; nil; hd{tl{'xs}}}; tidx. ifthenelse{ty_eq2{'tidx; ty_int};
                     tc2m{btrue; 'n +@ 1; 'dl; subst{'K; a_tvar{ty_int}}}; inr{it}}; x. inr{it}};
                  inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; store_op};
            ifthenelse{band{beq_int{length{'xs}; 3}; ty_eq2{'ty; ty_cap}};
               decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  decide{tc2m{bfalse; 'n; nil; hd{tl{'xs}}}; tidx. decide{tc2m{bfalse; 'n; nil; hd{tl{tl{'xs}}}}; tval.
                     ifthenelse{band{ty_eq2{'tidx; ty_int}; ty_eq2{'tval; ty_int}};
                        tc2m{btrue; 'n +@ 1; append{lrem{'k; 'dl}; 'n :: nil}; subst{'K; a_cvar{'n}}}; inr{it}};
                     x. inr{it}}; x. inr{it}};
                  inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; free_op};
            ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq2{'ty; ty_unit}};
               decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  tc2m{btrue; 'n +@ 1; lrem{'k; 'dl}; subst{'K; a_tvar{ty_unit}}}; inr{it}}; x. inr{it}};
               inr{it}};
         inr{it}}}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

(* The prim branch checks the argument list and its tail by dest_bterm (L1's restP/argsP), so the
   motive also carries those two bodies, over tc2m in argument mode (bfalse, nil) for every counter. *)
define unfold_prestR : prestR{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int =>
      all p: Operator. all t1: BTerm{0}. all n: int.
         (l5ok{substl{'t; map{y. tok2{'y}; 'tau}}} = btrue in bool => dest_bterm{substl{'t; map{y. tok2{'y}; 'tau}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit))

define unfold_pargR : pargR{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int =>
      all p: Operator. all n: int.
         (l5ok{substl{'t; map{y. tok2{'y}; 'tau}}} = btrue in bool => dest_bterm{substl{'t; map{y. tok2{'y}; 'tau}}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit))

(* The two bodies on a token (no token is a nil or cons node). *)
interactive prestr_tok {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- dest_bterm{tok2{'y}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

interactive pargr_tok {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- dest_bterm{tok2{'y}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

interactive prestR_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- prestR{var{'l; 'r}} }

interactive pargR_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- pargR{var{'l; 'r}} }

interactive prestR_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. cerP{'c}} } -->
   sequent { <H> >- prestR{mk_bterm{'d; 'op; 'st}} }

interactive pargR_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. cerP{'c}} } -->
   sequent { <H> >- all_list{'st; c. prestR{'c}} } -->
   sequent { <H> >- pargR{mk_bterm{'d; 'op; 'st}} }

(* The eff branch reads its argument list by argl, which is RECURSIVE, so the motive carries every position:
   the k-th argument, when it exists, is total under tc2m in argument mode. *)
define unfold_effaR : effaR{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int =>
      all n: int. all k: nat.
         (l5ok{substl{'t; map{y. tok2{'y}; 'tau}}} = btrue in bool => decide{Virl2_typing!argl{substl{'t; map{y. tok2{'y}; 'tau}}}; xs.
            ifthenelse{lt_bool{'k; length{'xs}}; tc2m{bfalse; 'n; nil; nth{'xs; 'k}}; inr{it}}; x. inr{it}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit))

(* No token is an argument list. *)
interactive effar_tok {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- decide{Virl2_typing!argl{tok2{'y}}; xs.
            ifthenelse{lt_bool{'k; length{'xs}}; tc2m{bfalse; 'n; nil; nth{'xs; 'k}}; inr{it}}; x. inr{it}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

interactive effaR_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- effaR{var{'l; 'r}} }

(* One position past the head of an argument list. *)
interactive effar_cons :
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; 'a} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H>; j: nat >- ifthenelse{lt_bool{'j; length{'xs}}; tc2m{bfalse; 'n; nil; nth{'xs; 'j}}; inr{it}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- ifthenelse{lt_bool{'k; length{'a :: 'xs}}; tc2m{bfalse; 'n; nil; nth{'a :: 'xs; 'k}}; inr{it}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

interactive effaR_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. cerP{'c}} } -->
   sequent { <H> >- all_list{'st; c. effaR{'c}} } -->
   sequent { <H> >- effaR{mk_bterm{'d; 'op; 'st}} }

(* A position of a named argument list, from the eff motive at that position. *)
interactive effar_at 'A :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- 'k < length{'xs} } -->
   sequent { <H> >- decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'k; length{'ys}}; tc2m{bfalse; 'n; nil; nth{'ys; 'k}}; inr{it}}; x. inr{it}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; nth{'xs; 'k}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

(* The eff code's band-guarded argument reads, from the eff motive. *)
interactive effar_b1 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 1}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; hd{'xs}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

interactive effar_b2 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 2}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; hd{tl{'xs}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

interactive effar_b3a 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 3}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; hd{tl{'xs}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

interactive effar_b3b 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 3}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; hd{tl{tl{'xs}}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

(* The node case of the Tait induction. *)
interactive cerP_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. cerP{'c}} } -->
   sequent { <H> >- all_list{'st; c. pargR{'c}} } -->
   sequent { <H> >- all_list{'st; c. prestR{'c}} } -->
   sequent { <H> >- all_list{'st; c. effaR{'c}} } -->
   sequent { <H> >- cerP{mk_bterm{'d; 'op; 'st}} }

(* The induction: all four motives at once. *)
interactive cer_tait :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- cerP{'t} & prestR{'t} & pargR{'t} & effaR{'t} }

(* The runtime checker is total on closed terms. *)
interactive cer0_wf :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- l5ok{'e} = btrue in bool } -->
   sequent { <H> >- tc2m{'m; 'n; 'dl; 'e} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

