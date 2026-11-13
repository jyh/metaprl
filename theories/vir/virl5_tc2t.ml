(*
 * O95 VIR L5, the MetaPRL arm: CE's typing half (G4), a VERBATIM PORT of virl4_tc2t (amendment A4: an L2 fact, imported
 * by copy so that L5 loads no L4 module; its counts are a port, reported apart from L5's own).  virl4_tc2t says:
 * owed lemma (1): L2's checker tc2m is
 * TOTAL on closed token instances (tc2m in BTerm{0} + unit), so the typing half can case-split a child's result.
 * A PORT of virl2_semt's tc2r_tait, statement for statement: tc2r -> tc2m, cn2 -> cvar_name, lfilt2/lfiltn2 ->
 * lfilt/lfiltn (tc2r is tc2m's text with exactly those readers changed, virl2_semc).  virl2_semt is not edited.
 *)
extends Virl5_cet
extends Virl2_sems

open Basic_tactics

(* virl4_prog's l4_lfilt_wf / l4_lfiltn_wf, restated (A4: reuse, reported apart). *)
interactive l5_lfilt_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'l in list{int} } -->
   sequent { <H> >- lfilt{'e; 'l} in list{int} }

interactive l5_lfiltn_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'l in list{int} } -->
   sequent { <H> >- lfiltn{'e; 'l} in list{int} }

(* The motive: tc2m lands in BTerm{0} + unit on t with ALL its outer binders instantiated by tokens,
   for every mode, name counter and live-name list. *)
define unfold_tctP : tctP{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int =>
      all m: bool. all n: int. all dl: list{int}.
         tc2m{'m; 'n; 'dl; substl{'t; map{y. tok2{'y}; 'tau}}} in BTerm{0} + unit)

(* The checker on a token. *)
interactive tct_tok {| intro [] |} :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- tc2m{'m; 'n; 'dl; tok2{'y}} in BTerm{0} + unit }

(* A variable instantiates to a token. *)
interactive tctP_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- tctP{var{'l; 'r}} }

(* The motive, instantiated where the checker's recursive calls land. *)
interactive tctP_inst0 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tctP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} in int } -->
   sequent { <H> >- tc2m{'m; 'n; 'dl; substl{'c; map{y. tok2{'y}; 'tau}}} in BTerm{0} + unit }

interactive tctP_inst1 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tctP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 1 in int } -->
   sequent { <H> >- tc2m{'m; 'n; 'dl; subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y}}} in BTerm{0} + unit }

interactive tctP_inst2 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y1 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tctP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 2 in int } -->
   sequent { <H> >- tc2m{'m; 'n; 'dl; subst{subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y1}}; tok2{'y2}}} in BTerm{0} + unit }

(* The checker's branches, each over abstract children. *)
interactive tct_ret_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; 'a} in BTerm{0} + unit } -->
   sequent { <H> >- decide{cvar_name{'a};
      k. ifthenelse{band{beq_int{length{'dl}; 1}; beq_int{hd{'dl}; 'k}}; inl{ty_cap}; inr{it}};
      x. ifthenelse{beq_int{length{'dl}; 0}; tc2m{bfalse; 'n; nil; 'a}; inr{it}}} in BTerm{0} + unit }

interactive tct_let_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'e1 in BTerm } -->
   sequent { <H> >- tc2m{btrue; 'n +@ 1; lfilt{'e1; 'dl}; 'e1} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{btrue; 'n +@ 1; append{lfiltn{'e1; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{btrue; 'n +@ 1; lfiltn{'e1; 'dl}; subst{'b; a_tvar{'ty}}} in BTerm{0} + unit } -->
   sequent { <H> >- decide{tc2m{btrue; 'n +@ 1; lfilt{'e1; 'dl}; 'e1}; t1.
      ifthenelse{ty_eq2{'t1; 'ty};
         ifthenelse{ty_eq2{'t1; ty_cap};
            tc2m{btrue; 'n +@ 1; append{lfiltn{'e1; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}};
            tc2m{btrue; 'n +@ 1; lfiltn{'e1; 'dl}; subst{'b; a_tvar{'ty}}}};
         inr{it}}; x. inr{it}} in BTerm{0} + unit }

interactive tct_app_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; 'a1} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; 'a2} in BTerm{0} + unit } -->
   sequent { <H> >- ifthenelse{beq_int{length{'dl}; 0};
      decide{tc2m{bfalse; 'n; nil; 'a1}; tfun. decide{tc2m{bfalse; 'n; nil; 'a2}; targ.
         tc_arrow2{'tfun; 'targ}; x. inr{it}}; x. inr{it}}; inr{it}} in BTerm{0} + unit }

interactive tct_if_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; 'a} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{btrue; 'n; 'dl; 'e1} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{btrue; 'n; 'dl; 'e2} in BTerm{0} + unit } -->
   sequent { <H> >- decide{tc2m{bfalse; 'n; nil; 'a}; tb. decide{tc2m{btrue; 'n; 'dl; 'e1}; t1. decide{tc2m{btrue; 'n; 'dl; 'e2}; t2.
      ifthenelse{band{ty_eq2{'tb; ty_bool}; ty_eq2{'t1; 't2}}; inl{'t1}; inr{it}};
      x. inr{it}}; x. inr{it}}; x. inr{it}} in BTerm{0} + unit }

interactive tct_lam_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- tc2m{btrue; 'n; nil; subst{'b; a_tvar{'ty}}} in BTerm{0} + unit } -->
   sequent { <H> >- ifthenelse{no_cap{'ty};
      decide{tc2m{btrue; 'n; nil; subst{'b; a_tvar{'ty}}}; t2.
         ifthenelse{no_cap{'t2}; inl{ty_arrow{'ty; 't2}}; inr{it}}; x. inr{it}}; inr{it}} in BTerm{0} + unit }

interactive tct_fix_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   sequent { <H> >- tc2m{btrue; 'n; nil; subst{subst{'b; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}} in BTerm{0} + unit } -->
   sequent { <H> >- ifthenelse{band{no_cap{'ty1}; no_cap{'ty2}};
      decide{tc2m{btrue; 'n; nil; subst{subst{'b; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}}; t2.
         ifthenelse{ty_eq2{'t2; 'ty2}; inl{ty_arrow{'ty1; 'ty2}}; inr{it}}; x. inr{it}}; inr{it}} in BTerm{0} + unit }

(* The eff branch's two structural steps: the effect child's operator, and the argument list. *)
interactive tct_dest_case :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H>; o: Operator >- 'F['o] in BTerm{0} + unit } -->
   sequent { <H> >- dest_bterm{'t; l, r. inr{it}; d, o, st. 'F['o]} in BTerm{0} + unit }

interactive tct_argl_case :
   [wf] sequent { <H> >- 'A in BTerm } -->
   sequent { <H>; xs: list{BTerm}; w: Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit >- 'G['xs] in BTerm{0} + unit } -->
   sequent { <H> >- decide{Virl2_typing!argl{'A}; xs. 'G['xs]; x. inr{it}} in BTerm{0} + unit }

(* The eff branch's body, over an abstract operator and argument list.  Each argument call is a premise
   guarded EXACTLY by the code's own arity-and-type test; each continuation by the motive. *)
interactive tct_eff_body :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 1}; ty_eq2{'ty; ty_cap}}} >- tc2m{bfalse; 'n; nil; hd{'xs}} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{btrue; 'n +@ 1; append{'dl; 'n :: nil}; subst{'K; a_cvar{'n}}} in BTerm{0} + unit } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 2}; ty_eq2{'ty; ty_int}}} >- tc2m{bfalse; 'n; nil; hd{tl{'xs}}} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{btrue; 'n +@ 1; 'dl; subst{'K; a_tvar{ty_int}}} in BTerm{0} + unit } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 3}; ty_eq2{'ty; ty_cap}}} >- tc2m{bfalse; 'n; nil; hd{tl{'xs}}} in BTerm{0} + unit } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 3}; ty_eq2{'ty; ty_cap}}} >- tc2m{bfalse; 'n; nil; hd{tl{tl{'xs}}}} in BTerm{0} + unit } -->
   sequent { <H>; k: int >- tc2m{btrue; 'n +@ 1; append{lrem{'k; 'dl}; 'n :: nil}; subst{'K; a_cvar{'n}}} in BTerm{0} + unit } -->
   sequent { <H>; k: int >- tc2m{btrue; 'n +@ 1; lrem{'k; 'dl}; subst{'K; a_tvar{ty_unit}}} in BTerm{0} + unit } -->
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
         inr{it}}}}} in BTerm{0} + unit }

(* The prim branch checks the argument list and its tail by dest_bterm (L1's restP/argsP), so the
   motive also carries those two bodies, over tc2m in argument mode (bfalse, nil) for every counter. *)
define unfold_prestM : prestM{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int =>
      all p: Operator. all t1: BTerm{0}. all n: int.
         dest_bterm{substl{'t; map{y. tok2{'y}; 'tau}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} in BTerm{0} + unit)

define unfold_pargM : pargM{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int =>
      all p: Operator. all n: int.
         dest_bterm{substl{'t; map{y. tok2{'y}; 'tau}}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} in BTerm{0} + unit)

(* The two bodies on a token (no token is a nil or cons node). *)
interactive prestm_tok {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- dest_bterm{tok2{'y}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} in BTerm{0} + unit }

interactive pargm_tok {| intro [] |} :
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
            inr{it}}} in BTerm{0} + unit }

interactive prestM_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- prestM{var{'l; 'r}} }

interactive pargM_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- pargM{var{'l; 'r}} }

interactive prestM_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. tctP{'c}} } -->
   sequent { <H> >- prestM{mk_bterm{'d; 'op; 'st}} }

interactive pargM_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. tctP{'c}} } -->
   sequent { <H> >- all_list{'st; c. prestM{'c}} } -->
   sequent { <H> >- pargM{mk_bterm{'d; 'op; 'st}} }

(* The eff branch reads its argument list by argl, which is RECURSIVE, so the motive carries every position:
   the k-th argument, when it exists, is total under tc2m in argument mode. *)
define unfold_effaM : effaM{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int =>
      all n: int. all k: nat.
         decide{Virl2_typing!argl{substl{'t; map{y. tok2{'y}; 'tau}}}; xs.
            ifthenelse{lt_bool{'k; length{'xs}}; tc2m{bfalse; 'n; nil; nth{'xs; 'k}}; inr{it}}; x. inr{it}} in BTerm{0} + unit)

(* No token is an argument list. *)
interactive effam_tok {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- decide{Virl2_typing!argl{tok2{'y}}; xs.
            ifthenelse{lt_bool{'k; length{'xs}}; tc2m{bfalse; 'n; nil; nth{'xs; 'k}}; inr{it}}; x. inr{it}} in BTerm{0} + unit }

interactive effaM_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- effaM{var{'l; 'r}} }

(* One position past the head of an argument list. *)
interactive effam_cons :
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; 'a} in BTerm{0} + unit } -->
   sequent { <H>; j: nat >- ifthenelse{lt_bool{'j; length{'xs}}; tc2m{bfalse; 'n; nil; nth{'xs; 'j}}; inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- ifthenelse{lt_bool{'k; length{'a :: 'xs}}; tc2m{bfalse; 'n; nil; nth{'a :: 'xs; 'k}}; inr{it}} in BTerm{0} + unit }

interactive effaM_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. tctP{'c}} } -->
   sequent { <H> >- all_list{'st; c. effaM{'c}} } -->
   sequent { <H> >- effaM{mk_bterm{'d; 'op; 'st}} }

(* A position of a named argument list, from the eff motive at that position. *)
interactive effam_at 'A :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- 'k < length{'xs} } -->
   sequent { <H> >- decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'k; length{'ys}}; tc2m{bfalse; 'n; nil; nth{'ys; 'k}}; inr{it}}; x. inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; nth{'xs; 'k}} in BTerm{0} + unit }

(* The eff code's band-guarded argument reads, from the eff motive. *)
interactive effam_b1 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 1}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; hd{'xs}} in BTerm{0} + unit }

interactive effam_b2 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 2}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; hd{tl{'xs}}} in BTerm{0} + unit }

interactive effam_b3a 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 3}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; hd{tl{'xs}}} in BTerm{0} + unit }

interactive effam_b3b 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 3}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; hd{tl{tl{'xs}}}} in BTerm{0} + unit }

(* The node case of the Tait induction. *)
interactive tctP_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. tctP{'c}} } -->
   sequent { <H> >- all_list{'st; c. pargM{'c}} } -->
   sequent { <H> >- all_list{'st; c. prestM{'c}} } -->
   sequent { <H> >- all_list{'st; c. effaM{'c}} } -->
   sequent { <H> >- tctP{mk_bterm{'d; 'op; 'st}} }

(* The induction: all four motives at once. *)
interactive tct_tait :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- tctP{'t} & prestM{'t} & pargM{'t} & effaM{'t} }

(* The runtime checker is total on closed terms. *)
interactive tct0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- tc2m{'m; 'n; 'dl; 'e} in BTerm{0} + unit }

