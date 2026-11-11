(*
 * O95 VIR L4, the MetaPRL arm, Q6a's owed lemma (declared 968ccd307; head 137's finding): L4's checker tc4m is
 * TOTAL on closed token instances (tc4m in BTerm{0} + unit), so a proposition about a tc4 RESULT is a type.
 * A PORT of virl4_tc2t (tc2m's totality), statement for statement: tc2m -> tc4m, ty_eq2 -> ty_eq4, no_cap -> no_cap4,
 * tc_arrow2 -> tc_arrow4; and tc4m's own cases: par (two binders at n, n+1, lfilt per side, dl_add) and the eff
 * body's newlock / acquire / release.  virl4_tc2t and virl4_typing are not edited.
 *)
extends Virl4_tc2t

open Basic_tactics

(* L4's type comparator, cap test and arrow destructor are total (virl2_semt's ty_eq2 / no_cap / tc_arrow2 lemmas, at L4). *)
interactive ty_eq4_aux :
   [wf] sequent { <H> >- 't1 in BTerm } -->
   sequent { <H> >- all t2: BTerm. ty_eq4{'t1; 't2} in bool }

interactive ty_eq4_wf {| intro [] |} :
   [wf] sequent { <H> >- 't1 in BTerm } -->
   [wf] sequent { <H> >- 't2 in BTerm } -->
   sequent { <H> >- ty_eq4{'t1; 't2} in bool }

interactive no_cap4_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- no_cap4{'t} in bool }

interactive tc_arrow4_wf :
   [wf] sequent { <H> >- 'tfun in BTerm } -->
   [wf] sequent { <H> >- 'targ in BTerm } -->
   sequent { <H> >- tc_arrow4{'tfun; 'targ} in BTerm + unit }

interactive tc_arrow40_wf {| intro [] |} :
   [wf] sequent { <H> >- 'tfun in BTerm{0} } -->
   [wf] sequent { <H> >- 'targ in BTerm } -->
   sequent { <H> >- tc_arrow4{'tfun; 'targ} in BTerm{0} + unit }

interactive dl_add_wf {| intro [] |} :
   [wf] sequent { <H> >- 'b in bool } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'l in list{int} } -->
   sequent { <H> >- dl_add{'b; 'k; 'l} in list{int} }

interactive hd5_nth_sq4 :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 5 <= length{'st} } -->
   sequent { <H> >- hd{tl{tl{tl{tl{'st}}}}} ~ nth{'st; 4} }

(* L4's new type constant (L2 had int / bool / unit / cap). *)
interactive ty_lock0_wf {| intro [] |} : sequent { <H> >- ty_lock in BTerm{0} }

interactive ty_lock_wf {| intro [] |} : sequent { <H> >- ty_lock in BTerm }

interactive lfilt_list {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'l in list{int} } -->
   sequent { <H> >- lfilt{'e; 'l} in list }

(* A Delta-name read, decided at its own type (int + unit), whatever decide encloses it. *)
interactive t4_cvar_case :
   [wf] sequent { <H> >- cvar_name{'a} in int + unit } -->
   sequent { <H>; k: int >- 'F['k] in BTerm{0} + unit } -->
   sequent { <H> >- decide{cvar_name{'a}; k. 'F['k]; x. inr{it}} in BTerm{0} + unit }

(* par's binder instantiation, cap name or typed atom, is a token. *)
interactive t4_tok_ite :
   [wf] sequent { <H> >- 'c in bool } -->
   sequent { <H> >- ifthenelse{'c; a_cvar{'n}; a_tvar{'t}} ~ tok2{ifthenelse{'c; inr{inl{'n}}; inl{'t}}} }

(* The motive: tc4m lands in BTerm{0} + unit on t with ALL its outer binders instantiated by tokens,
   for every mode, name counter and live-name list. *)
define unfold_t4P : t4P{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int =>
      all m: bool. all n: int. all dl: list{int}.
         tc4m{'m; 'n; 'dl; substl{'t; map{y. tok2{'y}; 'tau}}} in BTerm{0} + unit)

(* The checker on a token. *)
interactive t4_tok {| intro [] |} :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- tc4m{'m; 'n; 'dl; tok2{'y}} in BTerm{0} + unit }

(* A variable instantiates to a token. *)
interactive t4P_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- t4P{var{'l; 'r}} }

(* The motive, instantiated where the checker's recursive calls land. *)
interactive t4P_inst0 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- t4P{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} in int } -->
   sequent { <H> >- tc4m{'m; 'n; 'dl; substl{'c; map{y. tok2{'y}; 'tau}}} in BTerm{0} + unit }

interactive t4P_inst1 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- t4P{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 1 in int } -->
   sequent { <H> >- tc4m{'m; 'n; 'dl; subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y}}} in BTerm{0} + unit }

interactive t4P_inst2 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y1 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- t4P{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 2 in int } -->
   sequent { <H> >- tc4m{'m; 'n; 'dl; subst{subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y1}}; tok2{'y2}}} in BTerm{0} + unit }

(* The motive where par's continuation lands: two binders, each a cap name or a typed atom. *)
interactive t4P_inst2i :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'u1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'u2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- t4P{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 2 in int } -->
   sequent { <H> >- tc4m{'m; 'n +@ 2; 'dl; subst{subst{substl{'c; map{y. tok2{'y}; 'tau}};
      ifthenelse{ty_eq4{'u1; ty_cap}; a_cvar{'n}; a_tvar{'u1}}}; ifthenelse{ty_eq4{'u2; ty_cap}; a_cvar{'n +@ 1}; a_tvar{'u2}}}} in BTerm{0} + unit }

(* The checker's branches, each over abstract children. *)
interactive t4_ret_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- tc4m{bfalse; 'n; nil; 'a} in BTerm{0} + unit } -->
   sequent { <H> >- decide{cvar_name{'a};
      k. ifthenelse{band{beq_int{length{'dl}; 1}; beq_int{hd{'dl}; 'k}}; inl{ty_cap}; inr{it}};
      x. ifthenelse{beq_int{length{'dl}; 0}; tc4m{bfalse; 'n; nil; 'a}; inr{it}}} in BTerm{0} + unit }

interactive t4_let_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'e1 in BTerm } -->
   sequent { <H> >- tc4m{btrue; 'n +@ 1; lfilt{'e1; 'dl}; 'e1} in BTerm{0} + unit } -->
   sequent { <H> >- tc4m{btrue; 'n +@ 1; append{lfiltn{'e1; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}} in BTerm{0} + unit } -->
   sequent { <H> >- tc4m{btrue; 'n +@ 1; lfiltn{'e1; 'dl}; subst{'b; a_tvar{'ty}}} in BTerm{0} + unit } -->
   sequent { <H> >- decide{tc4m{btrue; 'n +@ 1; lfilt{'e1; 'dl}; 'e1}; t1.
      ifthenelse{ty_eq4{'t1; 'ty};
         ifthenelse{ty_eq4{'t1; ty_cap};
            tc4m{btrue; 'n +@ 1; append{lfiltn{'e1; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}};
            tc4m{btrue; 'n +@ 1; lfiltn{'e1; 'dl}; subst{'b; a_tvar{'ty}}}};
         inr{it}}; x. inr{it}} in BTerm{0} + unit }

interactive t4_par_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty1 in BTerm } -->
   [wf] sequent { <H> >- 'ty2 in BTerm } -->
   [wf] sequent { <H> >- 'e1 in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- tc4m{btrue; 'n +@ 2; lfilt{'e1; 'dl}; 'e1} in BTerm{0} + unit } -->
   sequent { <H> >- tc4m{btrue; 'n +@ 2; lfilt{'e2; 'dl}; 'e2} in BTerm{0} + unit } -->
   sequent { <H>; u1: BTerm{0}; u2: BTerm{0}; dl1: list{int} >- tc4m{btrue; 'n +@ 2; 'dl1; subst{subst{'b;
      ifthenelse{ty_eq4{'u1; ty_cap}; a_cvar{'n}; a_tvar{'u1}}}; ifthenelse{ty_eq4{'u2; ty_cap}; a_cvar{'n +@ 1}; a_tvar{'u2}}}} in BTerm{0} + unit } -->
   sequent { <H> >- ifthenelse{is_nil{lfilt{'e2; lfilt{'e1; 'dl}}};
         decide{tc4m{btrue; 'n +@ 2; lfilt{'e1; 'dl}; 'e1}; t1.
         decide{tc4m{btrue; 'n +@ 2; lfilt{'e2; 'dl}; 'e2}; t2.
            ifthenelse{band{ty_eq4{'t1; 'ty1}; ty_eq4{'t2; 'ty2}};
               tc4m{btrue; 'n +@ 2;
                  dl_add{ty_eq4{'t2; ty_cap}; 'n +@ 1; dl_add{ty_eq4{'t1; ty_cap}; 'n;
                     lfiltn{'e2; lfiltn{'e1; 'dl}}}};
                  subst{subst{'b;
                     ifthenelse{ty_eq4{'t1; ty_cap}; a_cvar{'n}; a_tvar{'t1}}};
                     ifthenelse{ty_eq4{'t2; ty_cap}; a_cvar{'n +@ 1}; a_tvar{'t2}}}};
               inr{it}};
         x. inr{it}}; x. inr{it}};
         inr{it}} in BTerm{0} + unit }

interactive t4_app_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tc4m{bfalse; 'n; nil; 'a1} in BTerm{0} + unit } -->
   sequent { <H> >- tc4m{bfalse; 'n; nil; 'a2} in BTerm{0} + unit } -->
   sequent { <H> >- ifthenelse{beq_int{length{'dl}; 0};
      decide{tc4m{bfalse; 'n; nil; 'a1}; tfun. decide{tc4m{bfalse; 'n; nil; 'a2}; targ.
         tc_arrow4{'tfun; 'targ}; x. inr{it}}; x. inr{it}}; inr{it}} in BTerm{0} + unit }

interactive t4_if_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tc4m{bfalse; 'n; nil; 'a} in BTerm{0} + unit } -->
   sequent { <H> >- tc4m{btrue; 'n; 'dl; 'e1} in BTerm{0} + unit } -->
   sequent { <H> >- tc4m{btrue; 'n; 'dl; 'e2} in BTerm{0} + unit } -->
   sequent { <H> >- decide{tc4m{bfalse; 'n; nil; 'a}; tb. decide{tc4m{btrue; 'n; 'dl; 'e1}; t1. decide{tc4m{btrue; 'n; 'dl; 'e2}; t2.
      ifthenelse{band{ty_eq4{'tb; ty_bool}; ty_eq4{'t1; 't2}}; inl{'t1}; inr{it}};
      x. inr{it}}; x. inr{it}}; x. inr{it}} in BTerm{0} + unit }

interactive t4_lam_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- tc4m{btrue; 'n; nil; subst{'b; a_tvar{'ty}}} in BTerm{0} + unit } -->
   sequent { <H> >- ifthenelse{no_cap4{'ty};
      decide{tc4m{btrue; 'n; nil; subst{'b; a_tvar{'ty}}}; t2.
         ifthenelse{no_cap4{'t2}; inl{ty_arrow{'ty; 't2}}; inr{it}}; x. inr{it}}; inr{it}} in BTerm{0} + unit }

interactive t4_fix_case :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   sequent { <H> >- tc4m{btrue; 'n; nil; subst{subst{'b; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}} in BTerm{0} + unit } -->
   sequent { <H> >- ifthenelse{band{no_cap4{'ty1}; no_cap4{'ty2}};
      decide{tc4m{btrue; 'n; nil; subst{subst{'b; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}}; t2.
         ifthenelse{ty_eq4{'t2; 'ty2}; inl{ty_arrow{'ty1; 'ty2}}; inr{it}}; x. inr{it}}; inr{it}} in BTerm{0} + unit }

(* The eff branch's two structural steps: the effect child's operator, and the argument list. *)
interactive t4_dest_case :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H>; o: Operator >- 'F['o] in BTerm{0} + unit } -->
   sequent { <H> >- dest_bterm{'t; l, r. inr{it}; d, o, st. 'F['o]} in BTerm{0} + unit }

interactive t4_argl_case :
   [wf] sequent { <H> >- 'A in BTerm } -->
   sequent { <H>; xs: list{BTerm}; w: Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit >- 'G['xs] in BTerm{0} + unit } -->
   sequent { <H> >- decide{Virl2_typing!argl{'A}; xs. 'G['xs]; x. inr{it}} in BTerm{0} + unit }

(* The eff branch's body, over an abstract operator and argument list.  Each argument call is a premise
   guarded EXACTLY by the code's own arity-and-type test; each continuation by the motive. *)
interactive t4_eff_body :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 1}; ty_eq4{'ty; ty_cap}}} >- tc4m{bfalse; 'n; nil; hd{'xs}} in BTerm{0} + unit } -->
   sequent { <H> >- tc4m{btrue; 'n +@ 1; append{'dl; 'n :: nil}; subst{'K; a_cvar{'n}}} in BTerm{0} + unit } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 2}; ty_eq4{'ty; ty_int}}} >- tc4m{bfalse; 'n; nil; hd{tl{'xs}}} in BTerm{0} + unit } -->
   sequent { <H> >- tc4m{btrue; 'n +@ 1; 'dl; subst{'K; a_tvar{ty_int}}} in BTerm{0} + unit } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 3}; ty_eq4{'ty; ty_cap}}} >- tc4m{bfalse; 'n; nil; hd{tl{'xs}}} in BTerm{0} + unit } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 3}; ty_eq4{'ty; ty_cap}}} >- tc4m{bfalse; 'n; nil; hd{tl{tl{'xs}}}} in BTerm{0} + unit } -->
   sequent { <H>; k: int >- tc4m{btrue; 'n +@ 1; append{lrem{'k; 'dl}; 'n :: nil}; subst{'K; a_cvar{'n}}} in BTerm{0} + unit } -->
   sequent { <H>; k: int >- tc4m{btrue; 'n +@ 1; lrem{'k; 'dl}; subst{'K; a_tvar{ty_unit}}} in BTerm{0} + unit } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 2}; ty_eq4{'ty; ty_lock}}} >- tc4m{bfalse; 'n; nil; hd{tl{'xs}}} in BTerm{0} + unit } -->
   sequent { <H>; k: int >- tc4m{btrue; 'n +@ 1; lrem{'k; 'dl}; subst{'K; a_tvar{ty_lock}}} in BTerm{0} + unit } -->
   sequent { <H>; v: "assert"{band{beq_int{length{'xs}; 2}; ty_eq4{'ty; ty_unit}}} >- tc4m{bfalse; 'n; nil; hd{'xs}} in BTerm{0} + unit } -->
   sequent { <H> >-
         ifthenelse{is_same_op{'o; newlock_op};
            ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq4{'ty; ty_lock}};
               decide{tc4m{bfalse; 'n; nil; hd{tl{'xs}}}; ti. ifthenelse{ty_eq4{'ti; ty_int};
               decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  tc4m{btrue; 'n +@ 1; lrem{'k; 'dl}; subst{'K; a_tvar{ty_lock}}}; inr{it}}; x. inr{it}};
               inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; acquire_op};
            ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq4{'ty; ty_cap}};
               decide{tc4m{bfalse; 'n; nil; hd{'xs}}; tl0. ifthenelse{ty_eq4{'tl0; ty_lock};
                  tc4m{btrue; 'n +@ 1; append{'dl; 'n :: nil}; subst{'K; a_cvar{'n}}}; inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; release_op};
            ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq4{'ty; ty_unit}};
               decide{tc4m{bfalse; 'n; nil; hd{'xs}}; tl0. ifthenelse{ty_eq4{'tl0; ty_lock};
                  decide{cvar_name{hd{tl{'xs}}}; k. ifthenelse{lmem{'k; 'dl};
                     tc4m{btrue; 'n +@ 1; lrem{'k; 'dl}; subst{'K; a_tvar{ty_unit}}}; inr{it}}; x. inr{it}};
                  inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; alloc_op};
            ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq4{'ty; ty_cap}};
               decide{tc4m{bfalse; 'n; nil; hd{'xs}}; targ0. ifthenelse{ty_eq4{'targ0; ty_int};
                  tc4m{btrue; 'n +@ 1; append{'dl; 'n :: nil}; subst{'K; a_cvar{'n}}}; inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; load_op};
            ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq4{'ty; ty_int}};
               decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  decide{tc4m{bfalse; 'n; nil; hd{tl{'xs}}}; tidx. ifthenelse{ty_eq4{'tidx; ty_int};
                     tc4m{btrue; 'n +@ 1; 'dl; subst{'K; a_tvar{ty_int}}}; inr{it}}; x. inr{it}};
                  inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; store_op};
            ifthenelse{band{beq_int{length{'xs}; 3}; ty_eq4{'ty; ty_cap}};
               decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  decide{tc4m{bfalse; 'n; nil; hd{tl{'xs}}}; tidx. decide{tc4m{bfalse; 'n; nil; hd{tl{tl{'xs}}}}; tval.
                     ifthenelse{band{ty_eq4{'tidx; ty_int}; ty_eq4{'tval; ty_int}};
                        tc4m{btrue; 'n +@ 1; append{lrem{'k; 'dl}; 'n :: nil}; subst{'K; a_cvar{'n}}}; inr{it}};
                     x. inr{it}}; x. inr{it}};
                  inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; free_op};
            ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq4{'ty; ty_unit}};
               decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  tc4m{btrue; 'n +@ 1; lrem{'k; 'dl}; subst{'K; a_tvar{ty_unit}}}; inr{it}}; x. inr{it}};
               inr{it}};
         inr{it}}}}}}}} in BTerm{0} + unit }

(* The prim branch checks the argument list and its tail by dest_bterm (L1's restP/argsP), so the
   motive also carries those two bodies, over tc4m in argument mode (bfalse, nil) for every counter. *)
define unfold_prest4M : prest4M{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int =>
      all p: Operator. all t1: BTerm{0}. all n: int.
         dest_bterm{substl{'t; map{y. tok2{'y}; 'tau}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc4m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} in BTerm{0} + unit)

define unfold_parg4M : parg4M{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int =>
      all p: Operator. all n: int.
         dest_bterm{substl{'t; map{y. tok2{'y}; 'tau}}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc4m{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc4m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} in BTerm{0} + unit)

(* The two bodies on a token (no token is a nil or cons node). *)
interactive prest4m_tok {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- dest_bterm{tok2{'y}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc4m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} in BTerm{0} + unit }

interactive parg4m_tok {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- dest_bterm{tok2{'y}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc4m{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc4m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} in BTerm{0} + unit }

interactive prest4M_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- prest4M{var{'l; 'r}} }

interactive parg4M_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- parg4M{var{'l; 'r}} }

interactive prest4M_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. t4P{'c}} } -->
   sequent { <H> >- prest4M{mk_bterm{'d; 'op; 'st}} }

interactive parg4M_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. t4P{'c}} } -->
   sequent { <H> >- all_list{'st; c. prest4M{'c}} } -->
   sequent { <H> >- parg4M{mk_bterm{'d; 'op; 'st}} }

(* The eff branch reads its argument list by argl, which is RECURSIVE, so the motive carries every position:
   the k-th argument, when it exists, is total under tc4m in argument mode. *)
define unfold_effa4M : effa4M{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int =>
      all n: int. all k: nat.
         decide{Virl2_typing!argl{substl{'t; map{y. tok2{'y}; 'tau}}}; xs.
            ifthenelse{lt_bool{'k; length{'xs}}; tc4m{bfalse; 'n; nil; nth{'xs; 'k}}; inr{it}}; x. inr{it}} in BTerm{0} + unit)

(* No token is an argument list. *)
interactive effa4m_tok {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- decide{Virl2_typing!argl{tok2{'y}}; xs.
            ifthenelse{lt_bool{'k; length{'xs}}; tc4m{bfalse; 'n; nil; nth{'xs; 'k}}; inr{it}}; x. inr{it}} in BTerm{0} + unit }

interactive effa4M_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- effa4M{var{'l; 'r}} }

(* One position past the head of an argument list. *)
interactive effa4m_cons :
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- tc4m{bfalse; 'n; nil; 'a} in BTerm{0} + unit } -->
   sequent { <H>; j: nat >- ifthenelse{lt_bool{'j; length{'xs}}; tc4m{bfalse; 'n; nil; nth{'xs; 'j}}; inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- ifthenelse{lt_bool{'k; length{'a :: 'xs}}; tc4m{bfalse; 'n; nil; nth{'a :: 'xs; 'k}}; inr{it}} in BTerm{0} + unit }

interactive effa4M_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. t4P{'c}} } -->
   sequent { <H> >- all_list{'st; c. effa4M{'c}} } -->
   sequent { <H> >- effa4M{mk_bterm{'d; 'op; 'st}} }

(* A position of a named argument list, from the eff motive at that position. *)
interactive effa4m_at 'A :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- 'k < length{'xs} } -->
   sequent { <H> >- decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'k; length{'ys}}; tc4m{bfalse; 'n; nil; nth{'ys; 'k}}; inr{it}}; x. inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- tc4m{bfalse; 'n; nil; nth{'xs; 'k}} in BTerm{0} + unit }

(* The eff code's band-guarded argument reads, from the eff motive. *)
interactive effa4m_b1 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 1}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc4m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- tc4m{bfalse; 'n; nil; hd{'xs}} in BTerm{0} + unit }

interactive effa4m_b2 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 2}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc4m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- tc4m{bfalse; 'n; nil; hd{tl{'xs}}} in BTerm{0} + unit }

interactive effa4m_b2h 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 2}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc4m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- tc4m{bfalse; 'n; nil; hd{'xs}} in BTerm{0} + unit }

interactive effa4m_b3a 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 3}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc4m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- tc4m{bfalse; 'n; nil; hd{tl{'xs}}} in BTerm{0} + unit }

interactive effa4m_b3b 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 3}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc4m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} in BTerm{0} + unit } -->
   sequent { <H> >- tc4m{bfalse; 'n; nil; hd{tl{tl{'xs}}}} in BTerm{0} + unit }

(* The node case of the Tait induction. *)
interactive t4P_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. t4P{'c}} } -->
   sequent { <H> >- all_list{'st; c. parg4M{'c}} } -->
   sequent { <H> >- all_list{'st; c. prest4M{'c}} } -->
   sequent { <H> >- all_list{'st; c. effa4M{'c}} } -->
   sequent { <H> >- t4P{mk_bterm{'d; 'op; 'st}} }

(* The induction: all four motives at once. *)
interactive t4_tait :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- t4P{'t} & prest4M{'t} & parg4M{'t} & effa4M{'t} }

(* The runtime checker is total on closed terms. *)
interactive t40_wf {| intro [] |} :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- tc4m{'m; 'n; 'dl; 'e} in BTerm{0} + unit }
