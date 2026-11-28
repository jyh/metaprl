(*
 * O95 OBJECT-COMPILER, the MetaPRL arm, stage S1b (head 196): fo2, function naming, the table fs, bstep and readback
 * (seat brief 2026-11-25-mojave-O95-iii-S1-design.md, head-196 addendum; forks S1-F0 (b), S1-F1 (a), S1b-F9 (a),
 * S1b-F10 (a)).  ALL STATEMENTS BELOW ARE WRITTEN BEFORE ANY PROOF.
 *
 * Why this part exists: S1a (virc1_sim, metaprl 8c7ae9b48) proves that anf : L2 -> L2 preserves -->2, and the
 * identity satisfies those theorems as well.  S1b supplies what makes the stage a compiler to a first-order IR:
 *   fo2{e}      the first-order acceptance test (C2 (a)); a bool fold, so a program outside it is REJECTED;
 *   fname{k}    a function NAME, a new atom operator (capv's shape, virl2_step.ml:26);
 *   nm{e}       = (fs, m): lifts the head let chain of lam/fix atoms to the table fs and names each function;
 *   bstep{fs}   B's step: l2step's definition with ONE case added, a call app{fname{k}; v} through fs (S1b-F10 (a),
 *               its own definition; the bstep := name . l2step . unname arm (b) is REJECTED, since it makes the
 *               naming lemma true by definition);
 *   unname{fs}  readback: fname{k} becomes the source's function value (S1-F1 (a)).
 * A fs entry is the source atom itself (lam or fix) with the earlier functions already named; a call to a fix
 * substitutes fname{k} for its self binder, as app_val (virl1_step.ml:17) substitutes the fix atom.
 *)
extends Virc1_sim

open Basic_tactics

(* The name operator: one child, an L1 numeral (the shape of capv). *)
declare l2_fname{'k}
define unfold_fname_op : fname_op <--> operator[(l2_fname{it}):op]
define unfold_fname : fname{'k} <--> mk_term{fname_op; venc{'k} :: nil}

define unfold_is_fname : is_fname{'t} <--> dest_bterm{'t; l, r. bfalse; d, op, st. is_same_op{'op; fname_op}}
define unfold_fidx : fidx{'t} <--> dest_bterm{'t; l, r. 0; d, op, st. list_ind{'st; 0; h, tl, r1. vdec{'h}}}
(* RESTATED head 198 (M-S1b-3), before any proof but fidx_mk's (re-proved): total, by list_ind (nmokk's shape), so B's step is
 * typed on every closed term; vdec{hd{nil}} is not.  Unchanged on a name node, which has one kid. *)

(* No lam/fix node anywhere; no fname node anywhere. *)
define unfold_nofun : nofun{'t} <-->
   fix{h. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      ifthenelse{bor{is_same_op{'op; lam_op}; is_same_op{'op; fix_op}}; bfalse;
         bnot{bexists_list{'st; x. bnot{'h 'x}}}}}}} 't

define unfold_nofn : nofn{'t} <-->
   fix{h. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      ifthenelse{is_same_op{'op; fname_op}; bfalse;
         bnot{bexists_list{'st; x. bnot{'h 'x}}}}}}} 't

define unfold_fnlt : fnlt{'k; 't} <-->
   fix{h. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      band{ifthenelse{is_same_op{'op; fname_op}; bnot{bexists_list{'st; x. bnot{band{ge_bool{vdec{'x}; 0}; lt_bool{vdec{'x}; 'k}}}}}; btrue};
           bnot{bexists_list{'st; x. bnot{'h 'x}}}}}}} 't
(* Every name node in t names a function in [0, k) (head 197, before any proof; fnok's shape, a fold).  RESTATED head 197
 * before any proof that uses it: the lower bound 0 (a negative index read nth{fs; -1}); ge_bool, not bnot{lt_bool}, which
 * reduceC folds into ge_bool before it reduces the comparison. *)

(* Names below n occur ONLY in app function position, and every app calls a name (C2 (a): no function value is
 * stored, returned or passed, and the function position of every call names a function). *)
define unfold_nmokk : nmokk{'n; 't} <-->
   fix{h. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      ifthenelse{is_same_op{'op; app_op};
         list_ind{'st; bfalse; f, rest, r1. band{is_fname{'f}; band{fnlt{'n; 'f}; list_ind{'rest; bfalse; a, rest2, r2. nofn{'a}}}}};
      ifthenelse{is_eop{'op}; bnot{bexists_list{'st; x. bnot{'h 'x}}};
         nofn{'t}}}}}} 't
(* RESTATED head 197 before any proof of name_step (FINDING M-S1b-2 (a)): the head-196 form recursed into every kid, so
 * it accepted a call buried in an atom (num_b0{app{fname{0}; lit0}}), which readback changes and aeval returns whole; the
 * naming lemma would then need readback to commute with aeval, interp, vdec, subst and bind on terms holding names.
 * Now a call's argument holds no name, an expression node (is_eop) recurses, and any other node (an atom, a type, an
 * operator, an argument list) holds no name at all; a name node is not eop, so it is rejected there.  The two forms
 * agree on grammatical L2, where no atom holds a call.  The call test reads its kids by list_ind (total) and bounds the
 * name by fnlt (no hd of a possibly empty list). *)

(* FINDING M-S1b-1 (head 196, before any proof of N1a): a name node's index is read from its kid by vdec, and a kid that
 * holds a variable changes its index under substitution, so readback does not commute with subst on such terms.
 * compile1 and bstep never make one (every name is the closed fname{k} substituted in), so the B invariant gains fnok:
 * every kid of a name node has no variable node (nvz; a fold, so no hd of a possibly empty list: RESTATED head 196). *)
define unfold_nvz : nvz{'t} <-->
   fix{h. lambda{t. dest_bterm{'t; l, r. bfalse; d, op, st. bnot{bexists_list{'st; x. bnot{'h 'x}}}}}} 't

define unfold_fnok : fnok{'t} <-->
   fix{h. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      band{ifthenelse{is_same_op{'op; fname_op}; bnot{bexists_list{'st; x. bnot{nvz{'x}}}}; btrue}; bnot{bexists_list{'st; x. bnot{'h 'x}}}}}}} 't

(* The head chain: let f <- ret v in rest, v a lam or fix atom, is lifted to fs as v, and fname{k} replaces f in rest. *)
define unfold_nmk : nmk{'k; 'e} <-->
   fix{f. lambda{k. lambda{e. dest_bterm{'e; l, r. (nil, 'e); d, op, st.
      ifthenelse{is_same_op{'op; let_op};
         dest_bterm{hd{tl{'st}}; l1, r1. (nil, 'e); d1, op1, st1.
            ifthenelse{is_same_op{'op1; ret_op};
               dest_bterm{hd{'st1}; l2, r2. (nil, 'e); d2, op2, st2.
                  ifthenelse{bor{is_same_op{'op2; lam_op}; is_same_op{'op2; fix_op}};
                     spread{('f ('k +@ 1)) subst{hd{tl{tl{'st}}}; fname{'k}}; fs, m. (hd{'st1} :: 'fs, 'm)};
                     (nil, 'e)}};
               (nil, 'e)}};
         (nil, 'e)}}}}} 'k 'e

define unfold_nm : nm{'e} <--> nmk{0; 'e}

(* Entry k: a lam whose body names only functions below k, or a fix whose body (self binder := fname{k}) names only
 * functions up to k; neither body holds a lam or fix. *)
define unfold_fo2ent : fo2ent{'k; 'a} <-->
   band{fnlt{'k; 'a}; dest_bterm{'a; l, r. bfalse; d, op, st.
      ifthenelse{is_same_op{'op; lam_op};
         band{nofun{hd{tl{'st}}}; band{nmokk{'k; hd{tl{'st}}}; fnok{hd{tl{'st}}}}};
      ifthenelse{is_same_op{'op; fix_op};
         band{nofun{hd{tl{tl{'st}}}}; band{nmokk{'k +@ 1; subst{hd{tl{tl{'st}}}; fname{'k}}};
            band{fnok{hd{tl{tl{'st}}}}; fnok{subst{hd{tl{tl{'st}}}; fname{'k}}}}}};
         bfalse}}}}
(* RESTATED head 197 before any proof of name_step (FINDING M-S1b-2 (b), pin tn3_fs): the stored body names only
 * functions BELOW k (fnlt), so a fix calls itself only through its self binder, and readback at fuel n >= k + 1 does
 * not depend on n; the bodies' name nodes are well formed (fnok, M-S1b-1), for a fix also after the self substitution
 * (the form the naming lemma substitutes into).  fnlt bounds the WHOLE entry (its type kids too, which readback also
 * maps), for a lam and a fix alike; it is the OUTER conjunct, so one band elimination reads it with no kid's wf
 * (head 197, before any proof that reads it). *)

define unfold_fo2fsk : fo2fsk{'k; 'fs} <-->
   fix{g. lambda{k. lambda{l. list_ind{'l; btrue; a, t, rr. band{fo2ent{'k; 'a}; ('g ('k +@ 1)) 't}}}}} 'k 'fs

define unfold_fo2fs : fo2fs{'fs} <--> fo2fsk{0; 'fs}

(* The invariant of a B term over fs: no function value, and names in range and only in call position. *)
define unfold_binv : binv{'fs; 't} <--> band{nofun{'t}; band{nmokk{length{'fs}; 't}; fnok{'t}}}

(* THE ACCEPTANCE TEST (C2 (a)). *)
define unfold_fo2 : fo2{'e} <--> band{nofn{'e}; spread{nm{'e}; fs, m. band{fo2fs{'fs}; binv{'fs; 'm}}}}

(* A call through the table. *)
define unfold_bapp : bapp{'fs; 'k; 'v} <-->
   ifthenelse{band{ge_bool{'k; 0}; lt_bool{'k; length{'fs}}};
      dest_bterm{nth{'fs; 'k}; l, r. inr{it}; d, op, st.
         ifthenelse{is_same_op{'op; lam_op}; inl{subst{hd{tl{'st}}; 'v}};
         ifthenelse{is_same_op{'op; fix_op}; inl{subst{subst{hd{tl{tl{'st}}}; fname{'k}}; 'v}};
            inr{it}}}};
      inr{it}}
(* RESTATED head 198 (M-S1b-3), before any proof that unfolds it but bapp0_wf's (re-proved under this form): a call whose
 * index is out of range is stuck (inr).  nth{fs; k} is not typed there, so without the guard B's step is typed only on
 * terms whose names are in range, and every lemma about it would carry nmokk; with it, bstep is total on closed terms
 * (bstep0_wf), as l2step is.  On a term binv accepts every name is in range, so the guard reads true and B is unchanged. *)

(* B's step: l2step (virl2_step.ml:69) verbatim, but for the app case's first test. *)
define unfold_bstep : bstep{'fs; 'c} <-->
   fix{s. lambda{c. spread{'c; e, sg. dest_bterm{'e; l, r. inr{it}; d, op, st.
      ifthenelse{is_same_op{'op; let_op};
         dest_bterm{hd{tl{'st}}; l1, r1. inr{it}; d1, op1, st1.
            ifthenelse{is_same_op{'op1; ret_op};
               decide{aeval2{hd{'st1}}; v. inl{(subst{hd{tl{tl{'st}}}; 'v}, 'sg)}; x. inr{it}};
               decide{'s (hd{tl{'st}}, 'sg); c1.
                  inl{(mk_term{let_op; hd{'st} :: fst{'c1} :: hd{tl{tl{'st}}} :: nil}, snd{'c1})}; x. inr{it}}}};
      ifthenelse{is_same_op{'op; app_op};
         ifthenelse{is_fname{hd{'st}};
            decide{aeval2{hd{tl{'st}}}; v. decide{bapp{'fs; fidx{hd{'st}}; 'v}; e1. inl{('e1, 'sg)}; x. inr{it}}; x. inr{it}};
            decide{aeval2{hd{'st}}; f. decide{aeval2{hd{tl{'st}}}; v.
               decide{app_val{'f; 'v}; e1. inl{('e1, 'sg)}; x. inr{it}}; x. inr{it}}; x. inr{it}}};
      ifthenelse{is_same_op{'op; if_op};
         decide{aeval2{hd{'st}}; v.
            ifthenelse{is_true{'v}; inl{(hd{tl{'st}}, 'sg)};
            ifthenelse{is_false{'v}; inl{(hd{tl{tl{'st}}}, 'sg)}; inr{it}}}; x. inr{it}};
      ifthenelse{is_same_op{'op; eff_op};
         dest_bterm{hd{tl{'st}}; l2, r2. inr{it}; d2, o, st2.
            decide{argev{hd{tl{tl{'st}}}}; vs.
               decide{effop{'o; 'vs; 'sg}; rs. inl{(subst{hd{tl{tl{tl{'st}}}}; fst{'rs}}, snd{'rs})}; x. inr{it}};
            x. inr{it}}};
      inr{it}}}}}}}}} 'c

define unfold_biter : biter{'fs; 'n; 'c} <-->
   ind{'n; inl{'c}; k, r. decide{'r; c1. ifthenelse{is_terminal{fst{'c1}}; inl{'c1}; bstep{'fs; 'c1}}; x. inr{it}}}

define unfold_brun : brun{'fs; 'n; 'c} <-->
   decide{biter{'fs; 'n; 'c}; c1. dest_bterm{fst{'c1}; l, r. inr{it}; d, op, st.
      ifthenelse{is_same_op{'op; ret_op}; aeval2{hd{'st}}; inr{it}}}; x. inr{it}}

(* Readback: fname{j} at depth d becomes the source function value, lifted by d binders.  n bounds the recursion
 * through the table; entry j names only functions below j (fo2fs), so n = length{fs} suffices. *)
define unfold_unnamek : unnamek{'n; 'fs; 't} <-->
   fix{u. lambda{n. lambda{t. dest_bterm{'t; l, r. 't; d, op, st.
      ifthenelse{is_same_op{'op; fname_op};
         ifthenelse{beq_int{'n; 0}; 't; bind{'d; ('u ('n -@ 1)) nth{'fs; vdec{hd{'st}}}}};
         mk_bterm{'d; 'op; map{x. ('u 'n) 'x; 'st}}}}}}} 'n 't
(* RESTATED head 196 before any proof that uses it: one fix over (n, t), anfk's shape (the nested-fix form could not
 * refold its one-unrolling equation).  The meaning is unchanged. *)

define unfold_unname : unname{'fs; 't} <--> unnamek{length{'fs}; 'fs; 't}

(************************************************************************
 * STATEMENTS (head 196, before any proof).
 *)

interactive fname_bt {| intro [] |} :
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- fname{'k} in BTerm{0} }

interactive fname_bt1 {| intro [] |} :
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- fname{'k} in BTerm }

(* A name is depth 0 (capv's l3_bdepth_capv, virl3_eq.ml:82; head 196, stated before any proof). *)
interactive fname_bd :
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- bdepth{fname{'k}} = 0 in int }

interactive_rw fname_bdepth {| reduce |} : ('k in nat) --> bdepth{fname{'k}} <--> 0

(************************************************************************
 * N0: the per-form equations (head 196, stated before any proof; anfd_*'s shape, virc1_anf.ml:111-167).  A fix is
 * unrolled once, at an address, inside each proof; no probe unrolls one by reduceC.
 *)
interactive_rw nofun_var {| reduce |} : ('l in nat) --> ('r in nat) --> nofun{var{'l; 'r}} <--> btrue
interactive_rw nofn_var {| reduce |} : ('l in nat) --> ('r in nat) --> nofn{var{'l; 'r}} <--> btrue
interactive_rw nmokk_var {| reduce |} : ('l in nat) --> ('r in nat) --> nmokk{'n; var{'l; 'r}} <--> btrue
interactive_rw is_fname_var {| reduce |} : ('l in nat) --> ('r in nat) --> is_fname{var{'l; 'r}} <--> bfalse
interactive_rw nmk_var {| reduce |} : ('l in nat) --> ('r in nat) --> nmk{'k; var{'l; 'r}} <--> (nil, var{'l; 'r})

interactive_rw nvz_var {| reduce |} : ('l in nat) --> ('r in nat) --> nvz{var{'l; 'r}} <--> bfalse
interactive_rw fnok_var {| reduce |} : ('l in nat) --> ('r in nat) --> fnok{var{'l; 'r}} <--> btrue

interactive_rw nvz_mk {| reduce |} :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   nvz{mk_bterm{'d; 'op; 'st}} <--> bnot{bexists_list{'st; x. bnot{nvz{'x}}}}

interactive_rw fnok_mk {| reduce |} :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   fnok{mk_bterm{'d; 'op; 'st}} <--> band{ifthenelse{is_same_op{'op; fname_op}; bnot{bexists_list{'st; x. bnot{nvz{'x}}}}; btrue}; bnot{bexists_list{'st; x. bnot{fnok{'x}}}}}

interactive_rw nofun_mk {| reduce |} :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   nofun{mk_bterm{'d; 'op; 'st}} <-->
   ifthenelse{bor{is_same_op{'op; lam_op}; is_same_op{'op; fix_op}}; bfalse; bnot{bexists_list{'st; x. bnot{nofun{'x}}}}}

interactive_rw nofn_mk {| reduce |} :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   nofn{mk_bterm{'d; 'op; 'st}} <--> ifthenelse{is_same_op{'op; fname_op}; bfalse; bnot{bexists_list{'st; x. bnot{nofn{'x}}}}}

interactive_rw nmokk_mk {| reduce |} :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   nmokk{'n; mk_bterm{'d; 'op; 'st}} <-->
   ifthenelse{is_same_op{'op; app_op};
      list_ind{'st; bfalse; f, rest, r1. band{is_fname{'f}; band{fnlt{'n; 'f}; list_ind{'rest; bfalse; a, rest2, r2. nofn{'a}}}}};
   ifthenelse{is_eop{'op}; bnot{bexists_list{'st; x. bnot{nmokk{'n; 'x}}}};
      nofn{mk_bterm{'d; 'op; 'st}}}}
(* RESTATED head 197 with nmokk (M-S1b-2 (a)), before any proof of the new form. *)

interactive_rw fnlt_var {| reduce |} : ('l in nat) --> ('r in nat) --> fnlt{'k; var{'l; 'r}} <--> btrue

interactive_rw fnlt_mk {| reduce |} :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   fnlt{'k; mk_bterm{'d; 'op; 'st}} <-->
   band{ifthenelse{is_same_op{'op; fname_op}; bnot{bexists_list{'st; x. bnot{band{ge_bool{vdec{'x}; 0}; lt_bool{vdec{'x}; 'k}}}}}; btrue}; bnot{bexists_list{'st; x. bnot{fnlt{'k; 'x}}}}}
(* head 197, stated before any proof (fnok_var / fnok_mk's shape). *)

interactive_rw is_fname_mk {| reduce |} :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   is_fname{mk_bterm{'d; 'op; 'st}} <--> is_same_op{'op; fname_op}

interactive_rw fidx_mk {| reduce |} :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   fidx{mk_bterm{'d; 'op; 'st}} <--> list_ind{'st; 0; h, tl, r1. vdec{'h}}
(* RESTATED head 198 with fidx (M-S1b-3). *)

(* nmk: the chain step (a let whose bound expression is ret of a lam or fix atom), and the stop cases.
 * The four cases with a boolean premise are NOT in the reduce resource: nmk_chain and nmk_let_retv share a redex, and
 * reduceC took the one whose premise is false (probe p4, head 196). They are applied by name. *)
interactive_rw nmk_chain :
   ('d in nat) --> ('d1 in nat) --> ('d2 in nat) --> ('op2 in Operator) --> ('k in nat) -->
   ('ty :: mk_bterm{'d1; ret_op; mk_bterm{'d2; 'op2; 'st2} :: nil} :: 'e2 :: nil in list{BTerm}) -->
   (compatible_shapes{'d; shape{let_op}; 'ty :: mk_bterm{'d1; ret_op; mk_bterm{'d2; 'op2; 'st2} :: nil} :: 'e2 :: nil}) -->
   (mk_bterm{'d2; 'op2; 'st2} :: nil in list{BTerm}) --> (compatible_shapes{'d1; shape{ret_op}; mk_bterm{'d2; 'op2; 'st2} :: nil}) -->
   ('st2 in list{BTerm}) --> (compatible_shapes{'d2; shape{'op2}; 'st2}) -->
   (bor{is_same_op{'op2; lam_op}; is_same_op{'op2; fix_op}} = btrue in bool) -->
   nmk{'k; mk_bterm{'d; let_op; 'ty :: mk_bterm{'d1; ret_op; mk_bterm{'d2; 'op2; 'st2} :: nil} :: 'e2 :: nil}} <-->
   spread{nmk{'k +@ 1; subst{'e2; fname{'k}}}; fs, m. (mk_bterm{'d2; 'op2; 'st2} :: 'fs, 'm)}

interactive_rw nmk_nolet :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   (is_same_op{'op; let_op} = bfalse in bool) -->
   nmk{'k; mk_bterm{'d; 'op; 'st}} <--> (nil, mk_bterm{'d; 'op; 'st})

(* A let whose bound expression is a node other than ret ends the chain. *)
interactive_rw nmk_let_nret :
   ('d in nat) --> ('d1 in nat) --> ('op1 in Operator) -->
   ('ty :: mk_bterm{'d1; 'op1; 'st1} :: 'e2 :: nil in list{BTerm}) --> (compatible_shapes{'d; shape{let_op}; 'ty :: mk_bterm{'d1; 'op1; 'st1} :: 'e2 :: nil}) -->
   ('st1 in list{BTerm}) --> (compatible_shapes{'d1; shape{'op1}; 'st1}) -->
   (is_same_op{'op1; ret_op} = bfalse in bool) -->
   nmk{'k; mk_bterm{'d; let_op; 'ty :: mk_bterm{'d1; 'op1; 'st1} :: 'e2 :: nil}} <-->
   (nil, mk_bterm{'d; let_op; 'ty :: mk_bterm{'d1; 'op1; 'st1} :: 'e2 :: nil})

(* A let of ret of an atom that is not a lam or fix ends the chain. *)
interactive_rw nmk_let_retv :
   ('d in nat) --> ('d1 in nat) --> ('d2 in nat) --> ('op2 in Operator) -->
   ('ty :: mk_bterm{'d1; ret_op; mk_bterm{'d2; 'op2; 'st2} :: nil} :: 'e2 :: nil in list{BTerm}) -->
   (compatible_shapes{'d; shape{let_op}; 'ty :: mk_bterm{'d1; ret_op; mk_bterm{'d2; 'op2; 'st2} :: nil} :: 'e2 :: nil}) -->
   (mk_bterm{'d2; 'op2; 'st2} :: nil in list{BTerm}) --> (compatible_shapes{'d1; shape{ret_op}; mk_bterm{'d2; 'op2; 'st2} :: nil}) -->
   ('st2 in list{BTerm}) --> (compatible_shapes{'d2; shape{'op2}; 'st2}) -->
   (bor{is_same_op{'op2; lam_op}; is_same_op{'op2; fix_op}} = bfalse in bool) -->
   nmk{'k; mk_bterm{'d; let_op; 'ty :: mk_bterm{'d1; ret_op; mk_bterm{'d2; 'op2; 'st2} :: nil} :: 'e2 :: nil}} <-->
   (nil, mk_bterm{'d; let_op; 'ty :: mk_bterm{'d1; ret_op; mk_bterm{'d2; 'op2; 'st2} :: nil} :: 'e2 :: nil})

(* vdec of the zero numeral at any depth (head 196, stated before any proof). *)
interactive_rw vdec_mkz {| reduce |} : ('d in nat) --> vdec{mk_bterm{'d; num_z_op; nil}} <--> 0

(* bstep at a closed node, one unrolling (head 196, stated before any proof; l2step_*_rw's shape, virc1_sim.ml:402-428).
 * Only the app case differs from l2step: a name in function position calls through the table. *)
interactive_rw bstep_let_rw :
   ('T in BTerm) --> ('b in BTerm) --> ('k in BTerm) --> (compatible_shapes{0; shape{let_op}; 'T :: 'b :: 'k :: nil}) -->
   bstep{'fs; (mk_bterm{0; let_op; 'T :: 'b :: 'k :: nil}, 's)} <-->
   dest_bterm{'b; l1, r1. inr{it}; d1, op1, st1.
      ifthenelse{is_same_op{'op1; ret_op};
         decide{aeval2{hd{'st1}}; v. inl{(subst{'k; 'v}, 's)}; x. inr{it}};
         decide{bstep{'fs; ('b, 's)}; c1. inl{(mk_term{let_op; 'T :: fst{'c1} :: 'k :: nil}, snd{'c1})}; x. inr{it}}}}

interactive_rw bstep_eff_rw :
   ('T in BTerm) --> ('O in BTerm) --> ('al in BTerm) --> ('k in BTerm) -->
   (compatible_shapes{0; shape{eff_op}; 'T :: 'O :: 'al :: 'k :: nil}) -->
   bstep{'fs; (mk_bterm{0; eff_op; 'T :: 'O :: 'al :: 'k :: nil}, 's)} <-->
   dest_bterm{'O; l2, r2. inr{it}; d2, o, st2.
      decide{argev{'al}; vs. decide{effop{'o; 'vs; 's}; rs. inl{(subst{'k; fst{'rs}}, snd{'rs})}; x. inr{it}}; x. inr{it}}}

interactive_rw bstep_app_rw :
   ('f in BTerm) --> ('v in BTerm) --> (compatible_shapes{0; shape{app_op}; 'f :: 'v :: nil}) -->
   bstep{'fs; (mk_bterm{0; app_op; 'f :: 'v :: nil}, 's)} <-->
   ifthenelse{is_fname{'f};
      decide{aeval2{'v}; vv. decide{bapp{'fs; fidx{'f}; 'vv}; e1. inl{('e1, 's)}; x. inr{it}}; x. inr{it}};
      decide{aeval2{'f}; fv. decide{aeval2{'v}; vv. decide{app_val{'fv; 'vv}; e1. inl{('e1, 's)}; x. inr{it}}; x. inr{it}}; x. inr{it}}}

interactive_rw bstep_if_rw :
   ('a in BTerm) --> ('b1 in BTerm) --> ('b2 in BTerm) --> (compatible_shapes{0; shape{if_op}; 'a :: 'b1 :: 'b2 :: nil}) -->
   bstep{'fs; (mk_bterm{0; if_op; 'a :: 'b1 :: 'b2 :: nil}, 's)} <-->
   decide{aeval2{'a}; v. ifthenelse{is_true{'v}; inl{('b1, 's)}; ifthenelse{is_false{'v}; inl{('b2, 's)}; inr{it}}}; x. inr{it}}

interactive_rw bstep_var : ('l in nat) --> ('r in nat) --> bstep{'fs; (var{'l; 'r}, 's)} <--> inr{it}

(* N0' readback equations and N1a (head 196, stated before any proof). *)
interactive_rw unnamek_var {| reduce |} : ('l in nat) --> ('r in nat) --> unnamek{'n; 'fs; var{'l; 'r}} <--> var{'l; 'r}

interactive_rw unnamek_mk {| reduce |} :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   unnamek{'n; 'fs; mk_bterm{'d; 'op; 'st}} <-->
   ifthenelse{is_same_op{'op; fname_op};
      ifthenelse{beq_int{'n; 0}; mk_bterm{'d; 'op; 'st}; bind{'d; unnamek{'n -@ 1; 'fs; nth{'fs; vdec{hd{'st}}}}}};
      mk_bterm{'d; 'op; map{x. unnamek{'n; 'fs; 'x}; 'st}}}

(* The predicates are booleans (head 196, stated before any proof). *)
(* The kids' folds use bexists_list (head 196 RESTATEMENT of nofun/nofn/nmokk/is_flat/all_flat): an induction motive
 * cannot carry a membership antecedent (in this logic a membership, an assert or a squiggle is a type only where it
 * holds), and bexists_list_wf2 (itt_list2.ml:1356) gives the fold's wf from an indexed premise, which a bterm_induction
 * step supplies.  band_fold_wf / band_fold_sq / nofn_sq / nofun_sq are withdrawn unproved. *)
interactive nvz_wf {| intro [] |} : [wf] sequent { <H> >- 't in BTerm } --> sequent { <H> >- nvz{'t} in bool }
interactive fnok_wf {| intro [] |} : [wf] sequent { <H> >- 't in BTerm } --> sequent { <H> >- fnok{'t} in bool }
interactive fnlt_wf {| intro [] |} : [wf] sequent { <H> >- 'k in int } --> [wf] sequent { <H> >- 't in BTerm } --> sequent { <H> >- fnlt{'k; 't} in bool }

(* The kids lemma for any boolean predicate (nofn_kids generalized; head 196, stated before any proof). *)
interactive bex_kids :
   [wf] sequent { <H> >- 'st in list } -->
   [wf] sequent { <H>; i: Index{'st} >- 'f[nth{'st; 'i}] in bool } -->
   sequent { <H> >- "assert"{bnot{bexists_list{'st; x. bnot{'f['x]}}}} } -->
   sequent { <H> >- all_list{'st; t. "assert"{'f['t]}} }

(* The converse, over BTerm kids (head 198, stated before any proof): a property of every kid is the kids' fold. *)
interactive bex_kids_intro :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H>; x: BTerm >- 'f['x] in bool } -->
   sequent { <H> >- all_list{'st; t. "assert"{'f['t]}} } -->
   sequent { <H> >- "assert"{bnot{bexists_list{'st; x. bnot{'f['x]}}}} }

interactive is_fname_wf {| intro [] |} : [wf] sequent { <H> >- 't in BTerm } --> sequent { <H> >- is_fname{'t} in bool }
(* head 197, stated before any proof: nmokk_wf's call clause reads is_fname of a kid. *)
interactive nofn_wf {| intro [] |} : [wf] sequent { <H> >- 't in BTerm } --> sequent { <H> >- nofn{'t} in bool }
interactive nofun_wf {| intro [] |} : [wf] sequent { <H> >- 't in BTerm } --> sequent { <H> >- nofun{'t} in bool }
interactive nmokk_wf {| intro [] |} : [wf] sequent { <H> >- 'n in int } --> [wf] sequent { <H> >- 't in BTerm } --> sequent { <H> >- nmokk{'n; 't} in bool }

(* The kids' nofn fold, read as a list property (head 196, stated before any proof). *)
interactive nofn_kids :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- "assert"{bnot{bexists_list{'st; x. bnot{nofn{'x}}}}} } -->
   sequent { <H> >- all_list{'st; t. "assert"{nofn{'t}}} }

(* virl2_sems.ml:69's bnot_sq, local to this module (head 196, stated before any proof). *)
interactive bnot_sq1 :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- "assert"{bnot{'b}} } -->
   sequent { <H> >- 'b ~ bfalse }

(* A term with no name reads back to itself. *)
interactive unnamek_nofn :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- nofn{'t} = btrue in bool } -->
   sequent { <H> >- unnamek{'n; 'fs; 't} ~ 't }

(* The same under r outer binders: N1a's var case, where subst{var{0; r}; v} = bind{r; v} (subst_var0).  Head 197,
 * stated before any proof.  NARROWED from BANK-196's general commutation unnamek{n; fs; bind{r; t}} ~
 * bind{r; unnamek{n; fs; t}}, whose name case needs vdec{bind{r; x}} ~ vdec{x} (a second induction): N1a uses it
 * only on a value with no name. *)
interactive unnamek_bindn_nofn :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nofn{'t}} } -->
   sequent { <H> >- unnamek{'n; 'fs; bind{'r; 't}} ~ bind{'r; 't} }

(* subst through d outer binders at a variable count (reduce_bindn_subst wants 'n +@ 1): N1a's name case, where the
 * readback bind{d; ...} of a name node meets the substitution.  Head 197, stated before any proof. *)
interactive_rw subst_bindn_num :
   ('d in nat) --> (1 <= 'd) -->
   subst{bind{'d; 'u}; 'v} <--> bind{'d -@ 1; 'u}

(* A kid is at least as deep as its node (from cs_nth; head 196, stated before any proof). *)
interactive cs_kid_ge 'sh :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'sh in list{nat} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; 'sh; 'st} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- 'd <= bdepth{nth{'st; 'i}} }
(* RESTATED head 196 before any proof: the index as two plain facts (an Index membership hypothesis has no elim). *)

(* A variable-free kid keeps its index under substitution (the fact M-S1b-1 needs). *)
interactive vdec_subst_nvz :
   [wf] sequent { <H> >- 'k in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- bdepth{'k} >= 1 } -->
   sequent { <H> >- "assert"{nvz{'k}} } -->
   sequent { <H> >- vdec{subst{'k; 'v}} ~ vdec{'k} }

(* N1a: readback commutes with substituting a closed value. *)
interactive unnamek_subst :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- bdepth{'t} >= 1 } -->
   sequent { <H> >- "assert"{fnok{'t}} } -->
   sequent { <H> >- "assert"{nofn{'v}} } -->
   sequent { <H> >- unnamek{'n; 'fs; subst{'t; 'v}} ~ subst{unnamek{'n; 'fs; 't}; 'v} }
(* RESTATED head 196 before any proof (M-S1b-1): the value has no name, so its readback is itself (unnamek_nofn), and
 * the term's name nodes are well formed (fnok).  MOVED head 197 below cs_kid_ge and vdec_subst_nvz, which its proof uses
 * (a rule cites only rules declared before it); the statement is unchanged. *)

(* vdec through outer binders, and a name read back under r binders (head 197, stated before any proof): N1b's var case. *)
interactive vdec_bindn :
   [wf] sequent { <H> >- 'r in nat } -->
   [wf] sequent { <H> >- 'u in BTerm } -->
   sequent { <H> >- vdec{bind{'r; 'u}} ~ vdec{'u} }
(* (the variable is 'u, not 'x: a toploop instance of bind{'r; 'x} displays and matches as B^x:r. x) *)

interactive unnamek_bindn_fname :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- unnamek{'n; 'fs; bind{'r; fname{'k}}} ~ bind{'r; unnamek{'n; 'fs; fname{'k}}} }

(* N1b: readback commutes with substituting a closed NAME (head 197, stated before any proof): the naming lemma's fix
 * case substitutes fname{k} for the self binder.  N1a's proof with the variable case read through unnamek_bindn_fname. *)
interactive unnamek_subst_fname :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- bdepth{'t} >= 1 } -->
   sequent { <H> >- "assert"{fnok{'t}} } -->
   sequent { <H> >- unnamek{'n; 'fs; subst{'t; fname{'k}}} ~ subst{unnamek{'n; 'fs; 't}; unnamek{'n; 'fs; fname{'k}}} }

(* fo2fsk on a list (head 196, stated before any proof). *)
interactive_rw fo2fsk_nil {| reduce |} : fo2fsk{'k; nil} <--> btrue
interactive_rw fo2fsk_cons {| reduce |} : fo2fsk{'k; 'a :: 'l} <--> band{fo2ent{'k; 'a}; fo2fsk{'k +@ 1; 'l}}

(* fo2ent and the table test are booleans, and entry j of a table that passes fo2fsk passes fo2ent at k + j (head 197,
 * stated before any proof): the naming lemma reads entry k's facts from fo2fs, and the list induction's motive needs the
 * two wf facts.  k in nat, since fname{k} is a name only there (fname_bt). *)
interactive fo2ent_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- fo2ent{'k; 'a} in bool }

interactive fo2fsk_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'fs in list{BTerm} } -->
   sequent { <H> >- fo2fsk{'k; 'fs} in bool }

interactive fo2fsk_nth :
   [wf] sequent { <H> >- 'fs in list{BTerm} } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'j in nat } -->
   sequent { <H> >- 'j < length{'fs} } -->
   sequent { <H> >- "assert"{fo2fsk{'k; 'fs}} } -->
   sequent { <H> >- "assert"{fo2ent{'k +@ 'j; nth{'fs; 'j}}} }

(* An entry that passes fo2ent names only functions below its index (head 197, stated before any proof). *)
interactive fo2ent_fnlt :
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- "assert"{fo2ent{'k; 'a}} } -->
   sequent { <H> >- "assert"{fnlt{'k; 'a}} }

(* Readback is stable in the fuel once the fuel reaches the bound of the names (head 197, stated before any proof): the
 * naming lemma reads a call's body back at fuel |fs| - 1 on one side and |fs| on the other.  Entry j names only
 * functions below j (fo2ent's fnlt, M-S1b-2 (b)), so fuel j + 1 reads name j back whole. *)
interactive unnamek_stable :
   [wf] sequent { <H> >- 'fs in list{BTerm} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- 'm <= length{'fs} } -->
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- 'm <= 'n } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{fnlt{'m; 't}} } -->
   sequent { <H> >- unnamek{'n; 'fs; 't} ~ unnamek{'m; 'fs; 't} }

(* VALUES HOLD NO NAME (head 198, stated before any proof): the naming lemma substitutes a step's value into a body and
 * reads the result back, so N1a needs nofn of the value.  A value is the atom itself (nofn by nmokk, which the premise
 * carries), or a result of interp (a numeral or a boolean), or of effop (a capability, a numeral, the unit).  The
 * squiggle forms are virc1_sim's anfk1 shapes (vencn_anfk1 / venc_anfk1 / vbool_anfk1); the decide forms are its vatom
 * shapes (interp_vatom / aeval_vatom / aeval2_vd / effop_vd), true on every inr. *)
interactive vencn_nofn :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- nofn{vencn{'n}} ~ btrue }

interactive venc_nofn :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- nofn{venc{'i}} ~ btrue }

interactive vbool_nofn :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- nofn{vbool{'b}} ~ btrue }

interactive_rw venc_nofn_rw : ('i in int) --> nofn{venc{'i}} <--> btrue
interactive_rw vbool_nofn_rw : ('b in bool) --> nofn{vbool{'b}} <--> btrue

interactive interp_nofn :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'v1 in BTerm } -->
   [wf] sequent { <H> >- 'v2 in BTerm } -->
   sequent { <H> >- "assert"{decide{interp{'p; 'v1; 'v2}; v. nofn{'v}; x. btrue}} }

interactive aeval_nofn :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nofn{'t}} } -->
   sequent { <H> >- "assert"{decide{aeval{'t}; v. nofn{'v}; x. btrue}} }

interactive aeval2_nofn :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nofn{'t}} } -->
   sequent { <H> >- "assert"{decide{aeval2{'t}; v. nofn{'v}; x. btrue}} }

interactive capv_nofn :
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- "assert"{nofn{capv{'p}}} }

interactive unit_nofn :
   sequent { <H> >- "assert"{nofn{a_unit}} }

interactive effop_nofn :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'vs in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{decide{effop{'o; 'vs; 's}; rs. nofn{fst{'rs}}; x. btrue}} }

(* NAME_STEP'S SUPPORT (head 198, stated before any proof).  The naming lemma's conclusion is an equality in
 * (BTerm{0} * Store) + unit, so both sides must be typed: readback of a term whose names are in range (unnamek_wf), and
 * B's step (bstep0_wf, total on closed terms by bapp's range guard, M-S1b-3).  nmokk bounds every name (nmokk_fnlt).  An atom
 * position that nmokk accepts is an expression node, which aeval2 rejects before and after readback (aeval2_eop), or
 * holds no name (aeval2_nmokk, aeval2_unname). *)
interactive nofn_fnlt :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nofn{'t}} } -->
   sequent { <H> >- "assert"{fnlt{'k; 't}} }

(* MOVED head 198 above nmokk_fnlt, whose proof cites it (a rule cites only earlier rules: probe p76); text unchanged. *)
interactive eop_not_fname :
   [wf] sequent { <H> >- 'op in Operator } -->
   sequent { <H> >- "assert"{is_eop{'op}} } -->
   sequent { <H> >- is_same_op{'op; fname_op} ~ bfalse }

interactive nmokk_fnlt :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nmokk{'k; 't}} } -->
   sequent { <H> >- "assert"{fnlt{'k; 't}} }

(* fnlt is monotone in its bound (head 199, stated before any proof): ns_app types a call's table entry, which fo2ent bounds
 * by its own index j, at fuel |fs| - 1 >= j, and unnamek_wf asks fnlt{|fs|; t}.  'k is a rule argument (premises only). *)
interactive fnlt_mono 'k :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'k2 in int } -->
   sequent { <H> >- 'k <= 'k2 } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{fnlt{'k; 't}} } -->
   sequent { <H> >- "assert"{fnlt{'k2; 't}} }

interactive unnamek_wf :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 't}} } -->
   sequent { <H> >- unnamek{'n; 'fs; 't} in BTerm{bdepth{'t}} }

(* app_val0_wf (virl1_tot3.ml:29) with the fix's self substitution generalized to any closed g (head 198, stated before any
 * proof): bapp substitutes fname{k}, not the entry itself, so bapp0_wf is this at g := fname{k}. *)
interactive appg0_wf :
   [wf] sequent { <H> >- 'f in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'g in BTerm{0} } -->
   sequent { <H> >- dest_bterm{'f; l, r. inr{it}; d, op, st.
      ifthenelse{is_same_op{'op; lam_op}; inl{subst{hd{tl{'st}}; 'v}};
      ifthenelse{is_same_op{'op; fix_op}; inl{subst{subst{hd{tl{tl{'st}}}; 'g}; 'v}};
      inr{it}}}} in BTerm{0} + unit }

interactive bapp0_wf :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- bapp{'fs; 'k; 'v} in BTerm{0} + unit }

interactive fidx_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- fidx{'t} in int }

(* l2step0_aux's shape (virl2_tot.ml:87), for bstep (head 198, stated before any proof). *)
interactive bstep0_aux :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bdepth{'t} = 0 in nat => all s: Store. bstep{'fs; ('t, 's)} in (BTerm{0} * Store) + unit }

interactive bstep0_wf :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- bstep{'fs; ('t, 's)} in (BTerm{0} * Store) + unit }
(* RESTATED head 198 with M-S1b-3 (bapp's range guard), before any proof: no nmokk premise; bapp0_wf no index bounds. *)

interactive aeval2_eop :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_eop{'op}} } -->
   sequent { <H> >- aeval2{mk_bterm{'d; 'op; 'st}} ~ inr{it} }

interactive aeval2_nmokk 'k :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- "assert"{nmokk{'k; 'a}} } -->
   sequent { <H> >- "assert"{decide{aeval2{'a}; v. nofn{'v}; x. btrue}} }

interactive aeval2_unname :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- "assert"{nmokk{length{'fs}; 'a}} } -->
   sequent { <H> >- aeval2{unnamek{'n; 'fs; 'a}} ~ aeval2{'a} }

(* NAME_STEP BY CASES (head 198, stated before any proof; S1a's anf_step decomposition, virc1_sim.ml:793-891).  nsf is the
 * naming lemma's conclusion; each case lemma is it at a fixed head, with binv of that head; ns_let_cong takes the bound
 * expression's own nsf as a premise (the induction's hypothesis).  Each case rewrites B's side into L2's by squiggles
 * (N1a, N1b and stability are squiggles), so the only typing it owes is L2's side: l2step0_wf on a readback, by unnamek_wf. *)
define unfold_nsf : nsf{'fs; 't; 's} <-->
   (l2step{(unname{'fs; 't}, 's)} = decide{bstep{'fs; ('t, 's)}; c. inl{(unname{'fs; fst{'c}}, snd{'c})}; x. inr{it}} in (BTerm{0} * Store) + unit)

interactive kids3 :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- length{'st} = 3 in int } -->
   sequent { <H> >- 'st ~ (hd{'st} :: hd{tl{'st}} :: hd{tl{tl{'st}}} :: nil) }

(* A node that is an expression but not a call passes binv's parts to its kids (a call's function kid is a name, which nmokk
 * accepts only in call position). *)
interactive binv_kids 'd 'op :
   [wf] sequent { <H> >- 'fs in list } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_eop{'op}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; app_op}}} } -->
   sequent { <H> >- "assert"{binv{'fs; mk_bterm{'d; 'op; 'st}}} } -->
   sequent { <H> >- all_list{'st; t. "assert"{binv{'fs; 't}}} }

(* bstep at a head that does not step (l2step_other's shape, virc1_sim.ml:835; head 198, stated before any proof). *)
interactive bstep_other :
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; let_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; app_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; if_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; eff_op}}} } -->
   sequent { <H> >- bstep{'fs; (mk_bterm{0; 'op; 'st}, 's)} ~ inr{it} }

(* ns_eff's atoms (head 198, stated before any proof): aeval2_eop / aeval2_unname's shapes for argev, and readback keeps the
 * head of a term nmokk accepts (the eff node's operator kid is read only by its head). *)
interactive argev_eop :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_eop{'op}} } -->
   sequent { <H> >- argev{mk_bterm{'d; 'op; 'st}} ~ inr{it} }

interactive argev_unname :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- "assert"{nmokk{length{'fs}; 'a}} } -->
   sequent { <H> >- argev{unnamek{'n; 'fs; 'a}} ~ argev{'a} }

interactive head_unname :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- "assert"{nmokk{length{'fs}; 'a}} } -->
   sequent { <H> >- dest_bterm{unnamek{'n; 'fs; 'a}; l, r. inr{it}; d, o, st. 'F['o]} ~ dest_bterm{'a; l, r. inr{it}; d, o, st. 'F['o]} }

interactive ns_ret :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{binv{'fs; mk_bterm{0; let_op; 'T :: mk_bterm{0; ret_op; 'a :: nil} :: 'k :: nil}}} } -->
   sequent { <H> >- nsf{'fs; mk_bterm{0; let_op; 'T :: mk_bterm{0; ret_op; 'a :: nil} :: 'k :: nil}; 's} }

interactive ns_app :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'f in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{binv{'fs; mk_bterm{0; app_op; 'f :: 'v :: nil}}} } -->
   sequent { <H> >- nsf{'fs; mk_bterm{0; app_op; 'f :: 'v :: nil}; 's} }

interactive ns_if :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b2 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{binv{'fs; mk_bterm{0; if_op; 'a :: 'b1 :: 'b2 :: nil}}} } -->
   sequent { <H> >- nsf{'fs; mk_bterm{0; if_op; 'a :: 'b1 :: 'b2 :: nil}; 's} }

interactive ns_eff :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'O in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{binv{'fs; mk_bterm{0; eff_op; 'T :: 'O :: 'al :: 'k :: nil}}} } -->
   sequent { <H> >- nsf{'fs; mk_bterm{0; eff_op; 'T :: 'O :: 'al :: 'k :: nil}; 's} }

interactive ns_let_cong :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'op1 in Operator } -->
   [wf] sequent { <H> >- 'st1 in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{'op1}; 'st1} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op1; ret_op}}} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{binv{'fs; mk_bterm{0; let_op; 'T :: mk_bterm{0; 'op1; 'st1} :: 'k :: nil}}} } -->
   sequent { <H> >- all ss: Store. nsf{'fs; mk_bterm{0; 'op1; 'st1}; 'ss} } -->
   sequent { <H> >- nsf{'fs; mk_bterm{0; let_op; 'T :: mk_bterm{0; 'op1; 'st1} :: 'k :: nil}; 's} }

interactive ns_other :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; let_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; app_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; if_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; eff_op}}} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{binv{'fs; mk_bterm{0; 'op; 'st}}} } -->
   sequent { <H> >- nsf{'fs; mk_bterm{0; 'op; 'st}; 's} }

(* THE NAMING STATEMENTS, MOVED head 198 below their support (a rule cites only rules declared above it); text unchanged.
 * nm_wf and chain_run MOVED head 201 below the chain's support (after name_run / fo2_inv); their texts are unchanged. *)

(* (N1) THE NAMING LEMMA: readback is a LOCKSTEP bisimulation of bstep{fs} and l2step. *)
interactive name_step :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- fo2fs{'fs} = btrue in bool } -->
   sequent { <H> >- binv{'fs; 't} = btrue in bool } -->
   sequent { <H> >- l2step{(unname{'fs; 't}, 's)} = decide{bstep{'fs; ('t, 's)}; c. inl{(unname{'fs; fst{'c}}, snd{'c})}; x. inr{it}} in (BTerm{0} * Store) + unit }

(* N2'S SUPPORT (head 199, stated before any proof).  B's step builds three kinds of term: subst{k; value} (a let of a ret,
 * an eff), a let around the bound's step (the congruence), and a call's body with its argument (subst{body; v} for a lam,
 * subst{subst{body; fname j}; v} for a fix).  binv is preserved by each when the value holds no name and no function and is
 * an atom (nofn, nofun, vatom: aeval2's and effop's results are all three); a table body enters at its own bound j or j + 1
 * (fo2ent), so nmokk must be monotone in its bound.  The substitution lemmas use N1a's motive (any depth >= 1).  The atom
 * condition is written as vatom's body (virc1_sim does not declare vatom in its interface; unfold_vatom bridges). *)
interactive nmokk_mono 'k :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'k2 in int } -->
   sequent { <H> >- 'k <= 'k2 } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nmokk{'k; 't}} } -->
   sequent { <H> >- "assert"{nmokk{'k2; 't}} }

interactive vencn_nofun :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- nofun{vencn{'n}} ~ btrue }

interactive venc_nofun :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- nofun{venc{'i}} ~ btrue }

interactive vbool_nofun :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- nofun{vbool{'b}} ~ btrue }

interactive_rw venc_nofun_rw : ('i in int) --> nofun{venc{'i}} <--> btrue
interactive_rw vbool_nofun_rw : ('b in bool) --> nofun{vbool{'b}} <--> btrue

interactive capv_nofun :
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- "assert"{nofun{capv{'p}}} }

interactive unit_nofun :
   sequent { <H> >- "assert"{nofun{a_unit}} }

interactive interp_nofun :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'v1 in BTerm } -->
   [wf] sequent { <H> >- 'v2 in BTerm } -->
   sequent { <H> >- "assert"{decide{interp{'p; 'v1; 'v2}; v. nofun{'v}; x. btrue}} }

interactive aeval_nofun :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nofun{'t}} } -->
   sequent { <H> >- "assert"{decide{aeval{'t}; v. nofun{'v}; x. btrue}} }

interactive aeval2_nofun :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nofun{'t}} } -->
   sequent { <H> >- "assert"{decide{aeval2{'t}; v. nofun{'v}; x. btrue}} }

interactive effop_nofun :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'vs in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{decide{effop{'o; 'vs; 's}; rs. nofun{fst{'rs}}; x. btrue}} }

(* n outer binders change no operator, so the op-reading predicates survive bind{r; t} (head 199, stated before any
 * proof): the substitution lemmas' variable case is subst{var0; v} = bind{r; v} (subst_var0), N1a's shape
 * (unnamek_bindn_nofn).  A substituted value is closed, nofn and an atom, so fnok and nmokk of bind{r; v} follow from
 * nofn (nofn_fnok; nmokk at an atom's head is nofn): no fnok/fnlt/nmokk transport is owed. *)
interactive nofn_bindn :
   [wf] sequent { <H> >- 'r in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nofn{'t}} } -->
   sequent { <H> >- "assert"{nofn{bind{'r; 't}}} }

interactive nofun_bindn :
   [wf] sequent { <H> >- 'r in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nofun{'t}} } -->
   sequent { <H> >- "assert"{nofun{bind{'r; 't}}} }

interactive nofn_fnok :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nofn{'t}} } -->
   sequent { <H> >- "assert"{fnok{'t}} }

interactive nofun_subst :
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- bdepth{'t} >= 1 } -->
   sequent { <H> >- "assert"{nofun{'t}} } -->
   sequent { <H> >- "assert"{nofun{'v}} } -->
   sequent { <H> >- "assert"{nofun{subst{'t; 'v}}} }

(* A name's kid holds no variable (nvz), so substitution keeps it so: fnok_subst's name case. *)
interactive nvz_subst :
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- bdepth{'t} >= 1 } -->
   sequent { <H> >- "assert"{nvz{'t}} } -->
   sequent { <H> >- "assert"{nvz{subst{'t; 'v}}} }

interactive fnok_subst :
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- bdepth{'t} >= 1 } -->
   sequent { <H> >- "assert"{fnok{'t}} } -->
   sequent { <H> >- "assert"{nofn{'v}} } -->
   sequent { <H> >- "assert"{fnok{subst{'t; 'v}}} }

interactive nofn_subst :
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- bdepth{'t} >= 1 } -->
   sequent { <H> >- "assert"{nofn{'t}} } -->
   sequent { <H> >- "assert"{nofn{'v}} } -->
   sequent { <H> >- "assert"{nofn{subst{'t; 'v}}} }

(* A name's kid holds no variable (fnok), so its index is unchanged (vdec_subst_nvz); the value holds no name. *)
interactive fnlt_subst :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- bdepth{'t} >= 1 } -->
   sequent { <H> >- "assert"{fnlt{'k; 't}} } -->
   sequent { <H> >- "assert"{fnok{'t}} } -->
   sequent { <H> >- "assert"{nofn{'v}} } -->
   sequent { <H> >- "assert"{fnlt{'k; subst{'t; 'v}}} }

(* Substituting a closed value keeps a name a name (subst_mk_num keeps the head): nmokk_subst's call case (head 200,
 * stated before any proof). *)
interactive is_fname_subst :
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- bdepth{'t} >= 1 } -->
   sequent { <H> >- "assert"{is_fname{'t}} } -->
   sequent { <H> >- "assert"{is_fname{subst{'t; 'v}}} }

(* r binders over a nofn atom: an atom's head is no expression op, so not app_op, and nmokk there is nofn (nofn_bindn):
 * nmokk_subst's variable case, subst{var0; v} = bind{r; v} (head 200, stated before any proof). *)
interactive nmokk_bindn_atom :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'r in nat } -->
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- "assert"{dest_bterm{'v; l, r. btrue; d, op, st. bnot{is_eop{'op}}}} } -->
   sequent { <H> >- "assert"{nofn{'v}} } -->
   sequent { <H> >- "assert"{nmokk{'n; bind{'r; 'v}}} }

(* fnok keeps a name's kid a numeral, so substitution cannot change a name's index (fnlt). *)
interactive nmokk_subst :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- bdepth{'t} >= 1 } -->
   sequent { <H> >- "assert"{nmokk{'n; 't}} } -->
   sequent { <H> >- "assert"{fnok{'t}} } -->
   sequent { <H> >- "assert"{nofn{'v}} } -->
   sequent { <H> >- "assert"{dest_bterm{'v; l, r. btrue; d, op, st. bnot{is_eop{'op}}}} } -->
   sequent { <H> >- "assert"{nmokk{'n; subst{'t; 'v}}} }

interactive binv_subst :
   [wf] sequent { <H> >- 'fs in list } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- bdepth{'t} >= 1 } -->
   sequent { <H> >- "assert"{binv{'fs; 't}} } -->
   sequent { <H> >- "assert"{nofn{'v}} } -->
   sequent { <H> >- "assert"{nofun{'v}} } -->
   sequent { <H> >- "assert"{dest_bterm{'v; l, r. btrue; d, op, st. bnot{is_eop{'op}}}} } -->
   sequent { <H> >- "assert"{binv{'fs; subst{'t; 'v}}} }

(* binv_kids' converse at an expression node that is not a call. *)
interactive binv_node :
   [wf] sequent { <H> >- 'fs in list } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_eop{'op}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; app_op}}} } -->
   sequent { <H> >- all_list{'st; t. "assert"{binv{'fs; 't}}} } -->
   sequent { <H> >- "assert"{binv{'fs; mk_bterm{'d; 'op; 'st}}} }

(* A name holds no function value (its one kid is a numeral): bapp_binv's fix leaf substitutes fname{j} (nofun_subst's value
 * premise; head 200, stated before any proof). *)
interactive fname_nofun :
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- "assert"{nofun{fname{'k}}} }

(* bs_app's call leaf (head 200, stated before any proof): a call through the table returns a body that keeps binv.  The
 * entry passes fo2ent (fo2fsk_nth), which gives its body's nofun / nmokk{j} (lam) or nmokk{j + 1} of the name-substituted
 * body (fix) / fnok; nmokk_mono lifts the bound to |fs|; binv_subst substitutes the closed nofn, nofun atom argument. *)
interactive bapp_binv 'j 'v :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- "assert"{nofn{'v}} } -->
   sequent { <H> >- "assert"{nofun{'v}} } -->
   sequent { <H> >- "assert"{dest_bterm{'v; l, r. btrue; d, op, st. bnot{is_eop{'op}}}} } -->
   sequent { <H> >- bapp{'fs; 'j; 'v} = inl{'e} in BTerm{0} + unit } -->
   sequent { <H> >- "assert"{binv{'fs; 'e}} }

(* (N2) binv_step by cases (head 200, stated before any proof): nsf / ns_*'s twins for the invariant.  bsf reads binv off
 * the step's result; binv_step takes its typing conjuncts from bstep0_wf.  Same premises as ns_*, so name_step's dispatch
 * (gen_name.py) proves binv_step from them. *)
define unfold_bsf : bsf{'fs; 't; 's} <-->
   decide{bstep{'fs; ('t, 's)}; c. (binv{'fs; fst{'c}} = btrue in bool); x. "true"}

interactive bs_ret :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{binv{'fs; mk_bterm{0; let_op; 'T :: mk_bterm{0; ret_op; 'a :: nil} :: 'k :: nil}}} } -->
   sequent { <H> >- bsf{'fs; mk_bterm{0; let_op; 'T :: mk_bterm{0; ret_op; 'a :: nil} :: 'k :: nil}; 's} }

interactive bs_app :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'f in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{binv{'fs; mk_bterm{0; app_op; 'f :: 'v :: nil}}} } -->
   sequent { <H> >- bsf{'fs; mk_bterm{0; app_op; 'f :: 'v :: nil}; 's} }

interactive bs_if :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b2 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{binv{'fs; mk_bterm{0; if_op; 'a :: 'b1 :: 'b2 :: nil}}} } -->
   sequent { <H> >- bsf{'fs; mk_bterm{0; if_op; 'a :: 'b1 :: 'b2 :: nil}; 's} }

interactive bs_eff :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'O in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{binv{'fs; mk_bterm{0; eff_op; 'T :: 'O :: 'al :: 'k :: nil}}} } -->
   sequent { <H> >- bsf{'fs; mk_bterm{0; eff_op; 'T :: 'O :: 'al :: 'k :: nil}; 's} }

interactive bs_let_cong :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'op1 in Operator } -->
   [wf] sequent { <H> >- 'st1 in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{'op1}; 'st1} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op1; ret_op}}} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{binv{'fs; mk_bterm{0; let_op; 'T :: mk_bterm{0; 'op1; 'st1} :: 'k :: nil}}} } -->
   sequent { <H> >- all ss: Store. bsf{'fs; mk_bterm{0; 'op1; 'st1}; 'ss} } -->
   sequent { <H> >- bsf{'fs; mk_bterm{0; let_op; 'T :: mk_bterm{0; 'op1; 'st1} :: 'k :: nil}; 's} }

interactive bs_other :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; let_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; app_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; if_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; eff_op}}} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{binv{'fs; mk_bterm{0; 'op; 'st}}} } -->
   sequent { <H> >- bsf{'fs; mk_bterm{0; 'op; 'st}; 's} }

(* (N2) bstep preserves the invariant. *)
interactive binv_step :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- fo2fs{'fs} = btrue in bool } -->
   sequent { <H> >- binv{'fs; 't} = btrue in bool } -->
   sequent { <H> >- decide{bstep{'fs; ('t, 's)}; c. "and"{(fst{'c} in BTerm{0}); "and"{(snd{'c} in Store); (binv{'fs; fst{'c}} = btrue in bool)}}; x. "true"} }

(* (N3) readback keeps terminality. *)
interactive name_terminal :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- binv{'fs; 't} = btrue in bool } -->
   sequent { <H> >- is_terminal{unname{'fs; 't}} = is_terminal{'t} in bool }

(* N4'S SUPPORT (head 201, stated before any proof): biter's one-step unfolding (l2iter_succ1's twin), its typing
 * (l2iter0_wf's twin, by bstep0_wf), and the invariant it keeps (binv_step iterated).  name_iter's induction reads
 * biter_inv at m to call name_step and name_terminal on the m-th configuration; name_run reads it at the returned atom. *)
interactive_rw biter_succ1 :
   ('n in nat) -->
   biter{'fs; 'n +@ 1; 'c} <--> decide{biter{'fs; 'n; 'c}; c1. ifthenelse{is_terminal{fst{'c1}}; inl{'c1}; bstep{'fs; 'c1}}; x. inr{it}}

interactive biter0_wf :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- biter{'fs; 'n; 'c} in (BTerm{0} * Store) + unit }

interactive biter_inv :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- fo2fs{'fs} = btrue in bool } -->
   sequent { <H> >- binv{'fs; 't} = btrue in bool } -->
   sequent { <H> >- decide{biter{'fs; 'n; ('t, 's)}; c. "and"{(fst{'c} in BTerm{0}); "and"{(snd{'c} in Store); (binv{'fs; fst{'c}} = btrue in bool)}}; x. "true"} }

(* The readback of a closed binv term is closed (head 201, stated before any proof): unnamek_wf at the fuel |fs|, its fnlt
 * premise from binv's nmokk conjunct by nmokk_fnlt.  name_iter's base and its terminal case type their readback with it. *)
interactive unname0_wf :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- fo2fs{'fs} = btrue in bool } -->
   sequent { <H> >- binv{'fs; 't} = btrue in bool } -->
   sequent { <H> >- unname{'fs; 't} in BTerm{0} }

(* The returned value reads back to itself (head 201, stated before any proof): rv (virc1_sim's value reader, l2run's and
 * brun's body; declared in virc1_sim's interface for this) of a closed binv term's readback is rv of the term.  A name node
 * is no binv term; a ret's kid keeps binv (binv_kids), so its readback has the same aeval2 (aeval2_unname).  name_run
 * rewrites the L2 side's value by it and types it by rv0_wf. *)
interactive name_retval :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- binv{'fs; 't} = btrue in bool } -->
   sequent { <H> >- fo2fs{'fs} = btrue in bool } -->
   sequent { <H> >- rv{unname{'fs; 't}} ~ rv{'t} }

(* (N4) THE NAMED RUN: n steps of B and of L2 from the readback agree, configuration by configuration, and so
 * do the returned values (a returned atom holds no name, by binv). *)
interactive name_iter :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- fo2fs{'fs} = btrue in bool } -->
   sequent { <H> >- binv{'fs; 't} = btrue in bool } -->
   sequent { <H> >- l2iter{'n; (unname{'fs; 't}, 's)} = decide{biter{'fs; 'n; ('t, 's)}; c. inl{(unname{'fs; fst{'c}}, snd{'c})}; x. inr{it}} in (BTerm{0} * Store) + unit }

interactive name_run :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- fo2fs{'fs} = btrue in bool } -->
   sequent { <H> >- binv{'fs; 't} = btrue in bool } -->
   sequent { <H> >- l2run{'n; (unname{'fs; 't}, 's)} = brun{'fs; 'n; ('t, 's)} in BTerm{0} + unit }

(* THE CHAIN'S SUPPORT (head 201, stated before any proof; design: s1b/STEP-PLAN.md head 201).  Chain terms hold lam/fix
 * atoms, so binv fails on them and name_step does not apply: a chain step is L2's let-ret rule and N1b.  nmk recurses on
 * subst{body; fname{k}}, not on a subterm, so its typing goes by the LET SPINE (the lets along the body kid), which a name
 * substitution keeps.  nmk_split is nmk's one unrolling read as a case split, for nmk0_wf and chain_k alike. *)
define unfold_spine : spine{'t} <-->
   fix{g. lambda{t. dest_bterm{'t; l, r. 0; d, op, st. ifthenelse{is_same_op{'op; let_op}; 1 +@ ('g hd{tl{tl{'st}}}); 0}}}} 't

interactive spine_wf :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- spine{'t} in nat }

(* spine_let and spine_subst_fname RESTATED head 201 before any proof: squiggles (the proof unrolls the left side once and
 * unfolds the right, unnamek_mk's shape; the uses rewrite by them). *)
interactive spine_let :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   [wf] sequent { <H> >- 'r in BTerm{1} } -->
   sequent { <H> >- spine{mk_bterm{0; let_op; 'T :: 'b :: 'r :: nil}} ~ 1 +@ spine{'r} }

interactive spine_subst_fname :
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'j in nat } -->
   sequent { <H> >- bdepth{'t} >= 1 } -->
   sequent { <H> >- spine{subst{'t; fname{'j}}} ~ spine{'t} }

interactive_rw nmk_unfold :
   nmk{'k; 'e} <-->
   dest_bterm{'e; l, r. (nil, 'e); d, op, st.
      ifthenelse{is_same_op{'op; let_op};
         dest_bterm{hd{tl{'st}}; l1, r1. (nil, 'e); d1, op1, st1.
            ifthenelse{is_same_op{'op1; ret_op};
               dest_bterm{hd{'st1}; l2, r2. (nil, 'e); d2, op2, st2.
                  ifthenelse{bor{is_same_op{'op2; lam_op}; is_same_op{'op2; fix_op}};
                     spread{nmk{'k +@ 1; subst{hd{tl{tl{'st}}}; fname{'k}}}; fs, m. (hd{'st1} :: 'fs, 'm)};
                     (nil, 'e)}};
               (nil, 'e)}};
         (nil, 'e)}}

(* nmk_split WITHDRAWN head 201 before any proof (probes p194-p197): its conclusion put squiggles under "or" and "exst", and in
 * this ITT ('t ~ 's) Type holds only when 't ~ 's does (itt_squiggle squiggleType), so neither the or-introduction nor the
 * exst-introduction is well formed.  nmk0_wf and chain_k do the three-level case split (let, ret, lam/fix) inline instead,
 * from one generator (s1b/gen_iter.py). *)
interactive nmk0_wf :
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   sequent { <H> >- nmk{'k; 'x} in list{BTerm{0}} * BTerm{0} }

(* nm's output is a table of closed atoms and a closed main (MOVED head 201 from above nsf; text unchanged). *)
interactive nm_wf :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- spread{nm{'e}; fs, m. "and"{('fs in list{BTerm{0}}); ('m in BTerm{0})}} }

(* A closed term whose head is lam or fix evaluates to itself.  RESTATED head 201 before any proof (probes p186-p187): on a
 * node with untyped kids reduceC's eta step (subterms_lemma) owes the kids in list{BTerm}; on a closed TERM, bterm_cases
 * supplies them, and the head test reads the operator only, so chain_k proves it of a readback with no kid typing. *)
interactive aeval2_fun :
   [wf] sequent { <H> >- 'w in BTerm{0} } -->
   sequent { <H> >- "assert"{dest_bterm{'w; l, r. bfalse; d, op, st. bor{is_same_op{'op; lam_op}; is_same_op{'op; fix_op}}}} } -->
   sequent { <H> >- aeval2{'w} ~ inl{'w} }

(* A closed name reads back to its table entry, one fuel lower. *)
interactive unnamek_fname :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- 'n >= 1 } -->
   sequent { <H> >- unnamek{'n; 'fs; fname{'k}} ~ unnamek{'n -@ 1; 'fs; nth{'fs; 'k}} }

(* The first step, then the rest (l2iter_succ1 steps at the end). *)
interactive l2iter_shift :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- is_terminal{fst{'c}} = bfalse in bool } -->
   sequent { <H> >- l2step{'c} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2iter{'n +@ 1; 'c} = l2iter{'n; 'c1} in (BTerm{0} * Store) + unit }

(* THE LIFTED NAME (head 202, stated before any proof): fnok_subst_fname / fnlt_subst_fname's variable case is
 * subst{var0; fname{j}} = bind{r; fname{j}} (subst_var0), a name node whose one kid is the lifted numeral bind{r; venc{j}}.
 * A numeral holds no variable (vencn_nvz / venc_nvz: vencn_nofn's shapes), binders keep that (nvz_bindn: nofn_bindn's
 * shape, the variable case a contradiction), so the lifted name is fnok, and below k when j is (vdec_bindn, vdec_venc_sq). *)
interactive vencn_nvz :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- nvz{vencn{'n}} ~ btrue }

interactive venc_nvz :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- nvz{venc{'i}} ~ btrue }

interactive nvz_bindn :
   [wf] sequent { <H> >- 'r in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nvz{'t}} } -->
   sequent { <H> >- "assert"{nvz{bind{'r; 't}}} }

interactive fnok_bindn_fname :
   [wf] sequent { <H> >- 'r in nat } -->
   [wf] sequent { <H> >- 'j in nat } -->
   sequent { <H> >- "assert"{fnok{bind{'r; fname{'j}}}} }

interactive fnlt_bindn_fname :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'r in nat } -->
   [wf] sequent { <H> >- 'j in nat } -->
   sequent { <H> >- 'j < 'k } -->
   sequent { <H> >- "assert"{fnlt{'k; bind{'r; fname{'j}}}} }

(* A name substituted for the bound variable keeps the name nodes well formed and, if it is below k, below k. *)
interactive fnok_subst_fname :
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'j in nat } -->
   sequent { <H> >- bdepth{'t} >= 1 } -->
   sequent { <H> >- "assert"{fnok{'t}} } -->
   sequent { <H> >- "assert"{fnok{subst{'t; fname{'j}}}} }

interactive fnlt_subst_fname :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'j in nat } -->
   sequent { <H> >- 'j < 'k } -->
   sequent { <H> >- bdepth{'t} >= 1 } -->
   sequent { <H> >- "assert"{fnlt{'k; 't}} } -->
   sequent { <H> >- "assert"{fnok{'t}} } -->
   sequent { <H> >- "assert"{fnlt{'k; subst{'t; fname{'j}}}} }

(* chain_k's step, factored (head 202, stated before any proof; an internal choice, taken on a branch): the let node's kid
 * facts, and one let-ret step of a lam/fix atom read back.  L2 binds the atom's readback (aeval2_fun) and the source
 * substitutes the name; the two agree because the name reads back to the table entry |pre|, which is the atom
 * (unnamek_subst_fname, unnamek_fname, nth_of_append, unnamek_stable at fo2fsk_nth's bound). *)
interactive chain_kids :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'r in BTerm{1} } -->
   sequent { <H> >- "assert"{fnok{mk_bterm{0; let_op; 'T :: mk_bterm{0; ret_op; 'v :: nil} :: 'r :: nil}}} } -->
   sequent { <H> >- "assert"{fnlt{'k; mk_bterm{0; let_op; 'T :: mk_bterm{0; ret_op; 'v :: nil} :: 'r :: nil}}} } -->
   sequent { <H> >- "assert"{band{fnok{'r}; band{fnlt{'k; 'T}; band{fnlt{'k; 'v}; fnlt{'k; 'r}}}}} }

interactive chain_step 'gs :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- fo2fs{'fs} = btrue in bool } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'pre in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'gs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'sv in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{'op}; 'sv} } -->
   [wf] sequent { <H> >- mk_bterm{0; 'op; 'sv} in BTerm{0} } -->
   [wf] sequent { <H> >- 'r in BTerm{1} } -->
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- "assert"{bor{is_same_op{'op; lam_op}; is_same_op{'op; fix_op}}} } -->
   sequent { <H> >- 'fs = append{'pre; mk_bterm{0; 'op; 'sv} :: 'gs} in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fnok{'r}} } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 'T}} } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; mk_bterm{0; 'op; 'sv}}} } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 'r}} } -->
   sequent { <H> >- l2iter{'n +@ 1; (unname{'fs; mk_bterm{0; let_op; 'T :: mk_bterm{0; ret_op; mk_bterm{0; 'op; 'sv} :: nil} :: 'r :: nil}}, 's)}
      = l2iter{'n; (unname{'fs; subst{'r; fname{length{'pre}}}}, 's)} in (BTerm{0} * Store) + unit }

(* chain_k's leaf (head 202, stated before any proof): x is no chain head, so no step is taken and x is main. *)
interactive chain_nil :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- fo2fs{'fs} = btrue in bool } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'p in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} } -->
   sequent { <H> >- nmk{length{'p}; 'y} ~ (nil, 'y) } -->
   sequent { <H> >- spread{nmk{length{'p}; 'y}; gs, mm. (('fs = append{'p; 'gs} in list{BTerm{0}}) => ("assert"{fnok{'y}} =>
      ("assert"{fnlt{length{'fs}; 'y}} => (l2iter{length{'gs}; (unname{'fs; 'y}, 's)} = inl{(unname{'fs; 'mm}, 's)} in (BTerm{0} * Store) + unit))))} }

(* THE CHAIN, generalized over the stage: from x at stage |pre| (its names below |fs|, well formed), L2 runs |gs| steps from
 * x's readback to main's, where nmk{|pre|; x} = (gs, m) and the table is pre followed by gs. *)
interactive chain_k :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- fo2fs{'fs} = btrue in bool } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'pre in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   sequent { <H> >- "assert"{fnok{'x}} } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 'x}} } -->
   sequent { <H> >- spread{nmk{length{'pre}; 'x}; gs, m. ('fs = append{'pre; 'gs} in list{BTerm{0}}) =>
      (l2iter{length{'gs}; (unname{'fs; 'x}, 's)} = inl{(unname{'fs; 'm}, 's)} in (BTerm{0} * Store) + unit)} }

(* fo2 yields the invariants that N1-N4 assume. *)
interactive fo2_inv :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- fo2{'e} = btrue in bool } -->
   sequent { <H> >- spread{nm{'e}; fs, m. "and"{(fo2fs{'fs} = btrue in bool); (binv{'fs; 'm} = btrue in bool)}} }

(* (C) THE CHAIN: the source runs through its head chain in |fs| steps to the readback of main, store unchanged (MOVED head 201
 * from above nsf, below its support; text unchanged). *)
interactive chain_run :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- fo2{'e} = btrue in bool } -->
   sequent { <H> >- spread{nm{'e}; fs, m. l2iter{length{'fs}; ('e, 's)} = inl{(unname{'fs; 'm}, 's)} in (BTerm{0} * Store) + unit} }

(************************************************************************
 * TEST PINS (head 196, stated before any proof): a recursive function called once is ACCEPTED and its named
 * run returns the source's value; a program that returns a function is REJECTED.
 *)
define unfold_tn1 : tn1 <-->
   e_let{ty_arrow{ty_int; ty_int}; e_ret{a_fix{ty_int; ty_int; f, x. e_if{a_true; e_ret{'x}; e_app{'f; 'x}}}};
      g. e_let{ty_int; e_app{'g; lit1}; y. e_ret{'y}}}

define unfold_tn2 : tn2 <--> e_let{ty_arrow{ty_int; ty_int}; e_ret{a_lam{ty_int; x. e_ret{'x}}}; f. e_ret{'f}}

(* FINDING M-S1b-2 (b) (head 197, before any proof of name_step): a fix entry whose body names ITSELF directly (not
 * through its self binder) passes fo2ent's fix clause (names <= k after the self substitution), and then name_step is
 * FALSE: with fs = fs3 and t = app{fname{0}; lit0}, l2step on the readback gives app{fname{0}; lit0} (the inner name is
 * read back at fuel 0, so it stays a name) while bstep's readback gives app{E; lit0}.  The pin below must be REJECTED. *)
define unfold_fs3 : fs3 <--> (a_fix{ty_int; ty_int; f, x. e_app{fname{0}; 'x}} :: nil)

interactive tn1_fo2 : sequent { <H> >- fo2{tn1} = btrue in bool }
interactive tn3_fs : sequent { <H> >- fo2fs{fs3} = bfalse in bool }
interactive tn2_fo2 : sequent { <H> >- fo2{tn2} = bfalse in bool }
interactive tn1_src : sequent { <H> >- l2run{5; (tn1, st0)} = inl{lit1} in BTerm{0} + unit }
interactive tn1_b : sequent { <H> >- spread{nm{tn1}; fs, m. brun{'fs; 5; ('m, st0)}} = inl{lit1} in BTerm{0} + unit }

(************************************************************************
 * S1b part 2 (head 196, S1b-F8 (c)): compile1, flatness, and THEOREM S1. STATED BEFORE ANY PROOF.
 * Under (c), B keeps let-of-if (S2 compiles it to a join label), and flatness is anf's normal form: no let or eff in
 * a let's bound position.  The identity fails is_flat (cx: let x <- (let y <- ...) is not flat).
 *)
define unfold_compile1 : compile1{'e} <--> spread{nm{'e}; fs, m. (map{a. anfk{1; 'a}; 'fs}, anfk{0; 'm})}

define unfold_is_flat : is_flat{'t} <-->
   fix{h. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      band{ifthenelse{is_same_op{'op; let_op};
              dest_bterm{hd{tl{'st}}; l1, r1. btrue; d1, op1, st1.
                 bnot{bor{is_same_op{'op1; let_op}; is_same_op{'op1; eff_op}}}};
              btrue};
           bnot{bexists_list{'st; x. bnot{'h 'x}}}}}}} 't

define unfold_all_flat : all_flat{'fs} <--> bnot{bexists_list{'fs; x. bnot{is_flat{'x}}}}

(* FINDING M-S1b-4 (head 202, before any proof of (F)): flat_anf and flat_out as first stated are FALSE.  anfk's sort-1 arm
 * (atoms and types) maps every op but lam and fix through unchanged, so a let node at sort 1 keeps a let or eff in its bound
 * position: t = let(T; let(T1; b1; r1); r) gives is_flat{anfk{1; t}} = bfalse, and at sort 0 a let whose type kid T holds
 * such a node gives the same through anfk{1; T}; fo2 says nothing about lets at sort 1.  RESTATED before any proof: (F)
 * holds of well-sorted terms.  sok{k; t} follows anfk's own sort routing: at sort 1 a let node is refused, lam and fix send
 * their body to sort 0 and their types to sort 1, any other node sends its kids to sort 1; at sort 0 (any k but 1) each node
 * sends its kids to the sorts anfk gives them.  Theorem S1 does not use (F), so nothing proved changes. *)
define unfold_sok : sok{'k; 't} <-->
   fix{h. lambda{k. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
   ifthenelse{beq_int{'k; 1};
      ifthenelse{is_same_op{'op; let_op}; bfalse;
      ifthenelse{is_same_op{'op; lam_op}; band{('h 1) hd{'st}; ('h 0) hd{tl{'st}}};
      ifthenelse{is_same_op{'op; fix_op}; band{('h 1) hd{'st}; band{('h 1) hd{tl{'st}}; ('h 0) hd{tl{tl{'st}}}}};
         bnot{bexists_list{'st; x. bnot{('h 1) 'x}}}}}};
   ifthenelse{is_same_op{'op; let_op}; band{('h 1) hd{'st}; band{('h 0) hd{tl{'st}}; ('h 0) hd{tl{tl{'st}}}}};
   ifthenelse{is_same_op{'op; eff_op}; band{('h 1) hd{'st}; band{('h 1) hd{tl{'st}}; band{('h 1) hd{tl{tl{'st}}}; ('h 0) hd{tl{tl{tl{'st}}}}}}};
   ifthenelse{is_same_op{'op; if_op}; band{('h 1) hd{'st}; band{('h 0) hd{tl{'st}}; ('h 0) hd{tl{tl{'st}}}}};
   ifthenelse{is_same_op{'op; ret_op}; ('h 1) hd{'st};
   ifthenelse{is_same_op{'op; app_op}; band{('h 1) hd{'st}; ('h 1) hd{tl{'st}}};
   ifthenelse{is_same_op{'op; lam_op}; band{('h 1) hd{'st}; ('h 0) hd{tl{'st}}};
   ifthenelse{is_same_op{'op; fix_op}; band{('h 1) hd{'st}; band{('h 1) hd{tl{'st}}; ('h 0) hd{tl{tl{'st}}}}};
      bnot{bexists_list{'st; x. bnot{('h 1) 'x}}}}}}}}}}}}}}} 'k 't

(* (F)'s plumbing (head 202, stated before any proof): the folds on a variable and on a node, and their typing.  The _mk forms
 * are nofn_mk's shape; the wf rules go by the shape of each op (anf_wf's leaves), since the folds read kids by hd. *)
interactive_rw is_flat_var {| reduce |} : ('l in nat) --> ('r in nat) --> is_flat{var{'l; 'r}} <--> btrue
interactive_rw is_flat_mk {| reduce |} :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   is_flat{mk_bterm{'d; 'op; 'st}} <-->
   band{ifthenelse{is_same_op{'op; let_op};
           dest_bterm{hd{tl{'st}}; l1, r1. btrue; d1, op1, st1. bnot{bor{is_same_op{'op1; let_op}; is_same_op{'op1; eff_op}}}};
           btrue};
        bnot{bexists_list{'st; x. bnot{is_flat{'x}}}}}
interactive is_flat_wf {| intro [] |} : [wf] sequent { <H> >- 't in BTerm } --> sequent { <H> >- is_flat{'t} in bool }
interactive_rw sok_var {| reduce |} : ('l in nat) --> ('r in nat) --> sok{'k; var{'l; 'r}} <--> btrue
interactive_rw sok_mk {| reduce |} :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   sok{'k; mk_bterm{'d; 'op; 'st}} <-->
   ifthenelse{beq_int{'k; 1};
      ifthenelse{is_same_op{'op; let_op}; bfalse;
      ifthenelse{is_same_op{'op; lam_op}; band{sok{1; hd{'st}}; sok{0; hd{tl{'st}}}};
      ifthenelse{is_same_op{'op; fix_op}; band{sok{1; hd{'st}}; band{sok{1; hd{tl{'st}}}; sok{0; hd{tl{tl{'st}}}}}};
         bnot{bexists_list{'st; x. bnot{sok{1; 'x}}}}}}};
   ifthenelse{is_same_op{'op; let_op}; band{sok{1; hd{'st}}; band{sok{0; hd{tl{'st}}}; sok{0; hd{tl{tl{'st}}}}}};
   ifthenelse{is_same_op{'op; eff_op}; band{sok{1; hd{'st}}; band{sok{1; hd{tl{'st}}}; band{sok{1; hd{tl{tl{'st}}}}; sok{0; hd{tl{tl{tl{'st}}}}}}}};
   ifthenelse{is_same_op{'op; if_op}; band{sok{1; hd{'st}}; band{sok{0; hd{tl{'st}}}; sok{0; hd{tl{tl{'st}}}}}};
   ifthenelse{is_same_op{'op; ret_op}; sok{1; hd{'st}};
   ifthenelse{is_same_op{'op; app_op}; band{sok{1; hd{'st}}; sok{1; hd{tl{'st}}}};
   ifthenelse{is_same_op{'op; lam_op}; band{sok{1; hd{'st}}; sok{0; hd{tl{'st}}}};
   ifthenelse{is_same_op{'op; fix_op}; band{sok{1; hd{'st}}; band{sok{1; hd{tl{'st}}}; sok{0; hd{tl{tl{'st}}}}}};
      bnot{bexists_list{'st; x. bnot{sok{1; 'x}}}}}}}}}}}}
interactive sok_wf {| intro [] |} : [wf] sequent { <H> >- 'k in int } --> [wf] sequent { <H> >- 't in BTerm } --> sequent { <H> >- sok{'k; 't} in bool }

(* A boolean fold over a mapped list is the fold of the composite (sok_wk's all-kids arm; stated before sok_wk, which uses it). *)
interactive bex_map_eq :
   [wf] sequent { <H> >- 'l in list{BTerm} } -->
   [wf] sequent { <H>; x: BTerm >- 'f['x] in BTerm } -->
   [wf] sequent { <H>; x: BTerm >- 'P['x] in bool } -->
   sequent { <H> >- all_list{'l; x. 'P['f['x]] = 'P['x] in bool} } -->
   sequent { <H> >- bexists_list{map{x. 'f['x]; 'l}; y. 'P['y]} = bexists_list{'l; y. 'P['y]} in bool }

(* The same fold when 'f is typed only on the list's own kids (head 204, RESTATED before any proof): sok_subst_fname's
 * all-kids arm maps subst{x; fname{j}}, a BTerm only at depth >= 1, so bex_map_eq's x: BTerm >- f[x] in BTerm cannot be
 * met; the mapped list's typing stands in for it.  The first form (a squiggle premise, bex_map_sq, 1b8d38cae) had no
 * induction motive: a squiggle is a type only when it holds, so it cannot sit in an antecedent.  Proved per index. *)
interactive bex_map_eqk :
   [wf] sequent { <H> >- 'l in list{BTerm} } -->
   [wf] sequent { <H> >- map{x. 'f['x]; 'l} in list{BTerm} } -->
   [wf] sequent { <H>; x: BTerm >- 'P['x] in bool } -->
   sequent { <H> >- all_list{'l; x. 'P['f['x]] = 'P['x] in bool} } -->
   sequent { <H> >- bexists_list{map{x. 'f['x]; 'l}; y. 'P['y]} = bexists_list{'l; y. 'P['y]} in bool }

(* flat_anf's helpers (head 203, stated before any proof): sok is blind to wk (the weakening of the rotations keeps every op and
 * every kid's position), and is_flat's let-check on a kid is bnot{rotk{kid}}, which anfk0_rotk discharges. *)
interactive sok_wk :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- sok{'k; wk{'d; 't}} = sok{'k; 't} in bool }

interactive flat_ck_rotk :
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- dest_bterm{'x; l1, r1. btrue; d1, op1, st1. bnot{bor{is_same_op{'op1; let_op}; is_same_op{'op1; eff_op}}}} ~ bnot{rotk{'x}} }

(* A node is flat when its let-check holds and every kid is flat (flat_anf's leaves, so the induction never unfolds
 * is_flat). *)
interactive flat_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H>; "assert"{is_same_op{'op; let_op}} >- "assert"{bnot{rotk{hd{tl{'st}}}}} } -->
   sequent { <H> >- all_list{'st; x. "assert"{is_flat{'x}}} } -->
   sequent { <H> >- is_flat{mk_bterm{'d; 'op; 'st}} = btrue in bool }

(* flat_anf's let case, with its mu-IH a premise (stated before any proof): a let at the expression sort is flat after anf.
 * The two rotations hand the rotated term to the IH (rot_*_wf types it, rot_*_mu2 bounds it, and its sok follows from the
 * kids' through sok_wk); every other bound keeps the let (anfk_let_def), whose let-check anfk0_rotk discharges. *)
interactive flat_rot_let 'm :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (((1 +@ mu{'a}) +@ (2 *@ mu{'b})) +@ mu{'c}))) +@ mu{'e2} <= 'm +@ 1 } -->
   sequent { <H> >- sok{1; 'ty} = btrue in bool } -->
   sequent { <H> >- sok{1; 'a} = btrue in bool } -->
   sequent { <H> >- sok{0; 'b} = btrue in bool } -->
   sequent { <H> >- sok{0; 'c} = btrue in bool } -->
   sequent { <H> >- sok{0; 'e2} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (sok{'j; 't} = btrue in bool => is_flat{anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- is_flat{anfk{0; mk_bterm{'d; let_op; 'a :: 'b :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'c :: wk{'d; 'e2} :: nil} :: nil}}} = btrue in bool }

interactive flat_rot_eff 'm :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd in int } -->
   sequent { <H> >- bdepth{'e} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (1 +@ (mu{'a} +@ (mu{'b} +@ (mu{'c} +@ (mu{'e} +@ 0))))))) +@ mu{'e2} <= 'm +@ 1 } -->
   sequent { <H> >- sok{1; 'ty} = btrue in bool } -->
   sequent { <H> >- sok{1; 'a} = btrue in bool } -->
   sequent { <H> >- sok{1; 'b} = btrue in bool } -->
   sequent { <H> >- sok{1; 'c} = btrue in bool } -->
   sequent { <H> >- sok{0; 'e} = btrue in bool } -->
   sequent { <H> >- sok{0; 'e2} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (sok{'j; 't} = btrue in bool => is_flat{anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- is_flat{anfk{0; mk_bterm{'d; eff_op; 'a :: 'b :: 'c :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'e :: wk{'d; 'e2} :: nil} :: nil}}} = btrue in bool }

interactive flat_let 'm :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   [wf] sequent { <H> >- 'j in int } -->
   sequent { <H> >- compatible_shapes{'d; shape{let_op}; 'ty :: 'x :: 'e2 :: nil} } -->
   sequent { <H> >- mu{mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}} <= 'm +@ 1 } -->
   sequent { <H> >- "assert"{bnot{beq_int{'j; 1}}} } -->
   sequent { <H> >- sok{'j; mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (sok{'j; 't} = btrue in bool => is_flat{anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- is_flat{anfk{'j; mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}}} = btrue in bool }

(* B configurations read back to L2 configurations. *)
define unfold_bmap : bmap{'fs; 'p} <--> decide{'p; c. inl{(unname{'fs; fst{'c}}, snd{'c})}; x. inr{it}}

(* The S1 relation R (S1-F1 (a)): same flattening of the readback, EQUAL stores, and the B invariant. *)
define unfold_rs1 : rs1{'fs; 'c; 'd} <--> "and"{relc{'c; (unname{'fs; fst{'d}}, snd{'d})}; (binv{'fs; fst{'d}} = btrue in bool)}

(* (F) anf's output is flat, at every sort, for a well-sorted input (RESTATED head 202, M-S1b-4). *)
interactive flat_anf :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- sok{'k; 't} = btrue in bool } -->
   sequent { <H> >- is_flat{anfk{'k; 't}} = btrue in bool }

(* flat_out's support (head 203, stated before any proof): the naming pass keeps every sort.  A name node is well-sorted at
 * every sort (its one kid is a numeral, read at sort 1 from any sort: sok_venc is stated there); a name substituted for the bound variable keeps sok (the
 * variable's position keeps its sort, and sok{k; var} is btrue as sok{k; fname{j}} is); so along the head chain the lifted
 * atoms are well-sorted at sort 1 and the body stays well-sorted at sort 0 (chain_k's frame). *)
interactive sok_vencn :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- sok{1; vencn{'n}} ~ btrue }

interactive sok_venc :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- sok{1; venc{'i}} ~ btrue }

interactive sok_fname :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   sequent { <H> >- sok{'k; fname{'j}} ~ btrue }

(* sok is blind to outer binders (bind{n; .} keeps every op and kid position): sok_subst_fname's variable case is the
 * lifted name bind{r; fname{j}} (head 203, stated before any proof). *)
interactive sok_bindn :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- sok{'k; bind{'n; 't}} = sok{'k; 't} in bool }

interactive sok_subst_fname :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'j in nat } -->
   sequent { <H> >- bdepth{'t} >= 1 } -->
   sequent { <H> >- sok{'k; subst{'t; fname{'j}}} = sok{'k; 't} in bool }

interactive sok_inv :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- sok{0; 'e} = btrue in bool } -->
   sequent { <H> >- spread{nm{'e}; fs, m. "and"{all_list{'fs; x. "assert"{sok{1; 'x}}}; (sok{0; 'm} = btrue in bool)}} }

interactive flat_out :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- fo2{'e} = btrue in bool } -->
   sequent { <H> >- sok{0; 'e} = btrue in bool } -->
   sequent { <H> >- spread{compile1{'e}; fs, m. "and"{(is_flat{'m} = btrue in bool); (all_flat{'fs} = btrue in bool)}} }

(* N5's support (head 204, stated before any proof; design: s1b/STEP-PLAN.md head 204).  Readback looks a name up by vdec of
 * its kid, and vdec reads only the num ops along a numeral's spine, which anfk at sort 1 keeps (it keeps every node's op at
 * sort 1); and anfk maps a name node's kids at sort 1 whatever the sort (a name is no let, eff, if, ret, app, lam or fix). *)
(* virl2_sem.ml:3236's vdec_mk, local to this module (Virl2_sem is not an ancestor; head 204, stated before any proof). *)
interactive_rw vdec_mkn :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   vdec{mk_bterm{'d; 'op; 'st}} <-->
      ifthenelse{is_same_op{'op; num_b0_op}; 2 *@ vdec{hd{'st}};
      ifthenelse{is_same_op{'op; num_b1_op}; (2 *@ vdec{hd{'st}}) +@ 1;
      ifthenelse{is_same_op{'op; num_neg_op}; (- vdec{hd{'st}});
      0}}}

interactive vdec_anfk1 :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- vdec{anfk{1; 't}} ~ vdec{'t} }

(* wk keeps every node's op, so vdec (which reads only the num ops) is blind to it: unnamek_wk's and fnlt_wk's name case. *)
interactive vdec_wk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- vdec{wk{'d; 't}} ~ vdec{'t} }

(* fnlt is blind to wk (sok_wk's shape; the name test reads vdec, blind by vdec_wk): N5's rotation arms keep fnlt. *)
interactive fnlt_wk :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- fnlt{'k; wk{'d; 't}} = fnlt{'k; 't} in bool }

(* Readback commutes with wk (N5's rotation arms; head 205, stated before any proof): wk keeps every op, so U maps the same
 * kids; at a name node U reads the same index (vdec_wk) and lifts the closed readback of the entry by one more binder
 * (wk_bind_lo, which asks d <= the node's depth: the rotations weaken a let's type at its own depth and its body one deeper).
 * fo2fs and fnlt are unnamek_wf's premises, so the entry's readback is typed. *)
interactive unnamek_wk :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- 'd <= bdepth{'t} } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 't}} } -->
   sequent { <H> >- unnamek{'n; 'fs; wk{'d; 't}} ~ wk{'d; unnamek{'n; 'fs; 't}} }

interactive anfk_fname :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{fname_op}; 'st} } -->
   sequent { <H> >- anfk{'k; mk_bterm{'d; fname_op; 'st}} ~ mk_bterm{'d; fname_op; map{x. anfk{1; 'x}; 'st}} }

(* A lam or fix node is anf'd alike at every sort (the table entry's case of N5; anfd_lam0's shape, for every k and for fix). *)
interactive anfk_lamk :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{lam_op}; 'st} } -->
   sequent { <H> >- anfk{'k; mk_bterm{'d; lam_op; 'st}} ~ anfk{1; mk_bterm{'d; lam_op; 'st}} }

interactive anfk_fixk :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{fix_op}; 'st} } -->
   sequent { <H> >- anfk{'k; mk_bterm{'d; fix_op; 'st}} ~ anfk{1; mk_bterm{'d; fix_op; 'st}} }

(* A table entry passes fo2ent only as a lam or fix node, so it is anf'd alike at every sort (N5's name case). *)
interactive anfk_ent 'j :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- fo2ent{'j; 'a} = btrue in bool } -->
   sequent { <H> >- anfk{'k; 'a} ~ anfk{1; 'a} }

(* unnamek keeps rotk (head 205, stated before any proof; N5''s let arm: both sides take the same rotation, or both the
 * default).  A variable stays a variable; a non-name node keeps its op (unnamek_mk); a name at fuel 0 is itself, and at fuel
 * >= 1 reads back to the lift of a table entry, which fo2ent makes a lam or fix node (bindn_mk_rw keeps its op): never let/eff. *)
interactive rotk_unnamek :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 't}} } -->
   sequent { <H> >- rotk{unnamek{'n; 'fs; 't}} = rotk{'t} in bool }

(* N5''s two rotation arms, with its mu-IH a premise (head 206, stated before any proof; flat_rot_let's shape): after
 * anfd_let_let (resp. anfd_let_eff) on both sides, the left is anf of the readback of the rotated term R (unnamek_mk twice,
 * unnamek_wk on the two weakened kids), and the IH at R closes it (rot_*_mu2 bounds R; fnlt R by fnlt_mk and fnlt_wk). *)
interactive unname_rot_let 'm :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (((1 +@ mu{'a}) +@ (2 *@ mu{'b})) +@ mu{'c}))) +@ mu{'e2} <= 'm +@ 1 } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 'ty}} } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 'a}} } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 'b}} } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 'c}} } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 'e2}} } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all k: int. ("assert"{fnlt{length{'fs}; 't}} =>
      anfk{'k; unnamek{'n; 'fs; 't}} ~ unnamek{'n; map{a. anfk{1; 'a}; 'fs}; anfk{'k; 't}})) } -->
   sequent { <H> >- anfk{0; mk_bterm{'d; let_op; unnamek{'n; 'fs; 'a} :: unnamek{'n; 'fs; 'b} ::
         mk_bterm{'d +@ 1; let_op; wk{'d; unnamek{'n; 'fs; 'ty}} :: unnamek{'n; 'fs; 'c} :: wk{'d; unnamek{'n; 'fs; 'e2}} :: nil} :: nil}} ~
      unnamek{'n; map{a. anfk{1; 'a}; 'fs}; anfk{0; mk_bterm{'d; let_op; 'a :: 'b ::
         mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'c :: wk{'d; 'e2} :: nil} :: nil}}} }

interactive unname_rot_eff 'm :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd in int } -->
   sequent { <H> >- bdepth{'e} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (1 +@ (mu{'a} +@ (mu{'b} +@ (mu{'c} +@ (mu{'e} +@ 0))))))) +@ mu{'e2} <= 'm +@ 1 } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 'ty}} } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 'a}} } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 'b}} } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 'c}} } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 'e}} } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 'e2}} } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all k: int. ("assert"{fnlt{length{'fs}; 't}} =>
      anfk{'k; unnamek{'n; 'fs; 't}} ~ unnamek{'n; map{a. anfk{1; 'a}; 'fs}; anfk{'k; 't}})) } -->
   sequent { <H> >- anfk{0; mk_bterm{'d; eff_op; unnamek{'n; 'fs; 'a} :: unnamek{'n; 'fs; 'b} :: unnamek{'n; 'fs; 'c} ::
         mk_bterm{'d +@ 1; let_op; wk{'d; unnamek{'n; 'fs; 'ty}} :: unnamek{'n; 'fs; 'e} :: wk{'d; unnamek{'n; 'fs; 'e2}} :: nil} :: nil}} ~
      unnamek{'n; map{a. anfk{1; 'a}; 'fs}; anfk{0; mk_bterm{'d; eff_op; 'a :: 'b :: 'c ::
         mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'e :: wk{'d; 'e2} :: nil} :: nil}}} }

(* N5' (head 205, stated before any proof; s1b/STEP-PLAN "N5 DESIGN (head 204)"): anf commutes with readback for every term
 * whose names are in range, against the anf'd table.  The invariant is fnlt, not nmokk: the name case applies the IH (on the
 * fuel n) to a TABLE ENTRY, a lam/fix whose body calls names, which nmokk forbids inside an atom.  Proof plan: induction on n,
 * then mu (anf_wf's frame); name n >= 1: anf_bindn, the n-IH at the entry, anfk_fname + vdec_anfk1 + nth_map2, anfk_ent;
 * other nodes: unnamek_mk keeps the op, so anfk_mk takes the same arm (a let's name kid reads back to a lam/fix, never let/eff);
 * rotations: the mu-IH at the rotated term, unnamek_wk and fnlt_wk.  anf_unname follows by nmokk_fnlt. *)
interactive anf_unname_fnlt :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{fo2fs{'fs}} } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{fnlt{length{'fs}; 't}} } -->
   sequent { <H> >- anfk{'k; unnamek{'n; 'fs; 't}} ~ unnamek{'n; map{a. anfk{1; 'a}; 'fs}; anfk{'k; 't}} }

(* (N5) anf commutes with readback. *)
interactive anf_unname :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- fo2fs{'fs} = btrue in bool } -->
   sequent { <H> >- nmokk{length{'fs}; 't} = btrue in bool } -->
   sequent { <H> >- anfk{'k; unnamek{'n; 'fs; 't}} ~ unnamek{'n; map{a. anfk{1; 'a}; 'fs}; anfk{'k; 't}} }

(* compile_inv's support (head 206, stated before any proof; s1b/STEP-PLAN head 206).  The predicates are blind to wk (fnlt_wk's
 * shape: wk keeps every op, and maps the kids), so the rotations' weakened kids keep them. *)
interactive nvz_wk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- nvz{wk{'d; 't}} = nvz{'t} in bool }

interactive nofn_wk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- nofn{wk{'d; 't}} = nofn{'t} in bool }

interactive nofun_wk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- nofun{wk{'d; 't}} = nofun{'t} in bool }

interactive fnok_wk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- fnok{wk{'d; 't}} = fnok{'t} in bool }

(* nmokk's call clause reads is_fname of the head (head 206, stated before any proof). *)
interactive is_fname_wk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- is_fname{wk{'d; 't}} = is_fname{'t} in bool }

interactive nmokk_wk :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- nmokk{'k; wk{'d; 't}} = nmokk{'k; 't} in bool }

(* P_anfk's let case (head 207, stated before any proof), per P: flat_rot_let / flat_rot_eff / flat_let's shapes with the
 * mu-IH a premise.  A rotation hands the rotated term to the IH (rot_*_wf types it, rot_*_mu2 bounds it, and P of it
 * follows from the kids' by P_mk twice + P_wk: at a let or eff node every P here is a fold over the kids); every other
 * bound keeps the let (anfk_let_def / anfd_let_var) and P of the kids by the IH.  fnlt and nmokk take their bound as 'q. *)

interactive nvz_rot_let 'm :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (((1 +@ mu{'a}) +@ (2 *@ mu{'b})) +@ mu{'c}))) +@ mu{'e2} <= 'm +@ 1 } -->
   sequent { <H> >- nvz{'ty} = btrue in bool } -->
   sequent { <H> >- nvz{'a} = btrue in bool } -->
   sequent { <H> >- nvz{'b} = btrue in bool } -->
   sequent { <H> >- nvz{'c} = btrue in bool } -->
   sequent { <H> >- nvz{'e2} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (nvz{'t} = btrue in bool => nvz{anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- nvz{anfk{0; mk_bterm{'d; let_op; 'a :: 'b :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'c :: wk{'d; 'e2} :: nil} :: nil}}} = btrue in bool }

interactive nvz_rot_eff 'm :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd in int } -->
   sequent { <H> >- bdepth{'e} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (1 +@ (mu{'a} +@ (mu{'b} +@ (mu{'c} +@ (mu{'e} +@ 0))))))) +@ mu{'e2} <= 'm +@ 1 } -->
   sequent { <H> >- nvz{'ty} = btrue in bool } -->
   sequent { <H> >- nvz{'a} = btrue in bool } -->
   sequent { <H> >- nvz{'b} = btrue in bool } -->
   sequent { <H> >- nvz{'c} = btrue in bool } -->
   sequent { <H> >- nvz{'e} = btrue in bool } -->
   sequent { <H> >- nvz{'e2} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (nvz{'t} = btrue in bool => nvz{anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- nvz{anfk{0; mk_bterm{'d; eff_op; 'a :: 'b :: 'c :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'e :: wk{'d; 'e2} :: nil} :: nil}}} = btrue in bool }

interactive nvz_let 'm :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   [wf] sequent { <H> >- 'j in int } -->
   sequent { <H> >- compatible_shapes{'d; shape{let_op}; 'ty :: 'x :: 'e2 :: nil} } -->
   sequent { <H> >- mu{mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}} <= 'm +@ 1 } -->
   sequent { <H> >- "assert"{bnot{beq_int{'j; 1}}} } -->
   sequent { <H> >- nvz{mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (nvz{'t} = btrue in bool => nvz{anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- nvz{anfk{'j; mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}}} = btrue in bool }

interactive nofn_rot_let 'm :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (((1 +@ mu{'a}) +@ (2 *@ mu{'b})) +@ mu{'c}))) +@ mu{'e2} <= 'm +@ 1 } -->
   sequent { <H> >- nofn{'ty} = btrue in bool } -->
   sequent { <H> >- nofn{'a} = btrue in bool } -->
   sequent { <H> >- nofn{'b} = btrue in bool } -->
   sequent { <H> >- nofn{'c} = btrue in bool } -->
   sequent { <H> >- nofn{'e2} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (nofn{'t} = btrue in bool => nofn{anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- nofn{anfk{0; mk_bterm{'d; let_op; 'a :: 'b :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'c :: wk{'d; 'e2} :: nil} :: nil}}} = btrue in bool }

interactive nofn_rot_eff 'm :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd in int } -->
   sequent { <H> >- bdepth{'e} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (1 +@ (mu{'a} +@ (mu{'b} +@ (mu{'c} +@ (mu{'e} +@ 0))))))) +@ mu{'e2} <= 'm +@ 1 } -->
   sequent { <H> >- nofn{'ty} = btrue in bool } -->
   sequent { <H> >- nofn{'a} = btrue in bool } -->
   sequent { <H> >- nofn{'b} = btrue in bool } -->
   sequent { <H> >- nofn{'c} = btrue in bool } -->
   sequent { <H> >- nofn{'e} = btrue in bool } -->
   sequent { <H> >- nofn{'e2} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (nofn{'t} = btrue in bool => nofn{anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- nofn{anfk{0; mk_bterm{'d; eff_op; 'a :: 'b :: 'c :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'e :: wk{'d; 'e2} :: nil} :: nil}}} = btrue in bool }

interactive nofn_let 'm :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   [wf] sequent { <H> >- 'j in int } -->
   sequent { <H> >- compatible_shapes{'d; shape{let_op}; 'ty :: 'x :: 'e2 :: nil} } -->
   sequent { <H> >- mu{mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}} <= 'm +@ 1 } -->
   sequent { <H> >- "assert"{bnot{beq_int{'j; 1}}} } -->
   sequent { <H> >- nofn{mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (nofn{'t} = btrue in bool => nofn{anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- nofn{anfk{'j; mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}}} = btrue in bool }

interactive nofun_rot_let 'm :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (((1 +@ mu{'a}) +@ (2 *@ mu{'b})) +@ mu{'c}))) +@ mu{'e2} <= 'm +@ 1 } -->
   sequent { <H> >- nofun{'ty} = btrue in bool } -->
   sequent { <H> >- nofun{'a} = btrue in bool } -->
   sequent { <H> >- nofun{'b} = btrue in bool } -->
   sequent { <H> >- nofun{'c} = btrue in bool } -->
   sequent { <H> >- nofun{'e2} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (nofun{'t} = btrue in bool => nofun{anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- nofun{anfk{0; mk_bterm{'d; let_op; 'a :: 'b :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'c :: wk{'d; 'e2} :: nil} :: nil}}} = btrue in bool }

interactive nofun_rot_eff 'm :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd in int } -->
   sequent { <H> >- bdepth{'e} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (1 +@ (mu{'a} +@ (mu{'b} +@ (mu{'c} +@ (mu{'e} +@ 0))))))) +@ mu{'e2} <= 'm +@ 1 } -->
   sequent { <H> >- nofun{'ty} = btrue in bool } -->
   sequent { <H> >- nofun{'a} = btrue in bool } -->
   sequent { <H> >- nofun{'b} = btrue in bool } -->
   sequent { <H> >- nofun{'c} = btrue in bool } -->
   sequent { <H> >- nofun{'e} = btrue in bool } -->
   sequent { <H> >- nofun{'e2} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (nofun{'t} = btrue in bool => nofun{anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- nofun{anfk{0; mk_bterm{'d; eff_op; 'a :: 'b :: 'c :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'e :: wk{'d; 'e2} :: nil} :: nil}}} = btrue in bool }

interactive nofun_let 'm :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   [wf] sequent { <H> >- 'j in int } -->
   sequent { <H> >- compatible_shapes{'d; shape{let_op}; 'ty :: 'x :: 'e2 :: nil} } -->
   sequent { <H> >- mu{mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}} <= 'm +@ 1 } -->
   sequent { <H> >- "assert"{bnot{beq_int{'j; 1}}} } -->
   sequent { <H> >- nofun{mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (nofun{'t} = btrue in bool => nofun{anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- nofun{anfk{'j; mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}}} = btrue in bool }

interactive fnok_rot_let 'm :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (((1 +@ mu{'a}) +@ (2 *@ mu{'b})) +@ mu{'c}))) +@ mu{'e2} <= 'm +@ 1 } -->
   sequent { <H> >- fnok{'ty} = btrue in bool } -->
   sequent { <H> >- fnok{'a} = btrue in bool } -->
   sequent { <H> >- fnok{'b} = btrue in bool } -->
   sequent { <H> >- fnok{'c} = btrue in bool } -->
   sequent { <H> >- fnok{'e2} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (fnok{'t} = btrue in bool => fnok{anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- fnok{anfk{0; mk_bterm{'d; let_op; 'a :: 'b :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'c :: wk{'d; 'e2} :: nil} :: nil}}} = btrue in bool }

interactive fnok_rot_eff 'm :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd in int } -->
   sequent { <H> >- bdepth{'e} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (1 +@ (mu{'a} +@ (mu{'b} +@ (mu{'c} +@ (mu{'e} +@ 0))))))) +@ mu{'e2} <= 'm +@ 1 } -->
   sequent { <H> >- fnok{'ty} = btrue in bool } -->
   sequent { <H> >- fnok{'a} = btrue in bool } -->
   sequent { <H> >- fnok{'b} = btrue in bool } -->
   sequent { <H> >- fnok{'c} = btrue in bool } -->
   sequent { <H> >- fnok{'e} = btrue in bool } -->
   sequent { <H> >- fnok{'e2} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (fnok{'t} = btrue in bool => fnok{anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- fnok{anfk{0; mk_bterm{'d; eff_op; 'a :: 'b :: 'c :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'e :: wk{'d; 'e2} :: nil} :: nil}}} = btrue in bool }

interactive fnok_let 'm :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   [wf] sequent { <H> >- 'j in int } -->
   sequent { <H> >- compatible_shapes{'d; shape{let_op}; 'ty :: 'x :: 'e2 :: nil} } -->
   sequent { <H> >- mu{mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}} <= 'm +@ 1 } -->
   sequent { <H> >- "assert"{bnot{beq_int{'j; 1}}} } -->
   sequent { <H> >- fnok{mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (fnok{'t} = btrue in bool => fnok{anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- fnok{anfk{'j; mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}}} = btrue in bool }

interactive fnlt_rot_let 'm :
   [wf] sequent { <H> >- 'q in int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (((1 +@ mu{'a}) +@ (2 *@ mu{'b})) +@ mu{'c}))) +@ mu{'e2} <= 'm +@ 1 } -->
   sequent { <H> >- fnlt{'q; 'ty} = btrue in bool } -->
   sequent { <H> >- fnlt{'q; 'a} = btrue in bool } -->
   sequent { <H> >- fnlt{'q; 'b} = btrue in bool } -->
   sequent { <H> >- fnlt{'q; 'c} = btrue in bool } -->
   sequent { <H> >- fnlt{'q; 'e2} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (fnlt{'q; 't} = btrue in bool => fnlt{'q; anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- fnlt{'q; anfk{0; mk_bterm{'d; let_op; 'a :: 'b :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'c :: wk{'d; 'e2} :: nil} :: nil}}} = btrue in bool }

interactive fnlt_rot_eff 'm :
   [wf] sequent { <H> >- 'q in int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd in int } -->
   sequent { <H> >- bdepth{'e} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (1 +@ (mu{'a} +@ (mu{'b} +@ (mu{'c} +@ (mu{'e} +@ 0))))))) +@ mu{'e2} <= 'm +@ 1 } -->
   sequent { <H> >- fnlt{'q; 'ty} = btrue in bool } -->
   sequent { <H> >- fnlt{'q; 'a} = btrue in bool } -->
   sequent { <H> >- fnlt{'q; 'b} = btrue in bool } -->
   sequent { <H> >- fnlt{'q; 'c} = btrue in bool } -->
   sequent { <H> >- fnlt{'q; 'e} = btrue in bool } -->
   sequent { <H> >- fnlt{'q; 'e2} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (fnlt{'q; 't} = btrue in bool => fnlt{'q; anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- fnlt{'q; anfk{0; mk_bterm{'d; eff_op; 'a :: 'b :: 'c :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'e :: wk{'d; 'e2} :: nil} :: nil}}} = btrue in bool }

interactive fnlt_let 'm :
   [wf] sequent { <H> >- 'q in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   [wf] sequent { <H> >- 'j in int } -->
   sequent { <H> >- compatible_shapes{'d; shape{let_op}; 'ty :: 'x :: 'e2 :: nil} } -->
   sequent { <H> >- mu{mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}} <= 'm +@ 1 } -->
   sequent { <H> >- "assert"{bnot{beq_int{'j; 1}}} } -->
   sequent { <H> >- fnlt{'q; mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (fnlt{'q; 't} = btrue in bool => fnlt{'q; anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- fnlt{'q; anfk{'j; mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}}} = btrue in bool }

interactive nmokk_rot_let 'm :
   [wf] sequent { <H> >- 'q in int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (((1 +@ mu{'a}) +@ (2 *@ mu{'b})) +@ mu{'c}))) +@ mu{'e2} <= 'm +@ 1 } -->
   sequent { <H> >- nmokk{'q; 'ty} = btrue in bool } -->
   sequent { <H> >- nmokk{'q; 'a} = btrue in bool } -->
   sequent { <H> >- nmokk{'q; 'b} = btrue in bool } -->
   sequent { <H> >- nmokk{'q; 'c} = btrue in bool } -->
   sequent { <H> >- nmokk{'q; 'e2} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (nmokk{'q; 't} = btrue in bool => nmokk{'q; anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- nmokk{'q; anfk{0; mk_bterm{'d; let_op; 'a :: 'b :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'c :: wk{'d; 'e2} :: nil} :: nil}}} = btrue in bool }

interactive nmokk_rot_eff 'm :
   [wf] sequent { <H> >- 'q in int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd in int } -->
   sequent { <H> >- bdepth{'e} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (1 +@ (mu{'a} +@ (mu{'b} +@ (mu{'c} +@ (mu{'e} +@ 0))))))) +@ mu{'e2} <= 'm +@ 1 } -->
   sequent { <H> >- nmokk{'q; 'ty} = btrue in bool } -->
   sequent { <H> >- nmokk{'q; 'a} = btrue in bool } -->
   sequent { <H> >- nmokk{'q; 'b} = btrue in bool } -->
   sequent { <H> >- nmokk{'q; 'c} = btrue in bool } -->
   sequent { <H> >- nmokk{'q; 'e} = btrue in bool } -->
   sequent { <H> >- nmokk{'q; 'e2} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (nmokk{'q; 't} = btrue in bool => nmokk{'q; anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- nmokk{'q; anfk{0; mk_bterm{'d; eff_op; 'a :: 'b :: 'c :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'e :: wk{'d; 'e2} :: nil} :: nil}}} = btrue in bool }

interactive nmokk_let 'm :
   [wf] sequent { <H> >- 'q in int } -->
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   [wf] sequent { <H> >- 'j in int } -->
   sequent { <H> >- compatible_shapes{'d; shape{let_op}; 'ty :: 'x :: 'e2 :: nil} } -->
   sequent { <H> >- mu{mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}} <= 'm +@ 1 } -->
   sequent { <H> >- "assert"{bnot{beq_int{'j; 1}}} } -->
   sequent { <H> >- nmokk{'q; mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}} = btrue in bool } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all j: int. (nmokk{'q; 't} = btrue in bool => nmokk{'q; anfk{'j; 't}} = btrue in bool)) } -->
   sequent { <H> >- nmokk{'q; anfk{'j; mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}}} = btrue in bool }

(* A name node stays a name node under anf (anfk_fname); nmokk_anfk's call clause (head 207, stated before any proof). *)
interactive is_fname_anfk :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{is_fname{'t}} } -->
   sequent { <H> >- "assert"{is_fname{anfk{'k; 't}}} }

(* anf keeps them (anf_wf's mu frame): a name node stays a name node with its kids anf'd at sort 1 (anfk_fname); the defaults
 * map anfk over the kids and keep the op; a rotation moves the kids (two of them weakened) without changing any. *)
interactive nvz_anfk :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nvz{'t}} } -->
   sequent { <H> >- "assert"{nvz{anfk{'k; 't}}} }

interactive nofn_anfk :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nofn{'t}} } -->
   sequent { <H> >- "assert"{nofn{anfk{'k; 't}}} }

interactive nofun_anfk :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nofun{'t}} } -->
   sequent { <H> >- "assert"{nofun{anfk{'k; 't}}} }

interactive fnok_anfk :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{fnok{'t}} } -->
   sequent { <H> >- "assert"{fnok{anfk{'k; 't}}} }

interactive fnlt_anfk :
   [wf] sequent { <H> >- 'q in int } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{fnlt{'q; 't}} } -->
   sequent { <H> >- "assert"{fnlt{'q; anfk{'k; 't}}} }

interactive nmokk_anfk :
   [wf] sequent { <H> >- 'q in int } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nmokk{'q; 't}} } -->
   sequent { <H> >- "assert"{nmokk{'q; anfk{'k; 't}}} }

(* A name is a fixed point of anf at every sort (anfk_fname; its numeral kid by venc_anfk1_rw); head 207, before any proof. *)
interactive anfk_fname_id :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'j in nat } -->
   sequent { <H> >- anfk{'k; fname{'j}} ~ fname{'j} }

(* A table entry stays one under anf at sort 1 (a lam/fix keeps its op; its body is anf'd at sort 0, and a fix body's
 * substituted self name commutes with anf: anf_subst1, the name a fixed atom of anf at sort 1 that no rotation fires on). *)
interactive fo2ent_anfk1 :
   [wf] sequent { <H> >- 'j in nat } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- fo2ent{'j; 'a} = btrue in bool } -->
   sequent { <H> >- fo2ent{'j; anfk{1; 'a}} = btrue in bool }

interactive fo2fs_anf :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   sequent { <H> >- fo2fs{'fs} = btrue in bool } -->
   sequent { <H> >- fo2fs{map{a. anfk{1; 'a}; 'fs}} = btrue in bool }

(* compile1 keeps the invariants that the naming lemma assumes. *)
interactive compile_inv :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- fo2{'e} = btrue in bool } -->
   sequent { <H> >- spread{compile1{'e}; fs, m. "and"{('fs in list{BTerm{0}}); "and"{('m in BTerm{0}); "and"{(fo2fs{'fs} = btrue in bool); (binv{'fs; 'm} = btrue in bool)}}}} }

(* Runs compose (virl2_adeq's iter_add, which is not an ancestor here): a run continues from where it stopped.  s1_iter's
 * source side: the chain's |fs| steps, then n more (head 207, stated before any proof). *)
interactive l2iter_add :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- l2iter{'n; 'c} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2iter{'n +@ 'm; 'c} = l2iter{'m; 'c1} in (BTerm{0} * Store) + unit }

(* THEOREM S1, the run (config level): n B steps from main are related by R to n + |fs| source steps from e: same
 * flattening of the readback and the EQUAL store at every configuration reached, and a fault or stop on one side is
 * one on the other (itrel). *)
interactive s1_iter :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- fo2{'e} = btrue in bool } -->
   sequent { <H> >- spread{compile1{'e}; fs, m. itrel{l2iter{'n +@ length{'fs}; ('e, 's)}; bmap{'fs; biter{'fs; 'n; ('m, 's)}}}} }

(* THEOREM S1, the step and the stop (the design's clauses; n = 1 B step per source step, lockstep). *)
interactive s1_step 'c :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'd in BTerm{0} * Store } -->
   sequent { <H> >- fo2fs{'fs} = btrue in bool } -->
   sequent { <H> >- rs1{'fs; 'c; 'd} } -->
   sequent { <H> >- l2step{'c} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- decide{bstep{'fs; 'd}; d1. rs1{'fs; 'c1; 'd1}; x. void} }

interactive s1_stop 'c :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'd in BTerm{0} * Store } -->
   sequent { <H> >- fo2fs{'fs} = btrue in bool } -->
   sequent { <H> >- rs1{'fs; 'c; 'd} } -->
   sequent { <H> >- l2step{'c} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- bstep{'fs; 'd} = inr{it} in (BTerm{0} * Store) + unit }

(* The start: R holds between the source after its chain and B's main. *)
interactive s1_start :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- fo2{'e} = btrue in bool } -->
   sequent { <H> >- spread{nm{'e}; fs0, m0. spread{compile1{'e}; fs, m. rs1{'fs; (unname{'fs0; 'm0}, 's); ('m, 's)}}} }

(* Terminality agrees under R, and so do returned values (compared under anfv, as in anf_run). *)
interactive s1_terminal 'fs :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'd in BTerm{0} * Store } -->
   sequent { <H> >- rs1{'fs; 'c; 'd} } -->
   sequent { <H> >- is_terminal{fst{'c}} = is_terminal{fst{'d}} in bool }
