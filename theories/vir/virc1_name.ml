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
define unfold_fidx : fidx{'t} <--> dest_bterm{'t; l, r. 0; d, op, st. vdec{hd{'st}}}

(* No lam/fix node anywhere; no fname node anywhere. *)
define unfold_nofun : nofun{'t} <-->
   fix{h. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      ifthenelse{bor{is_same_op{'op; lam_op}; is_same_op{'op; fix_op}}; bfalse;
         list_ind{'st; btrue; a, tl, rr. band{'h 'a; 'rr}}}}}} 't

define unfold_nofn : nofn{'t} <-->
   fix{h. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      ifthenelse{is_same_op{'op; fname_op}; bfalse;
         list_ind{'st; btrue; a, tl, rr. band{'h 'a; 'rr}}}}}} 't

(* Names below n occur ONLY in app function position, and every app calls a name (C2 (a): no function value is
 * stored, returned or passed, and the function position of every call names a function). *)
define unfold_nmokk : nmokk{'n; 't} <-->
   fix{h. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      ifthenelse{is_same_op{'op; fname_op}; bfalse;
      ifthenelse{is_same_op{'op; app_op};
         band{is_fname{hd{'st}}; band{lt_bool{fidx{hd{'st}}; 'n}; 'h hd{tl{'st}}}};
         list_ind{'st; btrue; a, tl, rr. band{'h 'a; 'rr}}}}}}} 't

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
   dest_bterm{'a; l, r. bfalse; d, op, st.
      ifthenelse{is_same_op{'op; lam_op}; band{nofun{hd{tl{'st}}}; nmokk{'k; hd{tl{'st}}}};
      ifthenelse{is_same_op{'op; fix_op}; band{nofun{hd{tl{tl{'st}}}}; nmokk{'k +@ 1; subst{hd{tl{tl{'st}}}; fname{'k}}}};
         bfalse}}}

define unfold_fo2fsk : fo2fsk{'k; 'fs} <-->
   fix{g. lambda{k. lambda{l. list_ind{'l; btrue; a, t, rr. band{fo2ent{'k; 'a}; ('g ('k +@ 1)) 't}}}}} 'k 'fs

define unfold_fo2fs : fo2fs{'fs} <--> fo2fsk{0; 'fs}

(* The invariant of a B term over fs: no function value, and names in range and only in call position. *)
define unfold_binv : binv{'fs; 't} <--> band{nofun{'t}; nmokk{length{'fs}; 't}}

(* THE ACCEPTANCE TEST (C2 (a)). *)
define unfold_fo2 : fo2{'e} <--> band{nofn{'e}; spread{nm{'e}; fs, m. band{fo2fs{'fs}; binv{'fs; 'm}}}}

(* A call through the table. *)
define unfold_bapp : bapp{'fs; 'k; 'v} <-->
   dest_bterm{nth{'fs; 'k}; l, r. inr{it}; d, op, st.
      ifthenelse{is_same_op{'op; lam_op}; inl{subst{hd{tl{'st}}; 'v}};
      ifthenelse{is_same_op{'op; fix_op}; inl{subst{subst{hd{tl{tl{'st}}}; fname{'k}}; 'v}};
         inr{it}}}}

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
   fix{u. lambda{n. lambda{t0. fix{h. lambda{t. dest_bterm{'t; l, r. 't; d, op, st.
      ifthenelse{is_same_op{'op; fname_op};
         ifthenelse{beq_int{'n; 0}; 't; bind{'d; ('u ('n -@ 1)) nth{'fs; vdec{hd{'st}}}}};
         mk_bterm{'d; 'op; map{x. 'h 'x; 'st}}}}}} 't0}}} 'n 't

define unfold_unname : unname{'fs; 't} <--> unnamek{length{'fs}; 'fs; 't}

(************************************************************************
 * STATEMENTS (head 196, before any proof).
 *)

interactive fname_bt {| intro [] |} :
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- fname{'k} in BTerm{0} }

(* nm's output is a table of closed atoms and a closed main. *)
interactive nm_wf :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- spread{nm{'e}; fs, m. "and"{('fs in list{BTerm{0}}); ('m in BTerm{0})}} }

(* (C) THE CHAIN: the source runs through its head chain in |fs| steps to the readback of main, store unchanged. *)
interactive chain_run :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- fo2{'e} = btrue in bool } -->
   sequent { <H> >- spread{nm{'e}; fs, m. l2iter{length{'fs}; ('e, 's)} = inl{(unname{'fs; 'm}, 's)} in (BTerm{0} * Store) + unit} }

(* (N1) THE NAMING LEMMA: readback is a LOCKSTEP bisimulation of bstep{fs} and l2step. *)
interactive name_step :
   [wf] sequent { <H> >- 'fs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- fo2fs{'fs} = btrue in bool } -->
   sequent { <H> >- binv{'fs; 't} = btrue in bool } -->
   sequent { <H> >- l2step{(unname{'fs; 't}, 's)} = decide{bstep{'fs; ('t, 's)}; c. inl{(unname{'fs; fst{'c}}, snd{'c})}; x. inr{it}} in (BTerm{0} * Store) + unit }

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

(* fo2 yields the invariants that N1-N4 assume. *)
interactive fo2_inv :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- fo2{'e} = btrue in bool } -->
   sequent { <H> >- spread{nm{'e}; fs, m. "and"{(fo2fs{'fs} = btrue in bool); (binv{'fs; 'm} = btrue in bool)}} }

(************************************************************************
 * TEST PINS (head 196, stated before any proof): a recursive function called once is ACCEPTED and its named
 * run returns the source's value; a program that returns a function is REJECTED.
 *)
define unfold_tn1 : tn1 <-->
   e_let{ty_arrow{ty_int; ty_int}; e_ret{a_fix{ty_int; ty_int; f, x. e_if{a_true; e_ret{'x}; e_app{'f; 'x}}}};
      g. e_let{ty_int; e_app{'g; lit1}; y. e_ret{'y}}}

define unfold_tn2 : tn2 <--> e_let{ty_arrow{ty_int; ty_int}; e_ret{a_lam{ty_int; x. e_ret{'x}}}; f. e_ret{'f}}

interactive tn1_fo2 : sequent { <H> >- fo2{tn1} = btrue in bool }
interactive tn2_fo2 : sequent { <H> >- fo2{tn2} = bfalse in bool }
interactive tn1_src : sequent { <H> >- l2run{5; (tn1, st0)} = inl{lit1} in BTerm{0} + unit }
interactive tn1_b : sequent { <H> >- spread{nm{tn1}; fs, m. brun{'fs; 5; ('m, st0)}} = inl{lit1} in BTerm{0} + unit }
