(*
 * O95 VIR L1, the MetaPRL arm: an L1 ADDENDUM (PREDICTIONS amend-19; the Captain's ruling, council
 * 2026-11-03 afternoon, minute s E 1): THE THREE-SORTED STRUCTURAL INDUCTION RULE for L1, DERIVED
 * from lang_elim (virl1_hoas_lang).  Base: the L1-closed tree ec912bd80.  An addition only: no
 * pre-existing definition, rule or stored proof is edited; this module is appended to MetaprlInfo.
 *
 * REPRESENTATION, declared (the rule is amend-19's "The rule" block in this arm's terms):
 * - A term is a reflected term (a bterm) of L1Lang{sig1}; its scope depth n is its own bdepth, so
 *   wf(n, x) is: x in L1Lang{sig1}, bdepth{x} = n, and x's SORT recogniser is btrue.
 * - Types: is_tyterm (virl1_subst): int, bool, arrows of types, no variable.  A type term sits at
 *   the depth of its position (mk_bterm{d; int_op; nil}), so T1 holds at every depth d.
 * - Atoms, argument lists, expressions: wfs{k; t} below, codes 0 / 1 / 2.  Argument lists are the
 *   arm's own representation of p(a1, ..., ak) and o(a1, ..., ak) (args_cons / args_nil); they are an
 *   INTERNAL sort of wfs, and a premise reaches their atoms through argl (the list of the atoms).
 * - A1: every variable var{l; r} is in scope at its own depth (a bterm variable is always bound).
 * - A2: ONE PREMISE PER LITERAL FORM of this arm's syntax: num_z, num_b0, num_b1, num_neg, true,
 *   false.  A numeral's subterm k is quantified with isNum{k}; it carries no IH (a numeral is not
 *   one of the three sorts).
 * - A3: ONE premise for all of P (not one per operator): p in sig_p{sig1}, its argument list
 *   well formed, of length ar{p} (OBJECT-L1's arities: not 1, the other eight 2), IH on every atom.
 * - E3: in the rule (the form is in the syntax); its premise is VACUOUS on L1 since sig_o{sig1} =
 *   nil (opmem is bfalse).  O1 carries no arities, so E3 checks none.
 * - Every predicate carries a [wf] premise (a type family on L1Lang{sig1}), in U and in S; lang_elim
 *   needs none.  (Stated on BTerm until U's proof: L1Lang is the weaker premise, so the rule is stronger.)
 *   The three conclusions are one conjunction.
 * DERIVATION, two stages (amend-19 I5): U = l1_op_induction (one premise per operator of the list,
 * from lang_elim, the operator split subop_split/subop_nil iterated, and one unpacking lemma per
 * arity shape); S = l1_induction, from U with the motive m3P (a slot-sort table: which premise a
 * node's sort selects).
 *)
extends Virl1_subst
extends Virl1_pres

open Basic_tactics

(* An operator is in a list of operators (boolean). *)
define unfold_opmem : opmem{'o; 'l} <--> list_ind{'l; bfalse; h, t, r. bor{is_same_op{'o; 'h}; 'r}}

(* OBJECT-L1's arities of P1. *)
define unfold_ar : ar{'p} <--> ifthenelse{is_same_op{'p; not_op}; 1; 2}

(* A numeral: num_z, or num_b0 / num_b1 / num_neg of a numeral. *)
define unfold_isNum : isNum{'t} <-->
   fix{q. lambda{t. dest_bterm{'t; l, r. bfalse; d, o, s.
      ifthenelse{is_same_op{'o; num_z_op}; btrue;
      ifthenelse{bor{is_same_op{'o; num_b0_op}; bor{is_same_op{'o; num_b1_op}; is_same_op{'o; num_neg_op}}}; 'q hd{'s};
      bfalse}}}}} 't

(* The atoms of an argument list args_cons{a1; ... args_nil}. *)
define unfold_argl : argl{'t} <-->
   fix{q. lambda{t. dest_bterm{'t; l, r. nil; d, o, s.
      ifthenelse{is_same_op{'o; cons_op}; hd{'s} :: 'q hd{tl{'s}}; nil}}}} 't

(* The sort recogniser: wfs{0; t} atom, wfs{1; t} argument list, wfs{2; t} expression. *)
define unfold_wfs : wfs{'k; 't} <-->
   fix{q. lambda{k. lambda{t. dest_bterm{'t; l, r. beq_int{'k; 0}; d, o, s.
      ifthenelse{beq_int{'k; 0};
         ifthenelse{bor{is_same_op{'o; num_z_op}; bor{is_same_op{'o; num_b0_op}; bor{is_same_op{'o; num_b1_op}; is_same_op{'o; num_neg_op}}}}; isNum{'t};
         ifthenelse{bor{is_same_op{'o; true_op}; is_same_op{'o; false_op}}; btrue;
         ifthenelse{is_same_op{'o; prim_op};
            dest_bterm{hd{'s}; l1, r1. bfalse; d1, p, s1.
               band{opmem{'p; sig_p{sig1}}; band{'q 1 hd{tl{'s}}; beq_int{length{argl{hd{tl{'s}}}}; ar{'p}}}}};
         ifthenelse{is_same_op{'o; lam_op}; band{is_tyterm{hd{'s}}; 'q 2 hd{tl{'s}}};
         ifthenelse{is_same_op{'o; fix_op}; band{is_tyterm{hd{'s}}; band{is_tyterm{hd{tl{'s}}}; 'q 2 hd{tl{tl{'s}}}}};
         bfalse}}}}};
      ifthenelse{beq_int{'k; 1};
         ifthenelse{is_same_op{'o; nil_op}; btrue;
         ifthenelse{is_same_op{'o; cons_op}; band{'q 0 hd{'s}; 'q 1 hd{tl{'s}}}; bfalse}};
         ifthenelse{is_same_op{'o; ret_op}; 'q 0 hd{'s};
         ifthenelse{is_same_op{'o; let_op}; band{is_tyterm{hd{'s}}; band{'q 2 hd{tl{'s}}; 'q 2 hd{tl{tl{'s}}}}};
         ifthenelse{is_same_op{'o; eff_op};
            band{is_tyterm{hd{'s}}; dest_bterm{hd{tl{'s}}; l2, r2. bfalse; d2, o2, s2.
               band{opmem{'o2; sig_o{sig1}}; band{'q 1 hd{tl{tl{'s}}}; 'q 2 hd{tl{tl{tl{'s}}}}}}}};
         ifthenelse{is_same_op{'o; app_op}; band{'q 0 hd{'s}; 'q 0 hd{tl{'s}}};
         ifthenelse{is_same_op{'o; if_op}; band{'q 0 hd{'s}; band{'q 2 hd{tl{'s}}; 'q 2 hd{tl{tl{'s}}}}};
         bfalse}}}}}}}}}}} 'k 't

interactive_rw opmem_cons : opmem{'o; 'h :: 't} <--> bor{is_same_op{'o; 'h}; opmem{'o; 't}}
interactive_rw opmem_nil_rw : opmem{'o; nil} <--> bfalse

(* The operator split, over the boolean opmem (an equation, so squash-stable): a member of SubOp{l} is opmem-true; an
   operator opmem-true in a cons list is its head or opmem-true in its tail; none is in nil. *)
interactive opmem_aux :
   [wf] sequent { <H> >- 'l in list{Operator} } -->
   sequent { <H> >- all op: Operator. (mem{'op; 'l; Operator} => opmem{'op; 'l} = btrue in bool) }

interactive subop_opmem :
   [wf] sequent { <H> >- 'l in list{Operator} } -->
   [wf] sequent { <H> >- 'op in SubOp{'l} } -->
   sequent { <H> >- opmem{'op; 'l} = btrue in bool }

interactive opmem_split 'op 'h 'ops :
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'h in Operator } -->
   [wf] sequent { <H> >- 'ops in list{Operator} } -->
   sequent { <H> >- opmem{'op; 'h :: 'ops} = btrue in bool } -->
   sequent { <H>; 'op ~ 'h >- 'C } -->
   sequent { <H>; opmem{'op; 'ops} = btrue in bool >- 'C } -->
   sequent { <H> >- 'C }

interactive opmem_nil 'op :
   sequent { <H> >- opmem{'op; nil} = btrue in bool } -->
   sequent { <H> >- 'C }

(* ONE UNPACKING LEMMA PER ARITY SHAPE of L1's operator list: a node's subterm list at a known shape is exactly its
   kids, each in the language at the shape's depth (the compatible_shapes equation, as it reduces). *)
interactive unpack_s 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'subs in list{Lang{SubOp{sig_ops{sig1}}}} } -->
   sequent { <H> >- compatible_shapes{'d; nil; 'subs} } -->
   sequent { <H> >- ('subs ~ (nil)) }

interactive unpack_s0 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'subs in list{Lang{SubOp{sig_ops{sig1}}}} } -->
   sequent { <H> >- compatible_shapes{'d; 0 :: nil; 'subs} } -->
   sequent { <H> >- ('subs ~ (hd{'subs} :: nil)) & (hd{'subs} in Lang{SubOp{sig_ops{sig1}}}) & ('d +@ 0 = bdepth{hd{'subs}} in int) }

interactive unpack_s00 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'subs in list{Lang{SubOp{sig_ops{sig1}}}} } -->
   sequent { <H> >- compatible_shapes{'d; 0 :: 0 :: nil; 'subs} } -->
   sequent { <H> >- ('subs ~ (hd{'subs} :: hd{tl{'subs}} :: nil)) & (hd{'subs} in Lang{SubOp{sig_ops{sig1}}}) & (hd{tl{'subs}} in Lang{SubOp{sig_ops{sig1}}}) & ('d +@ 0 = bdepth{hd{'subs}} in int) & ('d +@ 0 = bdepth{hd{tl{'subs}}} in int) }

interactive unpack_s01 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'subs in list{Lang{SubOp{sig_ops{sig1}}}} } -->
   sequent { <H> >- compatible_shapes{'d; 0 :: 1 :: nil; 'subs} } -->
   sequent { <H> >- ('subs ~ (hd{'subs} :: hd{tl{'subs}} :: nil)) & (hd{'subs} in Lang{SubOp{sig_ops{sig1}}}) & (hd{tl{'subs}} in Lang{SubOp{sig_ops{sig1}}}) & ('d +@ 0 = bdepth{hd{'subs}} in int) & ('d +@ 1 = bdepth{hd{tl{'subs}}} in int) }

interactive unpack_s002 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'subs in list{Lang{SubOp{sig_ops{sig1}}}} } -->
   sequent { <H> >- compatible_shapes{'d; 0 :: 0 :: 2 :: nil; 'subs} } -->
   sequent { <H> >- ('subs ~ (hd{'subs} :: hd{tl{'subs}} :: hd{tl{tl{'subs}}} :: nil)) & (hd{'subs} in Lang{SubOp{sig_ops{sig1}}}) & (hd{tl{'subs}} in Lang{SubOp{sig_ops{sig1}}}) & (hd{tl{tl{'subs}}} in Lang{SubOp{sig_ops{sig1}}}) & ('d +@ 0 = bdepth{hd{'subs}} in int) & ('d +@ 0 = bdepth{hd{tl{'subs}}} in int) & ('d +@ 2 = bdepth{hd{tl{tl{'subs}}}} in int) }

interactive unpack_s001 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'subs in list{Lang{SubOp{sig_ops{sig1}}}} } -->
   sequent { <H> >- compatible_shapes{'d; 0 :: 0 :: 1 :: nil; 'subs} } -->
   sequent { <H> >- ('subs ~ (hd{'subs} :: hd{tl{'subs}} :: hd{tl{tl{'subs}}} :: nil)) & (hd{'subs} in Lang{SubOp{sig_ops{sig1}}}) & (hd{tl{'subs}} in Lang{SubOp{sig_ops{sig1}}}) & (hd{tl{tl{'subs}}} in Lang{SubOp{sig_ops{sig1}}}) & ('d +@ 0 = bdepth{hd{'subs}} in int) & ('d +@ 0 = bdepth{hd{tl{'subs}}} in int) & ('d +@ 1 = bdepth{hd{tl{tl{'subs}}}} in int) }

interactive unpack_s000 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'subs in list{Lang{SubOp{sig_ops{sig1}}}} } -->
   sequent { <H> >- compatible_shapes{'d; 0 :: 0 :: 0 :: nil; 'subs} } -->
   sequent { <H> >- ('subs ~ (hd{'subs} :: hd{tl{'subs}} :: hd{tl{tl{'subs}}} :: nil)) & (hd{'subs} in Lang{SubOp{sig_ops{sig1}}}) & (hd{tl{'subs}} in Lang{SubOp{sig_ops{sig1}}}) & (hd{tl{tl{'subs}}} in Lang{SubOp{sig_ops{sig1}}}) & ('d +@ 0 = bdepth{hd{'subs}} in int) & ('d +@ 0 = bdepth{hd{tl{'subs}}} in int) & ('d +@ 0 = bdepth{hd{tl{tl{'subs}}}} in int) }

interactive unpack_s0001 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'subs in list{Lang{SubOp{sig_ops{sig1}}}} } -->
   sequent { <H> >- compatible_shapes{'d; 0 :: 0 :: 0 :: 1 :: nil; 'subs} } -->
   sequent { <H> >- ('subs ~ (hd{'subs} :: hd{tl{'subs}} :: hd{tl{tl{'subs}}} :: hd{tl{tl{tl{'subs}}}} :: nil)) & (hd{'subs} in Lang{SubOp{sig_ops{sig1}}}) & (hd{tl{'subs}} in Lang{SubOp{sig_ops{sig1}}}) & (hd{tl{tl{'subs}}} in Lang{SubOp{sig_ops{sig1}}}) & (hd{tl{tl{tl{'subs}}}} in Lang{SubOp{sig_ops{sig1}}}) & ('d +@ 0 = bdepth{hd{'subs}} in int) & ('d +@ 0 = bdepth{hd{tl{'subs}}} in int) & ('d +@ 0 = bdepth{hd{tl{tl{'subs}}}} in int) & ('d +@ 1 = bdepth{hd{tl{tl{tl{'subs}}}}} in int) }

(* TWO WF HELPERS for U's cases (the subtype of L1's operator set, and bdepth on L1Lang). *)
interactive subop_sig1_sub :
   sequent { <H> >- SubOp{sig_ops{sig1}} subtype Operator }

interactive l1lang_bdepth_wf :
   [wf] sequent { <H> >- 't in L1Lang{sig1} } -->
   sequent { <H> >- bdepth{'t} in int }

(* The sort functions' one-step computations (S's per-operator cases read them in a hypothesis). *)
interactive_rw isNum_var :
   ('l in nat) --> ('r in nat) -->
   isNum{var{'l; 'r}} <--> bfalse

interactive_rw isNum_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   isNum{mk_bterm{'d; 'op; 'st}} <-->
      ifthenelse{is_same_op{'op; num_z_op}; btrue;
      ifthenelse{bor{is_same_op{'op; num_b0_op}; bor{is_same_op{'op; num_b1_op}; is_same_op{'op; num_neg_op}}}; isNum{hd{'st}};
      bfalse}}

interactive_rw argl_var :
   ('l in nat) --> ('r in nat) -->
   argl{var{'l; 'r}} <--> nil

interactive_rw argl_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   argl{mk_bterm{'d; 'op; 'st}} <-->
      ifthenelse{is_same_op{'op; cons_op}; hd{'st} :: argl{hd{tl{'st}}}; nil}

interactive_rw wfs_var :
   ('l in nat) --> ('r in nat) -->
   wfs{'k; var{'l; 'r}} <--> beq_int{'k; 0}

interactive_rw wfs_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   wfs{'k; mk_bterm{'d; 'op; 'st}} <-->
      ifthenelse{beq_int{'k; 0};
         ifthenelse{bor{is_same_op{'op; num_z_op}; bor{is_same_op{'op; num_b0_op}; bor{is_same_op{'op; num_b1_op}; is_same_op{'op; num_neg_op}}}}; isNum{mk_bterm{'d; 'op; 'st}};
         ifthenelse{bor{is_same_op{'op; true_op}; is_same_op{'op; false_op}}; btrue;
         ifthenelse{is_same_op{'op; prim_op};
            dest_bterm{hd{'st}; l1, r1. bfalse; d1, p, s1.
               band{opmem{'p; sig_p{sig1}}; band{wfs{1; hd{tl{'st}}}; beq_int{length{argl{hd{tl{'st}}}}; ar{'p}}}}};
         ifthenelse{is_same_op{'op; lam_op}; band{is_tyterm{hd{'st}}; wfs{2; hd{tl{'st}}}};
         ifthenelse{is_same_op{'op; fix_op}; band{is_tyterm{hd{'st}}; band{is_tyterm{hd{tl{'st}}}; wfs{2; hd{tl{tl{'st}}}}}};
         bfalse}}}}};
      ifthenelse{beq_int{'k; 1};
         ifthenelse{is_same_op{'op; nil_op}; btrue;
         ifthenelse{is_same_op{'op; cons_op}; band{wfs{0; hd{'st}}; wfs{1; hd{tl{'st}}}}; bfalse}};
         ifthenelse{is_same_op{'op; ret_op}; wfs{0; hd{'st}};
         ifthenelse{is_same_op{'op; let_op}; band{is_tyterm{hd{'st}}; band{wfs{2; hd{tl{'st}}}; wfs{2; hd{tl{tl{'st}}}}}};
         ifthenelse{is_same_op{'op; eff_op};
            band{is_tyterm{hd{'st}}; dest_bterm{hd{tl{'st}}; l2, r2. bfalse; d2, o2, s2.
               band{opmem{'o2; sig_o{sig1}}; band{wfs{1; hd{tl{tl{'st}}}}; wfs{2; hd{tl{tl{tl{'st}}}}}}}}};
         ifthenelse{is_same_op{'op; app_op}; band{wfs{0; hd{'st}}; wfs{0; hd{tl{'st}}}};
         ifthenelse{is_same_op{'op; if_op}; band{wfs{0; hd{'st}}; band{wfs{2; hd{tl{'st}}}; wfs{2; hd{tl{tl{'st}}}}}};
         bfalse}}}}}}}

(* Small wf helpers for wfs_aux. *)
interactive hd_tl3_nth_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 4 <= length{'st} } -->
   sequent { <H> >- hd{tl{tl{tl{'st}}}} ~ nth{'st; 3} }

interactive opmem_wf :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'l in list{Operator} } -->
   sequent { <H> >- opmem{'o; 'l} in bool }

interactive l1lang_mem_bterm :
   [wf] sequent { <H> >- 't in L1Lang{sig1} } -->
   sequent { <H> >- 't in BTerm }

interactive ar_wf :
   [wf] sequent { <H> >- 'p in Operator } -->
   sequent { <H> >- ar{'p} in int }

(* Booleans / lists on every term, by bterm_induction (no intro tag, as is_tyterm_aux). *)
interactive isNum_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- isNum{'t} in bool }

interactive argl_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- argl{'t} in list{BTerm} }

interactive wfs_aux :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- wfs{'k; 't} in bool }

(* STAGE U: the per-form rule over ONE sort, one premise per operator of L1's list (core_ops @ B1 @ P1; O1 = nil),
   each premise with its subterms unpacked at their binding depths and the IH on each. *)
interactive l1_op_induction 'H :
   [wf] sequent { <H>; t: L1Lang{sig1}; <J['t]>; x: L1Lang{sig1} >- 'P['x] Type } -->
   [var] sequent { <H>; t: L1Lang{sig1}; <J['t]>; l: nat; r: nat >- 'P[var{'l; 'r}] } -->
   [u_arrow] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat; ka: L1Lang{sig1}; kb: L1Lang{sig1}; 'd +@ 0 = bdepth{'ka} in int; 'd +@ 0 = bdepth{'kb} in int; 'P['ka]; 'P['kb] >- 'P[mk_bterm{'d; arrow_op; 'ka :: 'kb :: nil}] } -->
   [u_num_z] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat >- 'P[mk_bterm{'d; num_z_op; nil}] } -->
   [u_num_b0] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat; ka: L1Lang{sig1}; 'd +@ 0 = bdepth{'ka} in int; 'P['ka] >- 'P[mk_bterm{'d; num_b0_op; 'ka :: nil}] } -->
   [u_num_b1] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat; ka: L1Lang{sig1}; 'd +@ 0 = bdepth{'ka} in int; 'P['ka] >- 'P[mk_bterm{'d; num_b1_op; 'ka :: nil}] } -->
   [u_num_neg] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat; ka: L1Lang{sig1}; 'd +@ 0 = bdepth{'ka} in int; 'P['ka] >- 'P[mk_bterm{'d; num_neg_op; 'ka :: nil}] } -->
   [u_true] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat >- 'P[mk_bterm{'d; true_op; nil}] } -->
   [u_false] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat >- 'P[mk_bterm{'d; false_op; nil}] } -->
   [u_prim] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat; ka: L1Lang{sig1}; kb: L1Lang{sig1}; 'd +@ 0 = bdepth{'ka} in int; 'd +@ 0 = bdepth{'kb} in int; 'P['ka]; 'P['kb] >- 'P[mk_bterm{'d; prim_op; 'ka :: 'kb :: nil}] } -->
   [u_lam] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat; ka: L1Lang{sig1}; kb: L1Lang{sig1}; 'd +@ 0 = bdepth{'ka} in int; 'd +@ 1 = bdepth{'kb} in int; 'P['ka]; 'P['kb] >- 'P[mk_bterm{'d; lam_op; 'ka :: 'kb :: nil}] } -->
   [u_fix] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat; ka: L1Lang{sig1}; kb: L1Lang{sig1}; kc: L1Lang{sig1}; 'd +@ 0 = bdepth{'ka} in int; 'd +@ 0 = bdepth{'kb} in int; 'd +@ 2 = bdepth{'kc} in int; 'P['ka]; 'P['kb]; 'P['kc] >- 'P[mk_bterm{'d; fix_op; 'ka :: 'kb :: 'kc :: nil}] } -->
   [u_nil] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat >- 'P[mk_bterm{'d; nil_op; nil}] } -->
   [u_cons] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat; ka: L1Lang{sig1}; kb: L1Lang{sig1}; 'd +@ 0 = bdepth{'ka} in int; 'd +@ 0 = bdepth{'kb} in int; 'P['ka]; 'P['kb] >- 'P[mk_bterm{'d; cons_op; 'ka :: 'kb :: nil}] } -->
   [u_ret] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat; ka: L1Lang{sig1}; 'd +@ 0 = bdepth{'ka} in int; 'P['ka] >- 'P[mk_bterm{'d; ret_op; 'ka :: nil}] } -->
   [u_let] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat; ka: L1Lang{sig1}; kb: L1Lang{sig1}; kc: L1Lang{sig1}; 'd +@ 0 = bdepth{'ka} in int; 'd +@ 0 = bdepth{'kb} in int; 'd +@ 1 = bdepth{'kc} in int; 'P['ka]; 'P['kb]; 'P['kc] >- 'P[mk_bterm{'d; let_op; 'ka :: 'kb :: 'kc :: nil}] } -->
   [u_eff] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat; ka: L1Lang{sig1}; kb: L1Lang{sig1}; kc: L1Lang{sig1}; kdd: L1Lang{sig1}; 'd +@ 0 = bdepth{'ka} in int; 'd +@ 0 = bdepth{'kb} in int; 'd +@ 0 = bdepth{'kc} in int; 'd +@ 1 = bdepth{'kdd} in int; 'P['ka]; 'P['kb]; 'P['kc]; 'P['kdd] >- 'P[mk_bterm{'d; eff_op; 'ka :: 'kb :: 'kc :: 'kdd :: nil}] } -->
   [u_app] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat; ka: L1Lang{sig1}; kb: L1Lang{sig1}; 'd +@ 0 = bdepth{'ka} in int; 'd +@ 0 = bdepth{'kb} in int; 'P['ka]; 'P['kb] >- 'P[mk_bterm{'d; app_op; 'ka :: 'kb :: nil}] } -->
   [u_if] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat; ka: L1Lang{sig1}; kb: L1Lang{sig1}; kc: L1Lang{sig1}; 'd +@ 0 = bdepth{'ka} in int; 'd +@ 0 = bdepth{'kb} in int; 'd +@ 0 = bdepth{'kc} in int; 'P['ka]; 'P['kb]; 'P['kc] >- 'P[mk_bterm{'d; if_op; 'ka :: 'kb :: 'kc :: nil}] } -->
   [u_int] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat >- 'P[mk_bterm{'d; int_op; nil}] } -->
   [u_bool] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat >- 'P[mk_bterm{'d; bool_op; nil}] } -->
   [u_add] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat >- 'P[mk_bterm{'d; add_op; nil}] } -->
   [u_sub] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat >- 'P[mk_bterm{'d; sub_op; nil}] } -->
   [u_mul] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat >- 'P[mk_bterm{'d; mul_op; nil}] } -->
   [u_lt] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat >- 'P[mk_bterm{'d; lt_op; nil}] } -->
   [u_le] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat >- 'P[mk_bterm{'d; le_op; nil}] } -->
   [u_eq] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat >- 'P[mk_bterm{'d; eq_op; nil}] } -->
   [u_and] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat >- 'P[mk_bterm{'d; and_op; nil}] } -->
   [u_or] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat >- 'P[mk_bterm{'d; or_op; nil}] } -->
   [u_not] sequent { <H>; t: L1Lang{sig1}; <J['t]>; d: nat >- 'P[mk_bterm{'d; not_op; nil}] } -->
   sequent { <H>; t: L1Lang{sig1}; <J['t]> >- 'P['t] }

(* S's case bodies split a computed recogniser band{a; b} = btrue; the two halves are APPENDED (hyp numbers kept). *)
interactive band_true_elim 'H :
   [wf] sequent { <H>; x: band{'a; 'b} = btrue in bool; <J['x]> >- 'a in bool } -->
   [main] sequent { <H>; x: band{'a; 'b} = btrue in bool; <J['x]>; u: 'a = btrue in bool; v: 'b = btrue in bool >- 'C['x] } -->
   sequent { <H>; x: band{'a; 'b} = btrue in bool; <J['x]> >- 'C['x] }

(* A computed dest_bterm{t; ..bfalse; ..F} = btrue names t's node (the prim and eff cases of S). *)
interactive dest_true_elim 'H :
   [wf] sequent { <H>; x: dest_bterm{'t; l, r. bfalse; d, o, s. 'F['d; 'o; 's]} = btrue in bool; <J['x]> >- 't in BTerm } -->
   [main] sequent { <H>; x: dest_bterm{'t; l, r. bfalse; d, o, s. 'F['d; 'o; 's]} = btrue in bool; <J['x]>;
      cd: nat; cop: Operator; cst: list{BTerm}; compatible_shapes{'cd; shape{'cop}; 'cst}; 't = mk_bterm{'cd; 'cop; 'cst} in BTerm;
      'F['cd; 'cop; 'cst] = btrue in bool >- 'C['x] } -->
   sequent { <H>; x: dest_bterm{'t; l, r. bfalse; d, o, s. 'F['d; 'o; 's]} = btrue in bool; <J['x]> >- 'C['x] }

(* The atoms of an L1 argument list are L1 terms (Pa is typed over L1Lang, and S's premises quantify Pa over argl). *)
interactive argl_lang 'H :
   sequent { <H>; t: L1Lang{sig1}; <J['t]> >- argl{'t} in list{L1Lang{sig1}} }

(* A pure operator (P1) takes no subterms. *)
interactive sigp_shape :
   [wf] sequent { <H> >- 'p in Operator } -->
   sequent { <H> >- opmem{'p; sig_p{sig1}} = btrue in bool } -->
   sequent { <H> >- shape{'p} ~ nil }

(* No subterms at the empty shape. *)
interactive compat_nil_st 'd :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'd in nat } -->
   sequent { <H> >- compatible_shapes{'d; nil; 'st} } -->
   sequent { <H> >- 'st ~ nil }

(* The prim case of S: a computed dest_bterm whose node branch starts with opmem{p; sig_p{sig1}} names the head
   mk_bterm{d; p; nil} at the depth d of the term. *)
interactive prim_true_elim 'H 'd :
   [wf] sequent { <H>; x: dest_bterm{'t; l, r. bfalse; d1, p, s1. band{opmem{'p; sig_p{sig1}}; 'R['p]}} = btrue in bool; <J['x]> >- 't in BTerm } -->
   [wf] sequent { <H>; x: dest_bterm{'t; l, r. bfalse; d1, p, s1. band{opmem{'p; sig_p{sig1}}; 'R['p]}} = btrue in bool; <J['x]> >- 'd = bdepth{'t} in int } -->
   [main] sequent { <H>; x: dest_bterm{'t; l, r. bfalse; d1, p, s1. band{opmem{'p; sig_p{sig1}}; 'R['p]}} = btrue in bool; <J['x]>;
      p: Operator; opmem{'p; sig_p{sig1}} = btrue in bool; 'R['p] = btrue in bool; 't ~ mk_bterm{'d; 'p; nil} >- 'C['x] } -->
   sequent { <H>; x: dest_bterm{'t; l, r. bfalse; d1, p, s1. band{opmem{'p; sig_p{sig1}}; 'R['p]}} = btrue in bool; <J['x]> >- 'C['x] }

(* STAGE S: THE THREE-SORTED RULE (amend-19 "The rule": T1-T2, A1-A5, E1-E5), from U. *)
interactive l1_induction :
   [wf] sequent { <H>; t: L1Lang{sig1} >- 'Pt['t] Type } -->
   [wf] sequent { <H>; t: L1Lang{sig1} >- 'Pa['t] Type } -->
   [wf] sequent { <H>; t: L1Lang{sig1} >- 'Pe['t] Type } -->
   [T1int] sequent { <H>; d: nat >- 'Pt[mk_bterm{'d; int_op; nil}] } -->
   [T1bool] sequent { <H>; d: nat >- 'Pt[mk_bterm{'d; bool_op; nil}] } -->
   [T2] sequent { <H>; d: nat; t1: L1Lang{sig1}; t2: L1Lang{sig1}; bdepth{'t1} = 'd in int; bdepth{'t2} = 'd in int; is_tyterm{'t1} = btrue in bool; 'Pt['t1]; is_tyterm{'t2} = btrue in bool; 'Pt['t2] >- 'Pt[mk_bterm{'d; arrow_op; 't1 :: 't2 :: nil}] } -->
   [A1] sequent { <H>; l: nat; r: nat >- 'Pa[var{'l; 'r}] } -->
   [A2z] sequent { <H>; d: nat >- 'Pa[mk_bterm{'d; num_z_op; nil}] } -->
   [A2b0] sequent { <H>; d: nat; k: L1Lang{sig1}; bdepth{'k} = 'd in int; isNum{'k} = btrue in bool >- 'Pa[mk_bterm{'d; num_b0_op; 'k :: nil}] } -->
   [A2b1] sequent { <H>; d: nat; k: L1Lang{sig1}; bdepth{'k} = 'd in int; isNum{'k} = btrue in bool >- 'Pa[mk_bterm{'d; num_b1_op; 'k :: nil}] } -->
   [A2neg] sequent { <H>; d: nat; k: L1Lang{sig1}; bdepth{'k} = 'd in int; isNum{'k} = btrue in bool >- 'Pa[mk_bterm{'d; num_neg_op; 'k :: nil}] } -->
   [A2t] sequent { <H>; d: nat >- 'Pa[mk_bterm{'d; true_op; nil}] } -->
   [A2f] sequent { <H>; d: nat >- 'Pa[mk_bterm{'d; false_op; nil}] } -->
   [A3] sequent { <H>; d: nat; p: Operator; args: L1Lang{sig1}; bdepth{'args} = 'd in int; opmem{'p; sig_p{sig1}} = btrue in bool; wfs{1; 'args} = btrue in bool; length{argl{'args}} = ar{'p} in int; all_list{argl{'args}; a. 'Pa['a]} >- 'Pa[mk_bterm{'d; prim_op; mk_bterm{'d; 'p; nil} :: 'args :: nil}] } -->
   [A4] sequent { <H>; d: nat; ty: L1Lang{sig1}; e: L1Lang{sig1}; bdepth{'ty} = 'd in int; bdepth{'e} = 'd +@ 1 in int; is_tyterm{'ty} = btrue in bool; 'Pt['ty]; wfs{2; 'e} = btrue in bool; 'Pe['e] >- 'Pa[mk_bterm{'d; lam_op; 'ty :: 'e :: nil}] } -->
   [A5] sequent { <H>; d: nat; ty1: L1Lang{sig1}; ty2: L1Lang{sig1}; e: L1Lang{sig1}; bdepth{'ty1} = 'd in int; bdepth{'ty2} = 'd in int; bdepth{'e} = 'd +@ 2 in int; is_tyterm{'ty1} = btrue in bool; 'Pt['ty1]; is_tyterm{'ty2} = btrue in bool; 'Pt['ty2]; wfs{2; 'e} = btrue in bool; 'Pe['e] >- 'Pa[mk_bterm{'d; fix_op; 'ty1 :: 'ty2 :: 'e :: nil}] } -->
   [E1] sequent { <H>; d: nat; a: L1Lang{sig1}; bdepth{'a} = 'd in int; wfs{0; 'a} = btrue in bool; 'Pa['a] >- 'Pe[mk_bterm{'d; ret_op; 'a :: nil}] } -->
   [E2] sequent { <H>; d: nat; ty: L1Lang{sig1}; e1: L1Lang{sig1}; e2: L1Lang{sig1}; bdepth{'ty} = 'd in int; bdepth{'e1} = 'd in int; bdepth{'e2} = 'd +@ 1 in int; is_tyterm{'ty} = btrue in bool; 'Pt['ty]; wfs{2; 'e1} = btrue in bool; 'Pe['e1]; wfs{2; 'e2} = btrue in bool; 'Pe['e2] >- 'Pe[mk_bterm{'d; let_op; 'ty :: 'e1 :: 'e2 :: nil}] } -->
   [E3] sequent { <H>; d: nat; o: Operator; ty: L1Lang{sig1}; args: L1Lang{sig1}; e: L1Lang{sig1}; bdepth{'ty} = 'd in int; bdepth{'args} = 'd in int; bdepth{'e} = 'd +@ 1 in int; is_tyterm{'ty} = btrue in bool; 'Pt['ty]; opmem{'o; sig_o{sig1}} = btrue in bool; wfs{1; 'args} = btrue in bool; all_list{argl{'args}; a. 'Pa['a]}; wfs{2; 'e} = btrue in bool; 'Pe['e] >- 'Pe[mk_bterm{'d; eff_op; 'ty :: mk_bterm{'d; 'o; nil} :: 'args :: 'e :: nil}] } -->
   [E4] sequent { <H>; d: nat; a1: L1Lang{sig1}; a2: L1Lang{sig1}; bdepth{'a1} = 'd in int; bdepth{'a2} = 'd in int; wfs{0; 'a1} = btrue in bool; 'Pa['a1]; wfs{0; 'a2} = btrue in bool; 'Pa['a2] >- 'Pe[mk_bterm{'d; app_op; 'a1 :: 'a2 :: nil}] } -->
   [E5] sequent { <H>; d: nat; a: L1Lang{sig1}; e1: L1Lang{sig1}; e2: L1Lang{sig1}; bdepth{'a} = 'd in int; bdepth{'e1} = 'd in int; bdepth{'e2} = 'd in int; wfs{0; 'a} = btrue in bool; 'Pa['a]; wfs{2; 'e1} = btrue in bool; 'Pe['e1]; wfs{2; 'e2} = btrue in bool; 'Pe['e2] >- 'Pe[mk_bterm{'d; if_op; 'a :: 'e1 :: 'e2 :: nil}] } -->
   sequent { <H> >- (all t: L1Lang{sig1}. (is_tyterm{'t} = btrue in bool => 'Pt['t])) &
      ((all t: L1Lang{sig1}. (wfs{0; 't} = btrue in bool => 'Pa['t])) &
       (all t: L1Lang{sig1}. (wfs{2; 't} = btrue in bool => 'Pe['t]))) }
