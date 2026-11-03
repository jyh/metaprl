(*
 * O95 VIR L1, the MetaPRL arm, OBJECT-L1 section 5, plan group B part 3:
 * atom soundness.  A closed atom of a program (a member of L1Lang{sig1}) that
 * the checker types at tau evaluates to a closed value of type tau.
 *
 * The prim branch of tc and of aeval looks two levels down (the argument list
 * and its tail), so the induction motive carries, for every term, the
 * soundness of those two bodies as well (as A4's restP/argsP did for typing).
 * A token (tvar_op) is the one form where tc and aeval disagree (tc gives its
 * type, aeval gives inr); no token is in sig1, so the induction is over
 * L1Lang{sig1}.
 *)
extends Virl1_canon

open Basic_tactics

(* The value inside an evaluator result. *)
define unfold_resv : resv{'y} <--> decide{'y; v. 'v; x. num_z}

(* y is inl of a closed value of type tau. *)
define unfold_soundC : soundC{'y; 'tau} <-->
   ('y = inl{resv{'y}} in BTerm{0} + unit) & (resv{'y} in BTerm{0}) &
   (tc{bfalse; resv{'y}} = inl{'tau} in BTerm{0} + unit) & (is_val{resv{'y}} = btrue in bool)

(* The prim branch's bodies, as tc and aeval write them: the rest node (args_nil
   or args_cons) and the argument node. *)
define unfold_tcRest : tcRest{'p; 't1; 't} <--> dest_bterm{'t; l3, r3. inr{it}; d3, c2, as2.
   ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
   ifthenelse{is_same_op{'c2; cons_op};
      decide{tc{bfalse; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}}

define unfold_evRest : evRest{'p; 'v1; 't} <--> dest_bterm{'t; l3, r3. inr{it}; d3, c2, as2.
   ifthenelse{is_same_op{'c2; nil_op}; interp{'p; 'v1; 'v1};
   ifthenelse{is_same_op{'c2; cons_op};
      decide{aeval{hd{'as2}}; v2. interp{'p; 'v1; 'v2}; x. inr{it}}; inr{it}}}}

define unfold_tcArgs : tcArgs{'p; 't} <--> dest_bterm{'t; l2, r2. inr{it}; d2, c1, as1.
   ifthenelse{is_same_op{'c1; cons_op};
      decide{tc{bfalse; hd{'as1}}; t1. tcRest{'p; 't1; hd{tl{'as1}}}; x. inr{it}}; inr{it}}}

define unfold_evArgs : evArgs{'p; 't} <--> dest_bterm{'t; l2, r2. inr{it}; d2, c1, as1.
   ifthenelse{is_same_op{'c1; cons_op};
      decide{aeval{hd{'as1}}; v1. evRest{'p; 'v1; hd{tl{'as1}}}; x. inr{it}}; inr{it}}}

(* The motive: for a closed term, the atom itself, and the two prim bodies at it. *)
define unfold_atomS : atomS{'t} <-->
   (bdepth{'t} = 0 in int => all tau: BTerm{0}.
      (tc{bfalse; 't} = inl{'tau} in BTerm{0} + unit => soundC{aeval{'t}; 'tau}))

define unfold_restS : restS{'t} <-->
   (bdepth{'t} = 0 in int => all p: Operator. all t1: BTerm{0}. all v1: BTerm{0}.
      (is_val{'v1} = btrue in bool => (tc{bfalse; 'v1} = inl{'t1} in BTerm{0} + unit =>
         all tau: BTerm{0}. (tcRest{'p; 't1; 't} = inl{'tau} in BTerm{0} + unit =>
            soundC{evRest{'p; 'v1; 't}; 'tau}))))

define unfold_argsS : argsS{'t} <-->
   (bdepth{'t} = 0 in int => all p: Operator. all tau: BTerm{0}.
      (tcArgs{'p; 't} = inl{'tau} in BTerm{0} + unit => soundC{evArgs{'p; 't}; 'tau}))

interactive_rw resv_inl {| reduce |} : resv{inl{'v}} <--> 'v

(* An equation of results is a squiggle (BTerm{0} + unit is sqsimple). *)
interactive res_sq :
   sequent { <H> >- 'x = 'y in BTerm{0} + unit } -->
   sequent { <H> >- 'x ~ 'y }

(* A term of depth 0 is closed. *)
interactive bterm0_of :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bdepth{'t} = 0 in int } -->
   sequent { <H> >- 't in BTerm{0} }

(* The checker's prim bodies are typed on closed terms (A4's restP/argsP at no tokens). *)
interactive tcRest0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- tcRest{'p; 't1; 't} in BTerm{0} + unit }

interactive tcArgs0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- tcArgs{'p; 't} in BTerm{0} + unit }

(* A value is its own result. *)
interactive sound_val 't :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- 'y ~ inl{'t} } -->
   sequent { <H> >- is_val{'t} = btrue in bool } -->
   sequent { <H> >- tc{bfalse; 't} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- soundC{'y; 'tau} }

(* interp_sound's form, as soundC. *)
interactive sound_exst :
   sequent { <H> >- exst v: BTerm{0}. ('y = inl{'v} in BTerm{0} + unit &
      tc{bfalse; 'v} = inl{'tau} in BTerm{0} + unit & is_val{'v} = btrue in bool) } -->
   sequent { <H> >- soundC{'y; 'tau} }

(* A decide on the checker's result, paired with the same decide on the evaluator's. *)
interactive decide_sound :
   [wf] sequent { <H> >- 'x in BTerm{0} + unit } -->
   [wf] sequent { <H>; t1: BTerm{0} >- 'F['t1] in BTerm{0} + unit } -->
   sequent { <H> >- all tau: BTerm{0}. ('x = inl{'tau} in BTerm{0} + unit => soundC{'y; 'tau}) } -->
   sequent { <H> >- all t1: BTerm{0}. all v1: BTerm{0}. (is_val{'v1} = btrue in bool =>
      (tc{bfalse; 'v1} = inl{'t1} in BTerm{0} + unit =>
         all tau: BTerm{0}. ('F['t1] = inl{'tau} in BTerm{0} + unit => soundC{'G['v1]; 'tau}))) } -->
   sequent { <H> >- all tau: BTerm{0}. (decide{'x; t1. 'F['t1]; z. inr{it}} = inl{'tau} in BTerm{0} + unit =>
      soundC{decide{'y; v1. 'G['v1]; z. inr{it}}; 'tau}) }

(* The prim branch's operator node, taken apart the same way on both sides. *)
interactive head_sound :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   sequent { <H> >- all p: Operator. all tau: BTerm{0}.
      (tcArgs{'p; 'a} = inl{'tau} in BTerm{0} + unit => soundC{evArgs{'p; 'a}; 'tau}) } -->
   sequent { <H> >- all tau: BTerm{0}.
      (dest_bterm{'c; l, r. inr{it}; d, p, s. tcArgs{'p; 'a}} = inl{'tau} in BTerm{0} + unit =>
         soundC{dest_bterm{'c; l, r. inr{it}; d, p, s. evArgs{'p; 'a}}; 'tau}) }

(* A variable is never closed. *)
interactive atomS_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- atomS{var{'l; 'r}} }

interactive restS_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- restS{var{'l; 'r}} }

interactive argsS_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- argsS{var{'l; 'r}} }

(* The rest node: args_nil gives the unary case, args_cons the binary one. *)
interactive restS_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. atomS{'c}} } -->
   sequent { <H> >- restS{mk_bterm{'d; 'op; 'st}} }

(* The argument node (args_cons): its head atom, then the rest node. *)
interactive argsS_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. atomS{'c}} } -->
   sequent { <H> >- all_list{'st; c. restS{'c}} } -->
   sequent { <H> >- argsS{mk_bterm{'d; 'op; 'st}} }

(* No token is in a program's signature. *)
interactive no_tvar :
   [wf] sequent { <H> >- 'op in SubOp{sig_ops{sig1}} } -->
   sequent { <H> >- is_same_op{'op; tvar_op} = bfalse in bool }

(* The checker and the evaluator on an atom node, one unrolling, with the prim branch's
   bodies named. *)
interactive_rw tc_atom_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   tc{bfalse; mk_bterm{'d; 'op; 'st}} <-->
   ifthenelse{is_same_op{'op; tvar_op}; inl{hd{'st}};
   ifthenelse{is_num_op{'op}; inl{ty_int};
   ifthenelse{bor{is_same_op{'op; true_op}; is_same_op{'op; false_op}}; inl{ty_bool};
   ifthenelse{is_same_op{'op; lam_op};
      decide{tc{btrue; subst{hd{tl{'st}}; a_tvar{hd{'st}}}}; t2. inl{ty_arrow{hd{'st}; 't2}}; x. inr{it}};
   ifthenelse{is_same_op{'op; fix_op};
      decide{tc{btrue; subst{subst{hd{tl{tl{'st}}}; a_tvar{ty_arrow{hd{'st}; hd{tl{'st}}}}}; a_tvar{hd{'st}}}}; t2.
         ifthenelse{ty_eq{'t2; hd{tl{'st}}}; inl{ty_arrow{hd{'st}; hd{tl{'st}}}}; inr{it}}; x. inr{it}};
   ifthenelse{is_same_op{'op; prim_op};
      dest_bterm{hd{'st}; l1, r1. inr{it}; d1, p, st1. tcArgs{'p; hd{tl{'st}}}};
   inr{it}}}}}}}

interactive_rw aeval_atom_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   aeval{mk_bterm{'d; 'op; 'st}} <-->
   ifthenelse{is_num_op{'op}; inl{mk_bterm{'d; 'op; 'st}};
   ifthenelse{is_same_op{'op; true_op}; inl{mk_bterm{'d; 'op; 'st}};
   ifthenelse{is_same_op{'op; false_op}; inl{mk_bterm{'d; 'op; 'st}};
   ifthenelse{is_same_op{'op; lam_op}; inl{mk_bterm{'d; 'op; 'st}};
   ifthenelse{is_same_op{'op; fix_op}; inl{mk_bterm{'d; 'op; 'st}};
   ifthenelse{is_same_op{'op; prim_op};
      dest_bterm{hd{'st}; l1, r1. inr{it}; d1, p, st1. evArgs{'p; hd{tl{'st}}}};
   inr{it}}}}}}}

(* An atom node of a program: a value is its own result, prim applies interp. *)
interactive atomS_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- is_same_op{'op; tvar_op} = bfalse in bool } -->
   sequent { <H> >- all_list{'st; c. argsS{'c}} } -->
   sequent { <H> >- atomS{mk_bterm{'d; 'op; 'st}} }

(* The induction over a program's terms. *)
interactive atom_tait :
   [wf] sequent { <H> >- 't in L1Lang{sig1} } -->
   sequent { <H> >- atomS{'t} & restS{'t} & argsS{'t} }

(* OBJECT-L1 section 5, P2 at atoms: a closed program atom that the checker types at tau
   evaluates to a closed value of type tau. *)
interactive atom_sound :
   [wf] sequent { <H> >- 'a in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- bdepth{'a} = 0 in int } -->
   sequent { <H> >- tc{bfalse; 'a} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- exst v: BTerm{0}. (aeval{'a} = inl{'v} in BTerm{0} + unit &
      tc{bfalse; 'v} = inl{'tau} in BTerm{0} + unit & is_val{'v} = btrue in bool) }
