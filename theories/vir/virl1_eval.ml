(*
 * O95 VIR L1, the MetaPRL arm, step 3 (first half): values and atom
 * evaluation <a> of OBJECT-L1 s3 (vir dc44f150), on closed reflected terms.
 *
 * Values are reified as syntax (design (A), declared on the bus 11-02): an
 * integer is a numeral term (num_z, num_b0, num_b1, num_neg), a boolean is
 * a_true or a_false, a function is its own lambda or fix atom.  vdec and venc
 * translate numerals to and from ITT integers (the router arm's virp_sem
 * definitions, on L1's operators).  <a> is aeval{a}: inl{v} when defined,
 * inr{it} when not; P1's interpretation is DEFINED here by ITT's integer and
 * boolean operations (no primitive).
 *)
extends Virl1_syntax

open Basic_tactics

(* Numerals. *)
define unfold_vdec : vdec{'t} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. 0; d, op, st.
      ifthenelse{is_same_op{'op; num_b0_op}; 2 *@ ('f hd{'st});
      ifthenelse{is_same_op{'op; num_b1_op}; (2 *@ ('f hd{'st})) +@ 1;
      ifthenelse{is_same_op{'op; num_neg_op}; (- ('f hd{'st}));
      0}}}}}} 't

define unfold_shalf2 : shalf2{'n} <-->
   ind{'n; pair{0; 0}; k, p. spread{'p; q, r. ifthenelse{beq_int{'r; 0}; pair{'q; 1}; pair{('q +@ 1); 0}}}}

define unfold_vencn : vencn{'n} <-->
   fix{f. lambda{n. ifthenelse{beq_int{'n; 0}; num_z;
      spread{shalf2{'n}; q, r. ifthenelse{beq_int{'r; 0}; num_b0{'f 'q}; num_b1{'f 'q}}}}}} 'n

define unfold_venc : venc{'i} <--> ifthenelse{lt_bool{'i; 0}; num_neg{vencn{(- 'i)}}; vencn{'i}}

(* Value classifiers, on the head operator. *)
define unfold_is_num_op : is_num_op{'op} <-->
   bor{is_same_op{'op; num_z_op}; bor{is_same_op{'op; num_b0_op};
   bor{is_same_op{'op; num_b1_op}; is_same_op{'op; num_neg_op}}}}

define unfold_is_num : is_num{'v} <--> dest_bterm{'v; l, r. bfalse; d, op, st. is_num_op{'op}}
define unfold_is_true : is_true{'v} <--> dest_bterm{'v; l, r. bfalse; d, op, st. is_same_op{'op; true_op}}
define unfold_is_false : is_false{'v} <--> dest_bterm{'v; l, r. bfalse; d, op, st. is_same_op{'op; false_op}}
define unfold_is_bool : is_bool{'v} <--> bor{is_true{'v}; is_false{'v}}

define unfold_vbool : vbool{'b} <--> ifthenelse{'b; a_true; a_false}

(* P1's interpretation: a binary integer operator, a comparison, a boolean
   connective, and not; each is undefined (inr) on a value of the wrong kind. *)
define unfold_int2 : int2{'v1; 'v2; i, j. 'r['i; 'j]} <-->
   ifthenelse{band{is_num{'v1}; is_num{'v2}}; inl{'r[vdec{'v1}; vdec{'v2}]}; inr{it}}

define unfold_bool2 : bool2{'v1; 'v2; a, b. 'r['a; 'b]} <-->
   ifthenelse{band{is_bool{'v1}; is_bool{'v2}}; inl{vbool{'r[is_true{'v1}; is_true{'v2}]}}; inr{it}}

define unfold_interp : interp{'p; 'v1; 'v2} <-->
   ifthenelse{is_same_op{'p; add_op}; int2{'v1; 'v2; i, j. venc{'i +@ 'j}};
   ifthenelse{is_same_op{'p; sub_op}; int2{'v1; 'v2; i, j. venc{'i -@ 'j}};
   ifthenelse{is_same_op{'p; mul_op}; int2{'v1; 'v2; i, j. venc{'i *@ 'j}};
   ifthenelse{is_same_op{'p; lt_op}; int2{'v1; 'v2; i, j. vbool{lt_bool{'i; 'j}}};
   ifthenelse{is_same_op{'p; le_op}; int2{'v1; 'v2; i, j. vbool{lt_bool{'i; 'j +@ 1}}};
   ifthenelse{is_same_op{'p; eq_op}; int2{'v1; 'v2; i, j. vbool{beq_int{'i; 'j}}};
   ifthenelse{is_same_op{'p; and_op}; bool2{'v1; 'v2; a, b. band{'a; 'b}};
   ifthenelse{is_same_op{'p; or_op}; bool2{'v1; 'v2; a, b. bor{'a; 'b}};
   ifthenelse{is_same_op{'p; not_op}; ifthenelse{is_bool{'v1}; inl{vbool{bnot{is_true{'v1}}}}; inr{it}};
   inr{it}}}}}}}}}}

(* <a>: a literal, a boolean, a lambda or a fix is its own value; p(a1[, a2])
   evaluates its arguments (the argument list is args_cons/args_nil) and
   applies interp; a variable or any other form is undefined. *)
(* The prim branch checks that its argument node is args_cons and its rest node
   args_nil or args_cons (2026-11-02 19:4x): without the checks, a_prim{p; args_nil}
   (a member of L1Lang) reached hd{nil} = undefined and was STUCK, so the function
   was not total on BTerm.  Every malformed atom now gives inr. *)
define unfold_aeval : aeval{'t} <-->
   fix{ev. lambda{t. dest_bterm{'t; l, r. inr{it}; d, op, st.
      ifthenelse{is_num_op{'op}; inl{'t};
      ifthenelse{is_same_op{'op; true_op}; inl{'t};
      ifthenelse{is_same_op{'op; false_op}; inl{'t};
      ifthenelse{is_same_op{'op; lam_op}; inl{'t};
      ifthenelse{is_same_op{'op; fix_op}; inl{'t};
      ifthenelse{is_same_op{'op; prim_op};
         dest_bterm{hd{'st}; l1, r1. inr{it}; d1, p, st1.
         dest_bterm{hd{tl{'st}}; l2, r2. inr{it}; d2, c1, as1.
            ifthenelse{is_same_op{'c1; cons_op};
            decide{'ev hd{'as1}; v1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; interp{'p; 'v1; 'v1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{'ev hd{'as2}; v2. interp{'p; 'v1; 'v2}; x. inr{it}}; inr{it}}}};
               x. inr{it}}; inr{it}}}};
      inr{it}}}}}}}}}} 't

(* The decoder's equations. *)
interactive_rw vdec_z {| reduce |} : vdec{num_z} <--> 0
interactive_rw vdec_b0 {| reduce |} : vdec{num_b0{'a}} <--> 2 *@ vdec{'a}
interactive_rw vdec_b1 {| reduce |} : vdec{num_b1{'a}} <--> (2 *@ vdec{'a}) +@ 1
interactive_rw vdec_neg {| reduce |} : vdec{num_neg{'a}} <--> (- vdec{'a})

(* <a>'s equations, one per atom form (each by one unrolling of aeval). *)
interactive_rw aeval_num_z {| reduce |} : aeval{num_z} <--> inl{num_z}
interactive_rw aeval_num_b0 {| reduce |} : aeval{num_b0{'n}} <--> inl{num_b0{'n}}
interactive_rw aeval_num_b1 {| reduce |} : aeval{num_b1{'n}} <--> inl{num_b1{'n}}
interactive_rw aeval_num_neg {| reduce |} : aeval{num_neg{'n}} <--> inl{num_neg{'n}}
interactive_rw aeval_true {| reduce |} : aeval{a_true} <--> inl{a_true}
interactive_rw aeval_false {| reduce |} : aeval{a_false} <--> inl{a_false}
interactive_rw aeval_lam {| reduce |} : aeval{a_lam{'ty; x. 'e['x]}} <--> inl{a_lam{'ty; x. 'e['x]}}
interactive_rw aeval_fix {| reduce |} : aeval{a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}} <--> inl{a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}}
interactive_rw aeval_prim2 {| reduce |} :
   ('p in Operator) -->
   aeval{a_prim{'p; args_cons{'a1; args_cons{'a2; args_nil}}}} <-->
   decide{aeval{'a1}; v1. decide{aeval{'a2}; v2. interp{'p; 'v1; 'v2}; x. inr{it}}; x. inr{it}}
interactive_rw aeval_prim1 {| reduce |} :
   ('p in Operator) -->
   aeval{a_prim{'p; args_cons{'a1; args_nil}}} <-->
   decide{aeval{'a1}; v1. interp{'p; 'v1; 'v1}; x. inr{it}}

(* The encoder's one-step unrolling. *)
interactive_rw vencn_unroll : vencn{'n} <-->
   ifthenelse{beq_int{'n; 0}; num_z;
      spread{shalf2{'n}; q, r. ifthenelse{beq_int{'r; 0}; num_b0{vencn{'q}}; num_b1{vencn{'q}}}}}

(* n = 2q + r with r < 2. *)
interactive shalf2_spec :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- shalf2{'n} in { p: nat * nat | 'n = ((fst{'p} +@ fst{'p}) +@ snd{'p}) in int & snd{'p} < 2 } }

(* The round trip. *)
interactive vdec_vencn :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- vdec{vencn{'n}} = 'n in int }

interactive slt_bool_true :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- 'a < 'b } -->
   sequent { <H> >- lt_bool{'a; 'b} ~ btrue }

interactive slt_bool_false :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- "not"{'a < 'b} } -->
   sequent { <H> >- lt_bool{'a; 'b} ~ bfalse }

interactive vdec_venc :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- vdec{venc{'i}} = 'i in int }
