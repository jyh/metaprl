(*
 * O95 VIR L1, the MetaPRL arm: the signature Sigma = (B, P, O) of OBJECT-L1 s1
 * (vir dc44f150) and the language type over its operator list.
 *
 * Terms are reflected terms (Itt_hoas) in Lang{SubOp{ops}} (virl1_hoas_lang,
 * the revived Lang{sop}).  The operator list is
 *     ops(sig) = core_ops @ B @ P @ O
 * where core_ops are L1's fixed forms (the arrow type former, literals,
 * atoms, expressions and the effect binder), and B, P, O are the signature's
 * own operator lists.  A signature is a triple of lists; P's interpretation
 * and the arities live beside it in virl1_eval (they are not operators).
 * L1 instantiates B1 = [int; bool], P1 = OBJECT-L1's nine operators, O1 = nil.
 *)
extends Virl1_hoas_lang
extends Itt_list2

open Basic_tactics

(* Types: base types are operators of B; the arrow is a core operator. *)
declare l1_arrow{'t1; 't2}
declare l1_int
declare l1_bool

(* Integer literals, in binary: z = 0, b0 n = 2n, b1 n = 2n+1, neg n = -n. *)
declare l1_num_z
declare l1_num_b0{'n}
declare l1_num_b1{'n}
declare l1_num_neg{'n}

(* Atoms. *)
declare l1_true
declare l1_false
declare l1_prim{'p; 'args}
declare l1_lam{'ty; x. 'e['x]}
declare l1_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}

(* Argument lists of a pure or effect operator. *)
declare l1_nil
declare l1_cons{'a; 'rest}

(* Expressions. *)
declare l1_ret{'a}
declare l1_let{'ty; 'e1; x. 'e2['x]}
declare l1_eff{'ty; 'o; 'args; x. 'e['x]}
declare l1_app{'a1; 'a2}
declare l1_if{'a; 'e1; 'e2}

(* The pure operators of P1 (each is an operator code; its arity and its
   interpretation are in virl1_eval). *)
declare l1_add
declare l1_sub
declare l1_mul
declare l1_lt
declare l1_le
declare l1_eq
declare l1_and
declare l1_or
declare l1_not

define unfold_arrow_op : arrow_op <--> operator[(l1_arrow{it; it}):op]
define unfold_int_op : int_op <--> operator[(l1_int):op]
define unfold_bool_op : bool_op <--> operator[(l1_bool):op]
define unfold_num_z_op : num_z_op <--> operator[(l1_num_z):op]
define unfold_num_b0_op : num_b0_op <--> operator[(l1_num_b0{it}):op]
define unfold_num_b1_op : num_b1_op <--> operator[(l1_num_b1{it}):op]
define unfold_num_neg_op : num_neg_op <--> operator[(l1_num_neg{it}):op]
define unfold_true_op : true_op <--> operator[(l1_true):op]
define unfold_false_op : false_op <--> operator[(l1_false):op]
define unfold_prim_op : prim_op <--> operator[(l1_prim{it; it}):op]
define unfold_lam_op : lam_op <--> operator[(l1_lam{it; x. it}):op]
define unfold_fix_op : fix_op <--> operator[(l1_fix{it; it; f, x. it}):op]
define unfold_nil_op : nil_op <--> operator[(l1_nil):op]
define unfold_cons_op : cons_op <--> operator[(l1_cons{it; it}):op]
define unfold_ret_op : ret_op <--> operator[(l1_ret{it}):op]
define unfold_let_op : let_op <--> operator[(l1_let{it; it; x. it}):op]
define unfold_eff_op : eff_op <--> operator[(l1_eff{it; it; it; x. it}):op]
define unfold_app_op : app_op <--> operator[(l1_app{it; it}):op]
define unfold_if_op : if_op <--> operator[(l1_if{it; it; it}):op]
define unfold_add_op : add_op <--> operator[(l1_add):op]
define unfold_sub_op : sub_op <--> operator[(l1_sub):op]
define unfold_mul_op : mul_op <--> operator[(l1_mul):op]
define unfold_lt_op : lt_op <--> operator[(l1_lt):op]
define unfold_le_op : le_op <--> operator[(l1_le):op]
define unfold_eq_op : eq_op <--> operator[(l1_eq):op]
define unfold_and_op : and_op <--> operator[(l1_and):op]
define unfold_or_op : or_op <--> operator[(l1_or):op]
define unfold_not_op : not_op <--> operator[(l1_not):op]

(* L1's fixed forms, the same for every signature. *)
define unfold_core_ops : core_ops <-->
   arrow_op :: num_z_op :: num_b0_op :: num_b1_op :: num_neg_op ::
   true_op :: false_op :: prim_op :: lam_op :: fix_op :: nil_op :: cons_op ::
   ret_op :: let_op :: eff_op :: app_op :: if_op :: nil

(* A signature: (B, P, O), three lists of operator codes. *)
define unfold_sig_b : sig_b{'s} <--> fst{'s}
define unfold_sig_p : sig_p{'s} <--> fst{snd{'s}}
define unfold_sig_o : sig_o{'s} <--> snd{snd{'s}}
define unfold_Sig : Sig <--> list{Operator} * list{Operator} * list{Operator}

define unfold_sig_ops : sig_ops{'s} <-->
   append{core_ops; append{sig_b{'s}; append{sig_p{'s}; sig_o{'s}}}}

(* The language of a signature: reflected terms over its operator list. *)
define unfold_L1Lang : L1Lang{'s} <--> Lang{SubOp{sig_ops{'s}}}

(* L1's own signature. *)
define unfold_sig1 : sig1 <-->
   ((int_op :: bool_op :: nil),
    ((add_op :: sub_op :: mul_op :: lt_op :: le_op :: eq_op :: and_op :: or_op :: not_op :: nil),
     nil))

dform arrow_op_df : arrow_op = `"arrow_op"
dform l1lang_df : L1Lang{'s} = `"L1[" slot{'s} `"]"
dform sig1_df : sig1 = `"Sigma1"

interactive core_ops_wf {| intro [] |} :
   sequent { <H> >- core_ops in list{Operator} }

interactive sig_wf {| intro [] |} :
   sequent { <H> >- Sig Type }

interactive sig_ops_wf {| intro [] |} :
   [wf] sequent { <H> >- 's in Sig } -->
   sequent { <H> >- sig_ops{'s} in list{Operator} }

interactive sig1_wf {| intro [] |} :
   sequent { <H> >- sig1 in Sig }

interactive l1lang_wf {| intro [] |} :
   [wf] sequent { <H> >- 's in Sig } -->
   sequent { <H> >- L1Lang{'s} Type }

interactive l1lang_bterm {| intro [] |} :
   [wf] sequent { <H> >- 's in Sig } -->
   sequent { <H> >- L1Lang{'s} subtype Lang{Operator} }
