(* O95 VIR L1, the MetaPRL arm: the signature and the language type over its operator list. *)
extends Virl1_hoas_lang
extends Itt_list2

declare l1_arrow{'t1; 't2}
declare l1_int
declare l1_bool
declare l1_num_z
declare l1_num_b0{'n}
declare l1_num_b1{'n}
declare l1_num_neg{'n}
declare l1_true
declare l1_false
declare l1_prim{'p; 'args}
declare l1_lam{'ty; x. 'e['x]}
declare l1_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}
declare l1_nil
declare l1_cons{'a; 'rest}
declare l1_ret{'a}
declare l1_let{'ty; 'e1; x. 'e2['x]}
declare l1_eff{'ty; 'o; 'args; x. 'e['x]}
declare l1_app{'a1; 'a2}
declare l1_if{'a; 'e1; 'e2}
declare l1_add
declare l1_sub
declare l1_mul
declare l1_lt
declare l1_le
declare l1_eq
declare l1_and
declare l1_or
declare l1_not
declare arrow_op
declare int_op
declare bool_op
declare num_z_op
declare num_b0_op
declare num_b1_op
declare num_neg_op
declare true_op
declare false_op
declare prim_op
declare lam_op
declare fix_op
declare nil_op
declare cons_op
declare ret_op
declare let_op
declare eff_op
declare app_op
declare if_op
declare add_op
declare sub_op
declare mul_op
declare lt_op
declare le_op
declare eq_op
declare and_op
declare or_op
declare not_op
declare core_ops
declare sig_b{'s}
declare sig_p{'s}
declare sig_o{'s}
declare Sig
declare sig_ops{'s}
declare L1Lang{'s}
declare sig1
