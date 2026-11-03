(* O95 VIR L1, the MetaPRL arm: the terms, display forms, and K1-K5. *)
extends Virl1_sig
extends Virl1_bridge
extends Itt_hoas_bterm_wf
extends Itt_hoas_sequent_term_wf
extends Itt_hoas_normalize
extends Virl1_vars

declare ty_int
declare ty_bool
declare ty_arrow{'t1; 't2}
declare num_z
declare num_b0{'n}
declare num_b1{'n}
declare num_neg{'n}
declare a_true
declare a_false
declare args_nil
declare args_cons{'a; 'r}
declare a_prim{'p; 'args}
declare a_lam{'ty; x. 'e['x]}
declare a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}
declare e_ret{'a}
declare e_let{'ty; 'e1; x. 'e2['x]}
declare e_eff{'ty; 'o; 'args; x. 'e['x]}
declare e_app{'a1; 'a2}
declare e_if{'a; 'e1; 'e2}
declare a_prim2{'p; 'a1; 'a2}
declare a_prim1{'p; 'a1}
declare lit0
declare lit1
declare lit2
declare lit3
declare lit4
declare lit5
declare lit7
declare lit8
declare lit10
declare lit40
declare k1
declare k2
declare k3
declare k4
declare k5
