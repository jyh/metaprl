(* O95 VIR L5, the MetaPRL arm: the syntax of L1' (DECLARATIONS-L5 G1, A1). *)
extends Virl2_sig
extends Virl1_syntax

declare l5_arrow5{'t1; 'k; 't2}
declare l5_lam1{'t1; 't2; x, d1. 'e}
declare l5_lam2{'t1; 't2; x, d1, d2. 'e}
declare l5_fix1{'t1; 't2; f, x, d1. 'e}
declare l5_fix2{'t1; 't2; f, x, d1, d2. 'e}
declare l5_retl{'a; 'ds}
declare l5_call1{'t2; 'f; 'a; 'c1; x, c1. 'e}
declare l5_call2{'t2; 'f; 'a; 'c1; 'c2; x, c1, c2. 'e}
declare l5_lent{'t; 'k}
declare arrow5_op
declare lam1_op
declare lam2_op
declare fix1_op
declare fix2_op
declare retl_op
declare call1_op
declare call2_op
declare lent_op
declare ty_arrow5{'t1; 'k; 't2}
declare ty_lent{'t; 'k}
declare e_lam1{'t1; 't2; x, d1. 'e['x; 'd1]}
declare e_lam2{'t1; 't2; x, d1, d2. 'e['x; 'd1; 'd2]}
declare e_fix1{'t1; 't2; f, x, d1. 'e['f; 'x; 'd1]}
declare e_fix2{'t1; 't2; f, x, d1, d2. 'e['f; 'x; 'd1; 'd2]}
declare e_retl{'a; 'ds}
declare e_call1{'t2; 'f; 'a; 'c1; x, y1. 'e['x; 'y1]}
declare e_call2{'t2; 'f; 'a; 'c1; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}
declare l5new_ops
declare l5src_ops
declare l5run_ops
declare L5Src
declare L5Run
