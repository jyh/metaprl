(* O95 VIR L4, the MetaPRL arm: Sigma4 and the two L4 languages. *)
extends Virl2_sig

declare l4_lock
declare l4_newlock
declare l4_acquire
declare l4_release
declare l4_lockv{'l}
declare l4_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e}

declare lock_op
declare newlock_op
declare acquire_op
declare release_op
declare lockv_op
declare par_op
declare sig4
declare l4src_ops
declare l4run_ops
declare L4Src
declare L4Run
