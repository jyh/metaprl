(* O95 VIR L5, the MetaPRL arm: the G5 routines as closed |-5 terms (LV7). *)
extends Virl5_typing
extends Virl2_sems

declare l5ix{'i; 't}
declare l5_fill_loop{'i; 'n; 'v}
declare l5_fill
declare l5_scan_loop{'i; 'n; 'v}
declare l5_scan
declare l5_compare_loop{'i; 'j; 'n}
declare l5_compare
declare l5_copy_loop{'i; 'j; 'n}
declare l5_copy
declare l5_copy_self_loop{'i; 'j; 'n}
declare l5_copy_self
declare l5_divk
declare l5_pow2
declare l5_cellf{'pos}
declare l5_bitf{'pos}
declare l5_bits_loop{'cellf; 'bitf; 'pw2; 'w}
declare l5_bits
