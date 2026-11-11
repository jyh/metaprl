(*
 * O95 VIR L4, the MetaPRL arm: Q6a, no data race in one typed configuration (DECLARATIONS-L4 2026-11-10 16:28, 968ccd307,
 * declared before any of it was built).  The configuration typing is tc4 of unval4{e} (every capv node read as the cvar node
 * with the same child) and nothing else; nacc4 = the in-bounds addresses of the next load/store actions; race4 = two sides of
 * one par (at an evaluation position) with a common such address.
 *)
extends Virl4_tc4t

open Basic_tactics
open Itt_squiggle

define unfold_unval4 : unval4{'t} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. 't; d, op, st.
      ifthenelse{is_same_op{'op; capv_op}; mk_bterm{'d; cvar_op; 'st}; mk_bterm{'d; 'op; map{x. 'f 'x; 'st}}}}}} 't

(* The in-bounds address of a load/store whose evaluated arguments are vs, as a list of at most one address. *)
(* Total (amendment 2026-11-10 19:3x): fewer than two values give nil, as the 16:28 text reads it; hd{nil} is undefined. *)
define unfold_nacc_at : nacc_at{'vs; 's} <-->
   list_ind{'vs; nil; c, r, g1. list_ind{'r; nil; j, r2, g2.
      decide{capbase{'c}; p. ifthenelse{band{is_num{'j}; inb{'s; 'p; vdec{'j}}}; ('p +@ vdec{'j}) :: nil; nil}; x. nil}}}

define unfold_nacc4 : nacc4{'e; 's} <-->
   fix{f. lambda{e. dest_bterm{'e; l, r. nil; d, op, st.
      ifthenelse{is_same_op{'op; let_op}; 'f hd{tl{'st}};
      ifthenelse{is_same_op{'op; par_op}; append{'f hd{tl{tl{'st}}}; 'f hd{tl{tl{tl{'st}}}}};
      ifthenelse{is_same_op{'op; eff_op};
         dest_bterm{hd{tl{'st}}; l2, r2. nil; d2, o, st2.
            ifthenelse{bor{is_same_op{'o; load_op}; is_same_op{'o; store_op}};
               decide{argev4{hd{tl{tl{'st}}}}; vs. nacc_at{'vs; 's}; x. nil}; nil}};
      nil}}}}}} 'e

define unfold_lcommon : lcommon{'l1; 'l2} <--> list_ind{'l1; bfalse; h, t, r. bor{lmem{'h; 'l2}; 'r}}

define unfold_race4 : race4{'c} <-->
   fix{g. lambda{c. spread{'c; e, sk. dest_bterm{'e; l, r. bfalse; d, op, st.
      ifthenelse{is_same_op{'op; let_op}; 'g (hd{tl{'st}}, 'sk);
      ifthenelse{is_same_op{'op; par_op};
         bor{lcommon{nacc4{hd{tl{tl{'st}}}; fst{'sk}}; nacc4{hd{tl{tl{tl{'st}}}}; fst{'sk}}};
             bor{'g (hd{tl{tl{'st}}}, 'sk); 'g (hd{tl{tl{tl{'st}}}}, 'sk)}};
      bfalse}}}}}} 'c
