(*
 * O95 VIR L1, the MetaPRL arm: the variable-occurrence family for reflected
 * binders, bind{n; l. hd{tl^i{l}}} for i = 0..7 (well-formedness and depth),
 * as normalizeBTermC leaves them when it closes a program's binders.  The
 * statements and proofs are the router arm's virp_base family (O95 steps 1-2,
 * 2026-11-02), on the library's bind_trivial_wf; VIR-side.
 *)
extends Itt_hoas_bterm
extends Itt_hoas_bterm_wf
extends Itt_hoas_sequent_term_wf

open Basic_tactics

interactive bindn_var0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n > 0 } -->
   sequent { <H> >- bind{'n; l. hd{'l}} in BTerm }

interactive bindn_var0_depth {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n > 0 } -->
   sequent { <H> >- 'n = bdepth{bind{'n; l. hd{'l}}} in int }

interactive bindn_var1_wf {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n > 1 } -->
   sequent { <H> >- bind{'n; l. hd{tl{'l}}} in BTerm }

interactive bindn_var1_depth {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n > 1 } -->
   sequent { <H> >- 'n = bdepth{bind{'n; l. hd{tl{'l}}}} in int }

interactive bindn_var2_wf {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n > 2 } -->
   sequent { <H> >- bind{'n; l. hd{tl{tl{'l}}}} in BTerm }

interactive bindn_var2_depth {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n > 2 } -->
   sequent { <H> >- 'n = bdepth{bind{'n; l. hd{tl{tl{'l}}}}} in int }

interactive bindn_var3_wf {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n > 3 } -->
   sequent { <H> >- bind{'n; l. hd{tl{tl{tl{'l}}}}} in BTerm }

interactive bindn_var3_depth {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n > 3 } -->
   sequent { <H> >- 'n = bdepth{bind{'n; l. hd{tl{tl{tl{'l}}}}}} in int }

interactive bindn_var4_wf {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n > 4 } -->
   sequent { <H> >- bind{'n; l. hd{tl{tl{tl{tl{'l}}}}}} in BTerm }

interactive bindn_var4_depth {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n > 4 } -->
   sequent { <H> >- 'n = bdepth{bind{'n; l. hd{tl{tl{tl{tl{'l}}}}}}} in int }

interactive bindn_var5_wf {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n > 5 } -->
   sequent { <H> >- bind{'n; l. hd{tl{tl{tl{tl{tl{'l}}}}}}} in BTerm }

interactive bindn_var5_depth {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n > 5 } -->
   sequent { <H> >- 'n = bdepth{bind{'n; l. hd{tl{tl{tl{tl{tl{'l}}}}}}}} in int }

interactive bindn_var6_wf {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n > 6 } -->
   sequent { <H> >- bind{'n; l. hd{tl{tl{tl{tl{tl{tl{'l}}}}}}}} in BTerm }

interactive bindn_var6_depth {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n > 6 } -->
   sequent { <H> >- 'n = bdepth{bind{'n; l. hd{tl{tl{tl{tl{tl{tl{'l}}}}}}}}} in int }

interactive bindn_var7_wf {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n > 7 } -->
   sequent { <H> >- bind{'n; l. hd{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}}} in BTerm }

interactive bindn_var7_depth {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n > 7 } -->
   sequent { <H> >- 'n = bdepth{bind{'n; l. hd{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}}}} in int }
