(*
 * O95 VIR L2, the MetaPRL arm: sem (Y5) part 3, LOCAL UNCOUNTED DRAFT.  On a term with no runtime
 * capability capv (a source term), the runtime checker tc2r computes what tc2m computes (tc2r_src).
 *)
extends Virl2_semt

open Basic_tactics

(* No runtime capability occurs in t. *)
define unfold_cvf : cvf{'t} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      ifthenelse{is_same_op{'op; capv_op}; bfalse;
         list_ind{map{x. 'f 'x; 'st}; btrue; h, tl, r. band{'h; 'r}}}}}} 't

(* The source tokens: a type token or a capability placeholder, never a runtime capability. *)
define unfold_tokS : tokS{'y} <--> decide{'y; ty. a_tvar{'ty}; k. a_cvar{'k}}

interactive cvf_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- cvf{'t} in bool }

interactive cvf_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- cvf{'t} in bool }

interactive tokS0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} + int } -->
   sequent { <H> >- tokS{'y} in BTerm{0} }

interactive toksS0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l in list{BTerm{0} + int} } -->
   sequent { <H> >- map{y. tokS{'y}; 'l} in list{BTerm{0}} }

interactive substl_tokS0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- bdepth{'x} = length{'tau} in int } -->
   sequent { <H> >- substl{'x; map{y. tokS{'y}; 'tau}} in BTerm{0} }

(* A capv-free node's children are capv-free. *)
interactive cvf_kids_aux :
   sequent { <H> >- all st: list{BTerm}. ("assert"{list_ind{map{x. cvf{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} =>
      all_list{'st; c. "assert"{cvf{'c}}}) }

interactive cvf_kids :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- "assert"{list_ind{map{x. cvf{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} } -->
   sequent { <H> >- all_list{'st; c. "assert"{cvf{'c}}} }

(* A disjunction over a list, read through the map of its test. *)
interactive_rw list_ind_bor_map :
   ('l in list) -->
   list_ind{'l; bfalse; h, t, r. bor{'g['h]; 'r}} <--> list_ind{map{x. 'g['x]; 'l}; bfalse; h, t, r. bor{'h; 'r}}

(* L2's occurrence test is a boolean (tc2m's name filter reads it). *)
interactive occ_aux :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- occ{'k; 't} in bool }

interactive occ_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- occ{'k; 't} in bool }

(* On a capv-free term, tc2m's occurrence test and tc2r's agree. *)
define unfold_occP : occP{'t} <--> all k: int. ("assert"{cvf{'t}} => occ{'k; 't} = occ2{'k; 't} in bool)

interactive bnot_sq :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- "assert"{bnot{'b}} } -->
   sequent { <H> >- 'b ~ bfalse }

interactive occ_map_aux :
   sequent { <H> >- all st: list{BTerm}. (all_list{'st; c. occP{'c}} => (all_list{'st; c. "assert"{cvf{'c}}} =>
      all k: int. map{x. occ{'k; 'x}; 'st} = map{x. occ2{'k; 'x}; 'st} in list{bool})) }

(* A capability placeholder's name read two ways: at the head, and through the list. *)
interactive cvar_occ_aux :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all st: list{BTerm}. (1 <= length{'st} =>
      ifthenelse{is_num{hd{'st}}; beq_int{vdec{hd{'st}}; 'k}; bfalse} =
      list_ind{'st; bfalse; h, tl, r. ifthenelse{is_num{'h}; beq_int{vdec{'h}; 'k}; bfalse}} in bool) }

interactive occ_occ2_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- occP{'t} }

interactive occ_occ2 :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{cvf{'t}} } -->
   sequent { <H> >- occ{'k; 't} ~ occ2{'k; 't} }

(* tc2m's name filters and tc2r's, one step of the list. *)
interactive_rw lfilt_cons : lfilt{'e; 'h :: 't} <--> ifthenelse{occ{'h; 'e}; 'h :: lfilt{'e; 't}; lfilt{'e; 't}}
interactive_rw lfiltn_cons : lfiltn{'e; 'h :: 't} <--> ifthenelse{occ{'h; 'e}; lfiltn{'e; 't}; 'h :: lfiltn{'e; 't}}
interactive_rw lfilt2_cons : lfilt2{'e; 'h :: 't} <--> ifthenelse{occ2{'h; 'e}; 'h :: lfilt2{'e; 't}; lfilt2{'e; 't}}
interactive_rw lfiltn2_cons : lfiltn2{'e; 'h :: 't} <--> ifthenelse{occ2{'h; 'e}; lfiltn2{'e; 't}; 'h :: lfiltn2{'e; 't}}

(* On a capv-free term, the name filters agree. *)
interactive lfilt_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- "assert"{cvf{'e}} } -->
   sequent { <H> >- all l: list{int}. lfilt{'e; 'l} ~ lfilt2{'e; 'l} }

interactive lfiltn_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- "assert"{cvf{'e}} } -->
   sequent { <H> >- all l: list{int}. lfiltn{'e; 'l} ~ lfiltn2{'e; 'l} }

interactive lfilt_lfilt2 :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'l in list{int} } -->
   sequent { <H> >- "assert"{cvf{'e}} } -->
   sequent { <H> >- lfilt{'e; 'l} ~ lfilt2{'e; 'l} }

interactive lfiltn_lfiltn2 :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'l in list{int} } -->
   sequent { <H> >- "assert"{cvf{'e}} } -->
   sequent { <H> >- lfiltn{'e; 'l} ~ lfiltn2{'e; 'l} }

(* On a capv-free term, the two name readers agree. *)
interactive cvar_dec_aux :
   sequent { <H> >- all st: list{BTerm}. (1 <= length{'st} =>
      decide{ifthenelse{is_num{hd{'st}}; inl{vdec{hd{'st}}}; inr{it}}; k. inl{'k}; x. inr{it}} ~
      ifthenelse{is_num{hd{'st}}; inl{vdec{hd{'st}}}; inr{it}}) }

interactive cn2_aux :
   sequent { <H> >- all c: BTerm. ("assert"{cvf{'c}} => cn2{'c} ~ cvar_name{'c}) }

interactive cn2_cvar_name :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- "assert"{cvf{'c}} } -->
   sequent { <H> >- cn2{'c} ~ cvar_name{'c} }

(* One binder over a term is a term (vir's chain does not extend Itt_hoas_bterm_wf). *)
interactive all2_map_aux :
   sequent { <H> >- all l2: list. all l1: list.
      all2{'l1; map{z. 'f['z]; 'l2}; x, y. 'P['x; 'y]} ~ all2{'l1; 'l2; x, y. 'P['x; 'f['y]]} }

interactive_rw all2_map :
   ('l2 in list) --> ('l1 in list) -->
   all2{'l1; map{z. 'f['z]; 'l2}; x, y. 'P['x; 'y]} <--> all2{'l1; 'l2; x, y. 'P['x; 'f['y]]}

interactive_rw bdepth_bind1 : bdepth{bind{z. 't}} <--> 1 +@ bdepth{'t}

interactive cs_shift_aux :
   sequent { <H> >- all st: list{BTerm}. all sh: list{int}. all d: nat.
      (all2{'sh; 'st; x, y. ('d +@ 'x) = bdepth{'y} in int} => all2{'sh; 'st; x, y. (('d +@ 1) +@ 'x) = (1 +@ bdepth{'y}) in int}) }

interactive bind1_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bind{x. 't} in BTerm }

interactive bind1_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bind{x. 't} in BTerm }

(* Binding keeps capv-freeness (the substitution of a variable by a token reaches bind{r; token}). *)
define unfold_cvfB : cvfB{'c} <--> cvf{bind{x. 'c}} = cvf{'c} in bool

interactive cvfB_map_aux :
   sequent { <H> >- all st: list{BTerm}. (all_list{'st; c. cvfB{'c}} =>
      map{x. cvf{'x}; bind_list{'st}} = map{x. cvf{'x}; 'st} in list{bool}) }

interactive cvf_bind_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- cvfB{'t} }

interactive cvf_bind_sq :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- cvf{bind{x. 't}} ~ cvf{'t} }

(* n binders over a term: a term, and capv-free when the term is. *)
interactive bindn_wf {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bind{'n; 't} in BTerm }

interactive cvf_bindn :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- cvf{bind{'n; 't}} ~ cvf{'t} }

(* Instantiating outer binders by capv-free closed terms keeps a capv-free term capv-free. *)
interactive cvf_substl_kids :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all st: list{BTerm}. all sh: list{nat}. all d: nat. (length{'s} <= 'd =>
      (all2{'sh; 'st; x, y. ('d +@ 'x) = bdepth{'y} in int} =>
      (all_list{'st; c. (length{'s} <= bdepth{'c} => ("assert"{cvf{'c}} => cvf{substl{'c; 's}} = btrue in bool))} =>
      (all_list{'st; c. "assert"{cvf{'c}}} =>
      list_ind{map{x. cvf{'x}; map{y. substl{'y; 's}; 'st}}; btrue; h, tl, r. band{'h; 'r}} = btrue in bool)))) }

interactive cvf_substl_aux :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all_list{'s; y. "assert"{cvf{'y}}} } -->
   sequent { <H> >- all x: BTerm. (length{'s} <= bdepth{'x} => ("assert"{cvf{'x}} => cvf{substl{'x; 's}} = btrue in bool)) }

(* One closed capv-free instantiation (the motive's token cases). *)
interactive cvf_subst :
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- 1 <= bdepth{'t} } -->
   sequent { <H> >- "assert"{cvf{'t}} } -->
   sequent { <H> >- "assert"{cvf{'v}} } -->
   sequent { <H> >- cvf{subst{'t; 'v}} = btrue in bool }

(* The motive: on t with all its outer binders instantiated by SOURCE tokens, when the instance is
   capv-free, the runtime checker computes what tc2m computes, for every mode, counter and name list.
   The conclusion is a squiggle and never an antecedent (a squiggle is a Type only when it holds). *)
define unfold_srcP : srcP{'t} <-->
   all tau: list{BTerm{0} + int}. (length{'tau} = bdepth{'t} in int =>
      (cvf{substl{'t; map{y. tokS{'y}; 'tau}}} = btrue in bool =>
      all m: bool. all n: int. all dl: list{int}.
         tc2m{'m; 'n; 'dl; substl{'t; map{y. tokS{'y}; 'tau}}} ~ tc2r{'m; 'n; 'dl; substl{'t; map{y. tokS{'y}; 'tau}}}))

(* The two checkers agree on a source token. *)
interactive src_tok :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + int } -->
   sequent { <H> >- tc2m{'m; 'n; 'dl; tokS{'y}} ~ tc2r{'m; 'n; 'dl; tokS{'y}} }

interactive srcP_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- srcP{var{'l; 'r}} }

(* The prim branch's two bodies (prestP/pargP's), tc2m against tc2r, on capv-free source instances. *)
define unfold_srcRest : srcRest{'t} <-->
   all tau: list{BTerm{0} + int}. (length{'tau} = bdepth{'t} in int =>
      (cvf{substl{'t; map{y. tokS{'y}; 'tau}}} = btrue in bool =>
      all p: Operator. all t1: BTerm{0}. all n: int.
         dest_bterm{substl{'t; map{y. tokS{'y}; 'tau}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} ~
         dest_bterm{substl{'t; map{y. tokS{'y}; 'tau}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc2r{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}}))

define unfold_srcArg : srcArg{'t} <-->
   all tau: list{BTerm{0} + int}. (length{'tau} = bdepth{'t} in int =>
      (cvf{substl{'t; map{y. tokS{'y}; 'tau}}} = btrue in bool =>
      all p: Operator. all n: int.
         dest_bterm{substl{'t; map{y. tokS{'y}; 'tau}}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} ~
         dest_bterm{substl{'t; map{y. tokS{'y}; 'tau}}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc2r{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc2r{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}}))

interactive srcRest_tok :
   [wf] sequent { <H> >- 'y in BTerm{0} + int } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- dest_bterm{tokS{'y}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} ~
         dest_bterm{tokS{'y}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc2r{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} }

interactive srcArg_tok :
   [wf] sequent { <H> >- 'y in BTerm{0} + int } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- dest_bterm{tokS{'y}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} ~
         dest_bterm{tokS{'y}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc2r{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc2r{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} }

interactive srcRest_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- srcRest{var{'l; 'r}} }

interactive srcArg_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- srcArg{var{'l; 'r}} }

(* The eff branch's argument list (effaP's body), tc2m against tc2r, on capv-free source instances. *)
define unfold_srcEffa : srcEffa{'t} <-->
   all tau: list{BTerm{0} + int}. (length{'tau} = bdepth{'t} in int =>
      (cvf{substl{'t; map{y. tokS{'y}; 'tau}}} = btrue in bool =>
      all n: int. all k: nat.
         decide{Virl2_typing!argl{substl{'t; map{y. tokS{'y}; 'tau}}}; xs. ifthenelse{lt_bool{'k; length{'xs}}; tc2m{bfalse; 'n; nil; nth{'xs; 'k}}; inr{it}}; x. inr{it}} ~
         decide{Virl2_typing!argl{substl{'t; map{y. tokS{'y}; 'tau}}}; xs. ifthenelse{lt_bool{'k; length{'xs}}; tc2r{bfalse; 'n; nil; nth{'xs; 'k}}; inr{it}}; x. inr{it}}))

interactive srcEffa_tok :
   [wf] sequent { <H> >- 'y in BTerm{0} + int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- decide{Virl2_typing!argl{tokS{'y}}; xs. ifthenelse{lt_bool{'k; length{'xs}}; tc2m{bfalse; 'n; nil; nth{'xs; 'k}}; inr{it}}; x. inr{it}} ~
         decide{Virl2_typing!argl{tokS{'y}}; xs. ifthenelse{lt_bool{'k; length{'xs}}; tc2r{bfalse; 'n; nil; nth{'xs; 'k}}; inr{it}}; x. inr{it}} }

interactive srcEffa_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- srcEffa{var{'l; 'r}} }

interactive_rw decide_decide_c :
   ('X in list{BTerm} + unit) -->
   decide{decide{'X; u. inl{'f['u]}; v. inr{it}}; a. 'A['a]; b. 'B} <--> decide{'X; u. 'A['f['u]]; v. 'B}

(* The argument list of a capv-free term is capv-free (eff's name reader reads its head). *)
interactive cvf_argl_aux :
   sequent { <H> >- all t: BTerm. ("assert"{cvf{'t}} =>
      decide{Virl2_typing!argl{'t}; xs. list_ind{map{x. cvf{'x}; 'xs}; btrue; h, tl, r. band{'h; 'r}}; x. btrue} = btrue in bool) }

(* The head of a mapped list. *)
interactive hd_map_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 1 <= length{'st} } -->
   sequent { <H> >- hd{map{x. 'f['x]; 'st}} ~ 'f[hd{'st}] }

(* A kid's motive at the node's own instance (the node's depth equals the kid's: shape position 0). *)
interactive src_inst0 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- srcP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} in int } -->
   sequent { <H> >- cvf{substl{'c; map{y. tokS{'y}; 'tau}}} = btrue in bool } -->
   sequent { <H> >- tc2m{'m; 'n; 'dl; substl{'c; map{y. tokS{'y}; 'tau}}} ~ tc2r{'m; 'n; 'dl; substl{'c; map{y. tokS{'y}; 'tau}}} }

(* The node case of the prim branch's tail body. *)
interactive srcRest_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. srcP{'c}} } -->
   sequent { <H> >- srcRest{mk_bterm{'d; 'op; 'st}} }

(* The second element of a mapped list. *)
interactive hd_tl_map_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 2 <= length{'st} } -->
   sequent { <H> >- hd{tl{map{x. 'f['x]; 'st}}} ~ 'f[hd{tl{'st}}] }

(* A kid's prim-tail motive at the node's own instance. *)
interactive srcRest_inst0 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- srcRest{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} in int } -->
   sequent { <H> >- cvf{substl{'c; map{y. tokS{'y}; 'tau}}} = btrue in bool } -->
   sequent { <H> >- dest_bterm{substl{'c; map{y. tokS{'y}; 'tau}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} ~
         dest_bterm{substl{'c; map{y. tokS{'y}; 'tau}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc2r{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} }

(* The node case of the prim branch's argument body. *)
interactive srcArg_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. srcP{'c}} } -->
   sequent { <H> >- all_list{'st; c. srcRest{'c}} } -->
   sequent { <H> >- srcArg{mk_bterm{'d; 'op; 'st}} }

(* Squiggle congruence of a case split through its left branch, the branch variable typed. *)
interactive decide_sq_br :
   [wf] sequent { <H> >- 'X in list{BTerm} + unit } -->
   sequent { <H>; xs: list{BTerm} >- 'G['xs] ~ 'G2['xs] } -->
   sequent { <H> >- decide{'X; xs. 'G['xs]; x. 'C['x]} ~ decide{'X; xs. 'G2['xs]; x. 'C['x]} }

(* Past the head of a cons, by position. *)
interactive nth_cons_pred :
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- 'k <> 0 } -->
   sequent { <H> >- nth{cons{'u; 'v}; 'k} ~ nth{'v; 'k -@ 1} }

interactive lt_bool_pred :
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'm in int } -->
   sequent { <H> >- 'k <> 0 } -->
   sequent { <H> >- lt_bool{'k; 'm +@ 1} ~ lt_bool{'k -@ 1; 'm} }

(* The node case of the eff branch's argument-list body. *)
interactive srcEffa_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. srcP{'c}} } -->
   sequent { <H> >- all_list{'st; c. srcEffa{'c}} } -->
   sequent { <H> >- srcEffa{mk_bterm{'d; 'op; 'st}} }

(* Squiggle congruence through a case split (both branches, typed) and through a term destructor. *)
interactive decide_sq_gen 'A 'B :
   [wf] sequent { <H> >- 'X in 'A + 'B } -->
   sequent { <H>; a: 'A >- 'F['a] ~ 'G['a] } -->
   sequent { <H>; b: 'B >- 'F2['b] ~ 'G2['b] } -->
   sequent { <H> >- decide{'X; a. 'F['a]; b. 'F2['b]} ~ decide{'X; a. 'G['a]; b. 'G2['b]} }

interactive dest_sq_br :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H>; d: nat; o: Operator; s: list{BTerm} >- 'F['d; 'o; 's] ~ 'G['d; 'o; 's] } -->
   sequent { <H> >- dest_bterm{'t; l, r. 'V['l; 'r]; d, o, s. 'F['d; 'o; 's]} ~ dest_bterm{'t; l, r. 'V['l; 'r]; d, o, s. 'G['d; 'o; 's]} }

(* Source tokens as the checker writes them. *)
interactive_rw tokS_tvar : a_tvar{'ty} <--> tokS{inl{'ty}}
interactive_rw tokS_cvar : a_cvar{'k} <--> tokS{inr{'k}}

(* Numerals are capv-free (a capability name token carries one). *)
interactive cvf_numz :
   sequent { <H> >- "assert"{cvf{num_z}} }

interactive cvf_b0 :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- "assert"{cvf{'t}} } -->
   sequent { <H> >- "assert"{cvf{num_b0{'t}}} }

interactive cvf_b1 :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- "assert"{cvf{'t}} } -->
   sequent { <H> >- "assert"{cvf{num_b1{'t}}} }

interactive cvf_neg :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- "assert"{cvf{'t}} } -->
   sequent { <H> >- "assert"{cvf{num_neg{'t}}} }

interactive cvf_vencn :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- cvf{vencn{'n}} = btrue in bool }

interactive cvf_venc :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- "assert"{cvf{venc{'i}}} }

(* Source tokens are capv-free (a type token when its type is). *)
interactive cvf_tokS_tvar :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- "assert"{cvf{'T}} } -->
   sequent { <H> >- "assert"{cvf{tokS{inl{'T}}}} }

interactive cvf_tokS_cvar :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- "assert"{cvf{tokS{inr{'k}}}} }

(* A kid's motive under one or two more binders, instantiated by source tokens. *)
interactive src_inst1 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'y1 in BTerm{0} + int } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- srcP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 1 in int } -->
   sequent { <H> >- cvf{subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y1}}} = btrue in bool } -->
   sequent { <H> >- tc2m{'m; 'n; 'dl; subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y1}}} ~ tc2r{'m; 'n; 'dl; subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y1}}} }

interactive src_inst2 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'y1 in BTerm{0} + int } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + int } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- srcP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 2 in int } -->
   sequent { <H> >- cvf{subst{subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y1}}; tokS{'y2}}} = btrue in bool } -->
   sequent { <H> >- tc2m{'m; 'n; 'dl; subst{subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y1}}; tokS{'y2}}} ~ tc2r{'m; 'n; 'dl; subst{subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y1}}; tokS{'y2}}} }

(* The cvf antecedent of src_inst1, from the kid's own instance and the token. *)
interactive src_cvf1 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + int } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 1 in int } -->
   sequent { <H> >- "assert"{cvf{substl{'c; map{y. tokS{'y}; 'tau}}}} } -->
   sequent { <H> >- "assert"{cvf{tokS{'y}}} } -->
   sequent { <H> >- cvf{subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y}}} = btrue in bool }

interactive hd_tl_tl_map_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 3 <= length{'st} } -->
   sequent { <H> >- hd{tl{tl{map{x. 'f['x]; 'st}}}} ~ 'f[hd{tl{tl{'st}}}] }

(* The fix branch's first token is an arrow type over two capv-free kids. *)
interactive cvf_arrow :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   sequent { <H> >- "assert"{cvf{'a}} } -->
   sequent { <H> >- "assert"{cvf{'b}} } -->
   sequent { <H> >- "assert"{cvf{ty_arrow{'a; 'b}}} }

(* A kid's prim-argument motive at the node's own instance. *)
interactive srcArg_inst0 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- srcArg{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} in int } -->
   sequent { <H> >- cvf{substl{'c; map{y. tokS{'y}; 'tau}}} = btrue in bool } -->
   sequent { <H> >- dest_bterm{substl{'c; map{y. tokS{'y}; 'tau}}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} ~
         dest_bterm{substl{'c; map{y. tokS{'y}; 'tau}}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc2r{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc2r{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} }

(* A decide on a list-or-unit value, cased with the value's squiggle kept as a hypothesis
   (list{BTerm} + unit is sqsimple, so the case equation is a squiggle). *)
interactive decide_sq_eqn :
   [wf] sequent { <H> >- 'X in list{BTerm} + unit } -->
   sequent { <H>; xs: list{BTerm}; e: 'X ~ inl{'xs} >- 'F['xs] ~ 'G['xs] } -->
   sequent { <H> >- decide{'X; xs. 'F['xs]; x. 'C['x]} ~ decide{'X; xs. 'G['xs]; x. 'C['x]} }

interactive hd_tl_tl_tl_map_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 4 <= length{'st} } -->
   sequent { <H> >- hd{tl{tl{tl{map{x. 'f['x]; 'st}}}}} ~ 'f[hd{tl{tl{tl{'st}}}}] }

interactive cvf_tyint :
   sequent { <H> >- "assert"{cvf{ty_int}} }

interactive cvf_tyunit :
   sequent { <H> >- "assert"{cvf{ty_unit}} }

(* The eff branch's argument reads: squiggle twins of semt's effa_at / effa_b*, the argl case kept as a squiggle. *)
interactive effsq_at 'A :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- 'k < length{'xs} } -->
   sequent { <H> >- decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'k; length{'ys}}; tc2m{bfalse; 'n; nil; nth{'ys; 'k}}; inr{it}}; x. inr{it}} ~ decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'k; length{'ys}}; tc2r{bfalse; 'n; nil; nth{'ys; 'k}}; inr{it}}; x. inr{it}} } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; nth{'xs; 'k}} ~ tc2r{bfalse; 'n; nil; nth{'xs; 'k}} }

interactive effsq_b1 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 1}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} ~ decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2r{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; hd{'xs}} ~ tc2r{bfalse; 'n; nil; hd{'xs}} }

interactive effsq_b2 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 2}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} ~ decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2r{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; hd{tl{'xs}}} ~ tc2r{bfalse; 'n; nil; hd{tl{'xs}}} }

interactive effsq_b3a 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 3}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} ~ decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2r{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; hd{tl{'xs}}} ~ tc2r{bfalse; 'n; nil; hd{tl{'xs}}} }

interactive effsq_b3b 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 3}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} ~ decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2r{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} } -->
   sequent { <H> >- tc2m{bfalse; 'n; nil; hd{tl{tl{'xs}}}} ~ tc2r{bfalse; 'n; nil; hd{tl{tl{'xs}}}} }

(* The eff branch's name read: on a capv-free argl argument the two name readers agree. *)
interactive effsq_name 'A :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   sequent { <H> >- "assert"{cvf{'A}} } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- 1 <= length{'xs} } -->
   sequent { <H> >- cn2{hd{'xs}} ~ cvar_name{hd{'xs}} }

(* src_cvf1 under a weaker depth premise (any depth past the instantiated binders). *)
interactive src_cvf1g :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + int } -->
   sequent { <H> >- length{'tau} +@ 1 <= bdepth{'c} } -->
   sequent { <H> >- "assert"{cvf{substl{'c; map{y. tokS{'y}; 'tau}}}} } -->
   sequent { <H> >- "assert"{cvf{tokS{'y}}} } -->
   sequent { <H> >- cvf{subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y}}} = btrue in bool }

(* The cvf antecedent of src_inst2 (the fix branch: two tokens). *)
interactive src_cvf2 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'y1 in BTerm{0} + int } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + int } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 2 in int } -->
   sequent { <H> >- "assert"{cvf{substl{'c; map{y. tokS{'y}; 'tau}}}} } -->
   sequent { <H> >- "assert"{cvf{tokS{'y1}}} } -->
   sequent { <H> >- "assert"{cvf{tokS{'y2}}} } -->
   sequent { <H> >- cvf{subst{subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y1}}; tokS{'y2}}} = btrue in bool }

(* The node case of the Tait induction for tc2r_src. *)
interactive srcP_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. srcP{'c}} } -->
   sequent { <H> >- all_list{'st; c. srcArg{'c}} } -->
   sequent { <H> >- all_list{'st; c. srcRest{'c}} } -->
   sequent { <H> >- all_list{'st; c. srcEffa{'c}} } -->
   sequent { <H> >- srcP{mk_bterm{'d; 'op; 'st}} }

(* The induction: all four motives at once. *)
interactive src_tait :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- srcP{'t} & srcArg{'t} & srcRest{'t} & srcEffa{'t} }

(* On a closed source term (no runtime capability), the runtime checker computes what the static checker computes. *)
interactive tc2r_src :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- cvf{'e} = btrue in bool } -->
   sequent { <H> >- tc2m{'m; 'n; 'dl; 'e} ~ tc2r{'m; 'n; 'dl; 'e} }

(* The consumer's form: the L2 checker's verdict on a source term is the runtime checker's. *)
interactive tc2r_src_inl :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- cvf{'e} = btrue in bool } -->
   sequent { <H> >- tc2{'n; 'dl; 'e} ~ inl{'tau} } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; 'e} ~ inl{'tau} }
