(*
 * O95 VIR L4, the MetaPRL arm: CE's typing half (F9; DECLARATIONS F16 and its amendments of 2026-11-08), the MAIN
 * statement tc4m ~ tc2m.  Its induction takes virl2_sems's shape (tc2m ~ tc2r): raw bterm induction, source tokens,
 * and a boolean condition on the instance.  sems's condition is capv-free (cvf); here it is l2ok: no L4-only operator
 * (is_l4op) and no lock_op anywhere.  This first slice ports sems's cvf lemmas to l2ok; virl2_sems is not edited.
 *)
extends Virl4_cet

open Basic_tactics

(* No runtime capability occurs in t. *)
define unfold_l2ok : l2ok{'t} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      ifthenelse{bor{is_l4op{'op}; is_same_op{'op; lock_op}}; bfalse;
         list_ind{map{x. 'f 'x; 'st}; btrue; h, tl, r. band{'h; 'r}}}}}} 't

interactive l2ok_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l2ok{'t} in bool }

interactive l2ok_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l2ok{'t} in bool }

(* A l2ok node's children are l2ok. *)
interactive l2ok_kids_aux :
   sequent { <H> >- all st: list{BTerm}. ("assert"{list_ind{map{x. l2ok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} =>
      all_list{'st; c. "assert"{l2ok{'c}}}) }

interactive l2ok_kids :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- "assert"{list_ind{map{x. l2ok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} } -->
   sequent { <H> >- all_list{'st; c. "assert"{l2ok{'c}}} }

(* Binding keeps l2okness (the substitution of a variable by a token reaches bind{r; token}). *)
define unfold_l2okB : l2okB{'c} <--> l2ok{bind{x. 'c}} = l2ok{'c} in bool

interactive l2okB_map_aux :
   sequent { <H> >- all st: list{BTerm}. (all_list{'st; c. l2okB{'c}} =>
      map{x. l2ok{'x}; bind_list{'st}} = map{x. l2ok{'x}; 'st} in list{bool}) }

interactive l2ok_bind_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l2okB{'t} }

interactive l2ok_bind_sq :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l2ok{bind{x. 't}} ~ l2ok{'t} }

interactive l2ok_bindn :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l2ok{bind{'n; 't}} ~ l2ok{'t} }

(* Instantiating outer binders by l2ok closed terms keeps a l2ok term l2ok. *)
interactive l2ok_substl_kids :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all st: list{BTerm}. all sh: list{nat}. all d: nat. (length{'s} <= 'd =>
      (all2{'sh; 'st; x, y. ('d +@ 'x) = bdepth{'y} in int} =>
      (all_list{'st; c. (length{'s} <= bdepth{'c} => ("assert"{l2ok{'c}} => l2ok{substl{'c; 's}} = btrue in bool))} =>
      (all_list{'st; c. "assert"{l2ok{'c}}} =>
      list_ind{map{x. l2ok{'x}; map{y. substl{'y; 's}; 'st}}; btrue; h, tl, r. band{'h; 'r}} = btrue in bool)))) }

interactive l2ok_substl_aux :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all_list{'s; y. "assert"{l2ok{'y}}} } -->
   sequent { <H> >- all x: BTerm. (length{'s} <= bdepth{'x} => ("assert"{l2ok{'x}} => l2ok{substl{'x; 's}} = btrue in bool)) }

(* One closed l2ok instantiation (the motive's token cases). *)
interactive l2ok_subst :
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- 1 <= bdepth{'t} } -->
   sequent { <H> >- "assert"{l2ok{'t}} } -->
   sequent { <H> >- "assert"{l2ok{'v}} } -->
   sequent { <H> >- l2ok{subst{'t; 'v}} = btrue in bool }

(* Numerals are l2ok (a capability name token carries one). *)
interactive l2ok_numz :
   sequent { <H> >- "assert"{l2ok{num_z}} }

interactive l2ok_b0 :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- "assert"{l2ok{'t}} } -->
   sequent { <H> >- "assert"{l2ok{num_b0{'t}}} }

interactive l2ok_b1 :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- "assert"{l2ok{'t}} } -->
   sequent { <H> >- "assert"{l2ok{num_b1{'t}}} }

interactive l2ok_neg :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- "assert"{l2ok{'t}} } -->
   sequent { <H> >- "assert"{l2ok{num_neg{'t}}} }

interactive l2ok_vencn :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- l2ok{vencn{'n}} = btrue in bool }

interactive l2ok_venc :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- "assert"{l2ok{venc{'i}}} }

(* Source tokens are l2ok (a type token when its type is). *)
interactive l2ok_tokS_tvar :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- "assert"{l2ok{'T}} } -->
   sequent { <H> >- "assert"{l2ok{tokS{inl{'T}}}} }

interactive l2ok_tokS_cvar :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- "assert"{l2ok{tokS{inr{'k}}}} }

(* The fix branch's first token is an arrow type over two l2ok kids. *)
interactive l2ok_arrow :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   sequent { <H> >- "assert"{l2ok{'a}} } -->
   sequent { <H> >- "assert"{l2ok{'b}} } -->
   sequent { <H> >- "assert"{l2ok{ty_arrow{'a; 'b}}} }

interactive l2ok_tyint :
   sequent { <H> >- "assert"{l2ok{ty_int}} }

interactive l2ok_tyunit :
   sequent { <H> >- "assert"{l2ok{ty_unit}} }

interactive ce_tokS0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} + int } -->
   sequent { <H> >- tokS{'y} in BTerm{0} }

interactive ce_toksS0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l in list{BTerm{0} + int} } -->
   sequent { <H> >- map{y. tokS{'y}; 'l} in list{BTerm{0}} }

interactive ce_substl_tokS0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- bdepth{'x} = length{'tau} in int } -->
   sequent { <H> >- substl{'x; map{y. tokS{'y}; 'tau}} in BTerm{0} }

(* The motive: on t with all its outer binders instantiated by SOURCE tokens, when the instance is
   l2ok, the runtime checker computes what tc4m computes, for every mode, counter and name list.
   The conclusion is a squiggle and never an antecedent (a squiggle is a Type only when it holds). *)
define unfold_ceP : ceP{'t} <-->
   all tau: list{BTerm{0} + int}. (length{'tau} = bdepth{'t} in int =>
      (l2ok{substl{'t; map{y. tokS{'y}; 'tau}}} = btrue in bool =>
      all m: bool. all n: int. all dl: list{int}.
         tc4m{'m; 'n; 'dl; substl{'t; map{y. tokS{'y}; 'tau}}} ~ tc2m{'m; 'n; 'dl; substl{'t; map{y. tokS{'y}; 'tau}}}))

(* The two checkers agree on a source token. *)
interactive ce_tok :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + int } -->
   sequent { <H> >- tc4m{'m; 'n; 'dl; tokS{'y}} ~ tc2m{'m; 'n; 'dl; tokS{'y}} }

interactive ceP_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- ceP{var{'l; 'r}} }

(* The prim branch's two bodies (prestP/pargP's), tc4m against tc2m, on l2ok source instances. *)
define unfold_ceRest : ceRest{'t} <-->
   all tau: list{BTerm{0} + int}. (length{'tau} = bdepth{'t} in int =>
      (l2ok{substl{'t; map{y. tokS{'y}; 'tau}}} = btrue in bool =>
      all p: Operator. all t1: BTerm{0}. all n: int.
         dest_bterm{substl{'t; map{y. tokS{'y}; 'tau}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc4m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} ~
         dest_bterm{substl{'t; map{y. tokS{'y}; 'tau}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}}))

define unfold_ceArg : ceArg{'t} <-->
   all tau: list{BTerm{0} + int}. (length{'tau} = bdepth{'t} in int =>
      (l2ok{substl{'t; map{y. tokS{'y}; 'tau}}} = btrue in bool =>
      all p: Operator. all n: int.
         dest_bterm{substl{'t; map{y. tokS{'y}; 'tau}}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc4m{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc4m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} ~
         dest_bterm{substl{'t; map{y. tokS{'y}; 'tau}}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}}))

interactive ceRest_tok :
   [wf] sequent { <H> >- 'y in BTerm{0} + int } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- dest_bterm{tokS{'y}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc4m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} ~
         dest_bterm{tokS{'y}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} }

interactive ceArg_tok :
   [wf] sequent { <H> >- 'y in BTerm{0} + int } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- dest_bterm{tokS{'y}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc4m{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc4m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} ~
         dest_bterm{tokS{'y}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} }

interactive ceRest_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- ceRest{var{'l; 'r}} }

interactive ceArg_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- ceArg{var{'l; 'r}} }

(* The eff branch's argument list (effaP's body), tc4m against tc2m, on l2ok source instances. *)
define unfold_ceEffa : ceEffa{'t} <-->
   all tau: list{BTerm{0} + int}. (length{'tau} = bdepth{'t} in int =>
      (l2ok{substl{'t; map{y. tokS{'y}; 'tau}}} = btrue in bool =>
      all n: int. all k: nat.
         decide{Virl2_typing!argl{substl{'t; map{y. tokS{'y}; 'tau}}}; xs. ifthenelse{lt_bool{'k; length{'xs}}; tc4m{bfalse; 'n; nil; nth{'xs; 'k}}; inr{it}}; x. inr{it}} ~
         decide{Virl2_typing!argl{substl{'t; map{y. tokS{'y}; 'tau}}}; xs. ifthenelse{lt_bool{'k; length{'xs}}; tc2m{bfalse; 'n; nil; nth{'xs; 'k}}; inr{it}}; x. inr{it}}))

interactive ceEffa_tok :
   [wf] sequent { <H> >- 'y in BTerm{0} + int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- decide{Virl2_typing!argl{tokS{'y}}; xs. ifthenelse{lt_bool{'k; length{'xs}}; tc4m{bfalse; 'n; nil; nth{'xs; 'k}}; inr{it}}; x. inr{it}} ~
         decide{Virl2_typing!argl{tokS{'y}}; xs. ifthenelse{lt_bool{'k; length{'xs}}; tc2m{bfalse; 'n; nil; nth{'xs; 'k}}; inr{it}}; x. inr{it}} }

interactive ceEffa_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- ceEffa{var{'l; 'r}} }

interactive_rw ce_decide_decide_c :
   ('X in list{BTerm} + unit) -->
   decide{decide{'X; u. inl{'f['u]}; v. inr{it}}; a. 'A['a]; b. 'B} <--> decide{'X; u. 'A['f['u]]; v. 'B}

(* The argument list of a l2ok term is l2ok (eff's name reader reads its head). *)
interactive l2ok_argl_aux :
   sequent { <H> >- all t: BTerm. ("assert"{l2ok{'t}} =>
      decide{Virl2_typing!argl{'t}; xs. list_ind{map{x. l2ok{'x}; 'xs}; btrue; h, tl, r. band{'h; 'r}}; x. btrue} = btrue in bool) }

(* The head of a mapped list. *)
interactive ce_hd_map_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 1 <= length{'st} } -->
   sequent { <H> >- hd{map{x. 'f['x]; 'st}} ~ 'f[hd{'st}] }

(* A kid's motive at the node's own instance (the node's depth equals the kid's: shape position 0). *)
interactive ce_inst0 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- ceP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} in int } -->
   sequent { <H> >- l2ok{substl{'c; map{y. tokS{'y}; 'tau}}} = btrue in bool } -->
   sequent { <H> >- tc4m{'m; 'n; 'dl; substl{'c; map{y. tokS{'y}; 'tau}}} ~ tc2m{'m; 'n; 'dl; substl{'c; map{y. tokS{'y}; 'tau}}} }

(* The second element of a mapped list. *)
interactive ce_hd_tl_map_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 2 <= length{'st} } -->
   sequent { <H> >- hd{tl{map{x. 'f['x]; 'st}}} ~ 'f[hd{tl{'st}}] }

(* A kid's prim-tail motive at the node's own instance. *)
interactive ceRest_inst0 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- ceRest{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} in int } -->
   sequent { <H> >- l2ok{substl{'c; map{y. tokS{'y}; 'tau}}} = btrue in bool } -->
   sequent { <H> >- dest_bterm{substl{'c; map{y. tokS{'y}; 'tau}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc4m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} ~
         dest_bterm{substl{'c; map{y. tokS{'y}; 'tau}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
         ifthenelse{is_same_op{'c2; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} }

(* Squiggle congruence of a case split through its left branch, the branch variable typed. *)
interactive ce_decide_sq_br :
   [wf] sequent { <H> >- 'X in list{BTerm} + unit } -->
   sequent { <H>; xs: list{BTerm} >- 'G['xs] ~ 'G2['xs] } -->
   sequent { <H> >- decide{'X; xs. 'G['xs]; x. 'C['x]} ~ decide{'X; xs. 'G2['xs]; x. 'C['x]} }

(* Past the head of a cons, by position. *)
interactive ce_nth_cons_pred :
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- 'k <> 0 } -->
   sequent { <H> >- nth{cons{'u; 'v}; 'k} ~ nth{'v; 'k -@ 1} }

interactive ce_lt_bool_pred :
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'm in int } -->
   sequent { <H> >- 'k <> 0 } -->
   sequent { <H> >- lt_bool{'k; 'm +@ 1} ~ lt_bool{'k -@ 1; 'm} }

(* Squiggle congruence through a case split (both branches, typed) and through a term destructor. *)
interactive ce_decide_sq_gen 'A 'B :
   [wf] sequent { <H> >- 'X in 'A + 'B } -->
   sequent { <H>; a: 'A >- 'F['a] ~ 'G['a] } -->
   sequent { <H>; b: 'B >- 'F2['b] ~ 'G2['b] } -->
   sequent { <H> >- decide{'X; a. 'F['a]; b. 'F2['b]} ~ decide{'X; a. 'G['a]; b. 'G2['b]} }

interactive ce_dest_sq_br :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H>; d: nat; o: Operator; s: list{BTerm} >- 'F['d; 'o; 's] ~ 'G['d; 'o; 's] } -->
   sequent { <H> >- dest_bterm{'t; l, r. 'V['l; 'r]; d, o, s. 'F['d; 'o; 's]} ~ dest_bterm{'t; l, r. 'V['l; 'r]; d, o, s. 'G['d; 'o; 's]} }

(* Source tokens as the checker writes them. *)
interactive_rw ce_tokS_tvar : a_tvar{'ty} <--> tokS{inl{'ty}}
interactive_rw ce_tokS_cvar : a_cvar{'k} <--> tokS{inr{'k}}

(* A kid's motive under one or two more binders, instantiated by source tokens. *)
interactive ce_inst1 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'y1 in BTerm{0} + int } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- ceP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 1 in int } -->
   sequent { <H> >- l2ok{subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y1}}} = btrue in bool } -->
   sequent { <H> >- tc4m{'m; 'n; 'dl; subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y1}}} ~ tc2m{'m; 'n; 'dl; subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y1}}} }

interactive ce_inst2 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'y1 in BTerm{0} + int } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + int } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- ceP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 2 in int } -->
   sequent { <H> >- l2ok{subst{subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y1}}; tokS{'y2}}} = btrue in bool } -->
   sequent { <H> >- tc4m{'m; 'n; 'dl; subst{subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y1}}; tokS{'y2}}} ~ tc2m{'m; 'n; 'dl; subst{subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y1}}; tokS{'y2}}} }

(* The l2ok antecedent of ce_inst1, from the kid's own instance and the token. *)
interactive ce_l2ok1 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + int } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 1 in int } -->
   sequent { <H> >- "assert"{l2ok{substl{'c; map{y. tokS{'y}; 'tau}}}} } -->
   sequent { <H> >- "assert"{l2ok{tokS{'y}}} } -->
   sequent { <H> >- l2ok{subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y}}} = btrue in bool }

interactive ce_hd_tl_tl_map_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 3 <= length{'st} } -->
   sequent { <H> >- hd{tl{tl{map{x. 'f['x]; 'st}}}} ~ 'f[hd{tl{tl{'st}}}] }

(* A kid's prim-argument motive at the node's own instance. *)
interactive ceArg_inst0 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- ceArg{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} in int } -->
   sequent { <H> >- l2ok{substl{'c; map{y. tokS{'y}; 'tau}}} = btrue in bool } -->
   sequent { <H> >- dest_bterm{substl{'c; map{y. tokS{'y}; 'tau}}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc4m{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc4m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} ~
         dest_bterm{substl{'c; map{y. tokS{'y}; 'tau}}; l2, r2. inr{it}; d2, c1, as1.
         ifthenelse{is_same_op{'c1; cons_op};
            decide{tc2m{bfalse; 'n; nil; hd{'as1}}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}};
            inr{it}}} }

(* A decide on a list-or-unit value, cased with the value's squiggle kept as a hypothesis
   (list{BTerm} + unit is sqsimple, so the case equation is a squiggle). *)
interactive ce_decide_sq_eqn :
   [wf] sequent { <H> >- 'X in list{BTerm} + unit } -->
   sequent { <H>; xs: list{BTerm}; e: 'X ~ inl{'xs} >- 'F['xs] ~ 'G['xs] } -->
   sequent { <H> >- decide{'X; xs. 'F['xs]; x. 'C['x]} ~ decide{'X; xs. 'G['xs]; x. 'C['x]} }

interactive ce_hd_tl_tl_tl_map_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 4 <= length{'st} } -->
   sequent { <H> >- hd{tl{tl{tl{map{x. 'f['x]; 'st}}}}} ~ 'f[hd{tl{tl{tl{'st}}}}] }

(* The eff branch's argument reads: squiggle twins of semt's effa_at / effa_b*, the argl case kept as a squiggle. *)
interactive ceeff_at 'A :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- 'k < length{'xs} } -->
   sequent { <H> >- decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'k; length{'ys}}; tc4m{bfalse; 'n; nil; nth{'ys; 'k}}; inr{it}}; x. inr{it}} ~ decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'k; length{'ys}}; tc2m{bfalse; 'n; nil; nth{'ys; 'k}}; inr{it}}; x. inr{it}} } -->
   sequent { <H> >- tc4m{bfalse; 'n; nil; nth{'xs; 'k}} ~ tc2m{bfalse; 'n; nil; nth{'xs; 'k}} }

interactive ceeff_b1 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 1}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc4m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} ~ decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} } -->
   sequent { <H> >- tc4m{bfalse; 'n; nil; hd{'xs}} ~ tc2m{bfalse; 'n; nil; hd{'xs}} }

interactive ceeff_b2 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 2}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc4m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} ~ decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} } -->
   sequent { <H> >- tc4m{bfalse; 'n; nil; hd{tl{'xs}}} ~ tc2m{bfalse; 'n; nil; hd{tl{'xs}}} }

interactive ceeff_b3a 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 3}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc4m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} ~ decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} } -->
   sequent { <H> >- tc4m{bfalse; 'n; nil; hd{tl{'xs}}} ~ tc2m{bfalse; 'n; nil; hd{tl{'xs}}} }

interactive ceeff_b3b 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 3}; 'b}} } -->
   sequent { <H> >- all nn: int. all kk: nat. decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc4m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} ~ decide{Virl2_typing!argl{'A}; ys. ifthenelse{lt_bool{'kk; length{'ys}}; tc2m{bfalse; 'nn; nil; nth{'ys; 'kk}}; inr{it}}; x. inr{it}} } -->
   sequent { <H> >- tc4m{bfalse; 'n; nil; hd{tl{tl{'xs}}}} ~ tc2m{bfalse; 'n; nil; hd{tl{tl{'xs}}}} }

(* ce_l2ok1 under a weaker depth premise (any depth past the instantiated binders). *)
interactive ce_l2ok1g :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + int } -->
   sequent { <H> >- length{'tau} +@ 1 <= bdepth{'c} } -->
   sequent { <H> >- "assert"{l2ok{substl{'c; map{y. tokS{'y}; 'tau}}}} } -->
   sequent { <H> >- "assert"{l2ok{tokS{'y}}} } -->
   sequent { <H> >- l2ok{subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y}}} = btrue in bool }

(* The l2ok antecedent of ce_inst2 (the fix branch: two tokens). *)
interactive ce_l2ok2 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + int} } -->
   [wf] sequent { <H> >- 'y1 in BTerm{0} + int } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + int } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 2 in int } -->
   sequent { <H> >- "assert"{l2ok{substl{'c; map{y. tokS{'y}; 'tau}}}} } -->
   sequent { <H> >- "assert"{l2ok{tokS{'y1}}} } -->
   sequent { <H> >- "assert"{l2ok{tokS{'y2}}} } -->
   sequent { <H> >- l2ok{subst{subst{substl{'c; map{y. tokS{'y}; 'tau}}; tokS{'y1}}; tokS{'y2}}} = btrue in bool }

(* The node case of the prim branch's tail body. *)
interactive ceRest_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. ceP{'c}} } -->
   sequent { <H> >- ceRest{mk_bterm{'d; 'op; 'st}} }

(* The node case of the prim branch's argument body. *)
interactive ceArg_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. ceP{'c}} } -->
   sequent { <H> >- all_list{'st; c. ceRest{'c}} } -->
   sequent { <H> >- ceArg{mk_bterm{'d; 'op; 'st}} }

(* The node case of the eff branch's argument-list body. *)
interactive ceEffa_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. ceP{'c}} } -->
   sequent { <H> >- all_list{'st; c. ceEffa{'c}} } -->
   sequent { <H> >- ceEffa{mk_bterm{'d; 'op; 'st}} }
