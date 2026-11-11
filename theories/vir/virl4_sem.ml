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

interactive q6_lfilt_mem_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- all l: list{int}. ("assert"{lmem{'x; lfilt{'e; 'l}}} => "assert"{lmem{'x; 'l}}) }

interactive q6_lfilt_occ_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- all l: list{int}. ("assert"{lmem{'x; lfilt{'e; 'l}}} => "assert"{occ{'x; 'e}}) }

interactive q6_lfilt_in_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- all l: list{int}. ("assert"{lmem{'x; 'l}} => "assert"{occ{'x; 'e}} => "assert"{lmem{'x; lfilt{'e; 'l}}}) }

interactive q6_dec_aux :
   sequent { <H> >- all i: int. all x: int + unit. ("assert"{decide{'x; n. band{le_bool{0; 'i}; lt_bool{'i; 'n}}; y. bfalse}} =>
      exst n: int. ('x = inl{'n} in int + unit & (0 <= 'i & 'i < 'n))) }

interactive q6_inb_elim :
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- "assert"{inb{'s; 'p; 'i}} } -->
   sequent { <H> >- exst n: int. (lget{st_r{'s}; 'p} = inl{'n} in int + unit & (0 <= 'i & 'i < 'n)) }

interactive q6_disj 's 'i 'j :
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'q in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- "assert"{inb{'s; 'p; 'i}} } -->
   sequent { <H> >- "assert"{inb{'s; 'q; 'j}} } -->
   sequent { <H> >- 'p +@ 'i = 'q +@ 'j in int } -->
   sequent { <H> >- 'p = 'q in int }
interactive q6same_op_sq :
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 'op ~ 'X }
interactive q6uv_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- unval4{'t} in BTerm{bdepth{'t}} }

interactive q6uv_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- unval4{'t} in BTerm }

interactive q6cs_unval :
   [wf] sequent { <H> >- 'bdepth in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'subterms in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'bdepth; shape{'op}; 'subterms} } -->
   sequent { <H> >- compatible_shapes{'bdepth; shape{'op}; map{x. unval4{'x}; 'subterms}} }

interactive q6_capb_hd :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- list_ind{'st; inr{it}; h, t, r. ifthenelse{is_num{'h}; inl{vdec{'h}}; inr{it}}} = inl{'p} in int + unit } -->
   sequent { <H> >- ifthenelse{is_num{hd{'st}}; inl{vdec{hd{'st}}}; inr{it}} = inl{'p} in int + unit }

interactive q6_atom_name :
   sequent { <H> >- all t: BTerm{0}. all k: int. all v: BTerm{0}. all p: int.
      (cvar_name{unval4{'t}} = inl{'k} in int + unit => aeval4{'t} = inl{'v} in BTerm{0} + unit =>
       capbase{'v} = inl{'p} in int + unit => 'k = 'p in int) }

interactive q6_dinv 'A 'B 'X 'r bind{y. 'F['y]} :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'B Type } -->
   [wf] sequent { <H> >- 'X in 'A + unit } -->
   [wf] sequent { <H>; y: 'A >- 'F['y] in 'B + unit } -->
   sequent { <H> >- decide{'X; y. 'F['y]; x. inr{it}} = inl{'r} in 'B + unit } -->
   sequent { <H>; y: 'A; u: 'X = inl{'y} in 'A + unit; v: 'F['y] = inl{'r} in 'B + unit >- 'C } -->
   sequent { <H> >- 'C }

interactive q6_hd_wf :
   [wf] sequent { <H> >- 'l in list{BTerm} } -->
   sequent { <H> >- 1 <= length{'l} } -->
   sequent { <H> >- hd{'l} in BTerm }

interactive q6_hdtl_wf :
   [wf] sequent { <H> >- 'l in list{BTerm} } -->
   sequent { <H> >- 2 <= length{'l} } -->
   sequent { <H> >- hd{tl{'l}} in BTerm }

interactive q6_dcons_wf :
   [wf] sequent { <H> >- 'X in list{BTerm{0}} + unit } -->
   [wf] sequent { <H> >- 'y in BTerm{0} } -->
   sequent { <H> >- decide{'X; vs. inl{'y :: 'vs}; x. inr{it}} in list{BTerm{0}} + unit }

interactive q6_args_name :
   sequent { <H> >- all al: BTerm{0}. all a: BTerm. all t: list{BTerm}. all v: BTerm{0}. all vt: list{BTerm{0}}. all k: int. all p: int.
      (Virl2_typing!argl{unval4{'al}} = inl{'a :: 't} in list{BTerm} + unit => argev4{'al} = inl{'v :: 'vt} in list{BTerm{0}} + unit =>
       cvar_name{'a} = inl{'k} in int + unit => capbase{'v} = inl{'p} in int + unit => 'k = 'p in int) }

interactive_rw q6_nacc_agree :
   nacc_at{'c :: 'j :: 'r; 's} <-->
   decide{capbase{hd{'c :: 'j :: 'r}}; p. ifthenelse{band{is_num{hd{tl{'c :: 'j :: 'r}}}; inb{'s; 'p; vdec{hd{tl{'c :: 'j :: 'r}}}}};
      ('p +@ vdec{hd{tl{'c :: 'j :: 'r}}}) :: nil; nil}; x. nil}

interactive q6_nacc_at_wf {| intro [] |} :
   [wf] sequent { <H> >- 'vs in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- nacc_at{'vs; 's} in list{int} }

interactive q6_nacc_dec :
   sequent { <H> >- all s: Store. all a: int. all j: BTerm. all x: int + unit.
      ("assert"{lmem{'a; decide{'x; p. ifthenelse{band{is_num{'j}; inb{'s; 'p; vdec{'j}}}; ('p +@ vdec{'j}) :: nil; nil}; y. nil}}} =>
       exst p: int. ('x = inl{'p} in int + unit & 'a = 'p +@ vdec{'j} in int & "assert"{inb{'s; 'p; vdec{'j}}})) }

interactive q6_nacc_cons :
   sequent { <H> >- all s: Store. all a: int. all vs: list{BTerm{0}}. ("assert"{lmem{'a; nacc_at{'vs; 's}}} =>
      exst c: BTerm{0}. exst j: BTerm{0}. exst r: list{BTerm{0}}. ('vs = 'c :: 'j :: 'r in list{BTerm{0}} &
         "assert"{lmem{'a; decide{capbase{'c}; p. ifthenelse{band{is_num{'j}; inb{'s; 'p; vdec{'j}}}; ('p +@ vdec{'j}) :: nil; nil}; y. nil}}})) }

interactive q6_nacc4_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bdepth{'t} = 0 in int => all s: Store. nacc4{'t; 's} in list{int} }

interactive q6_nacc4_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- nacc4{'t; 's} in list{int} }

interactive q6_lcommon_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l1 in list{int} } -->
   [wf] sequent { <H> >- 'l2 in list{int} } -->
   sequent { <H> >- lcommon{'l1; 'l2} in bool }

interactive q6_race4_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bdepth{'t} = 0 in int => all s: Store. all k: top. race4{('t, ('s, 'k))} in bool }

interactive q6uv0_wf :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- unval4{'t} in BTerm{0} }


interactive q6_argl0_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bdepth{'t} = 0 in int => Virl2_typing!argl{'t} in list{BTerm{0}} + unit }

interactive q6_argl0_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- Virl2_typing!argl{'t} in list{BTerm{0}} + unit }

interactive q6uv_cs_aux :
   sequent { <H> >- all d: nat. all st: list{BTerm}. all sh: list{nat}.
      (compatible_shapes{'d; 'sh; 'st} => compatible_shapes{'d; 'sh; map{x. unval4{'x}; 'st}}) }

interactive q6uv_compat :
   [wf] sequent { <H> >- 'bdepth in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'subterms in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'bdepth; shape{'op}; 'subterms} } -->
   sequent { <H> >- compatible_shapes{'bdepth; shape{'op}; map{x. unval4{'x}; 'subterms}} }

interactive q6uv_mk_sq :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- unval4{mk_bterm{'d; 'op; 'st}} ~
      ifthenelse{is_same_op{'op; capv_op}; mk_bterm{'d; cvar_op; 'st}; mk_bterm{'d; 'op; map{x. unval4{'x}; 'st}}} }

interactive q6_dec_lmem :
   sequent { <H> >- all s: Store. all a: int. all X: list{BTerm{0}} + unit.
      ("assert"{lmem{'a; decide{'X; vs. nacc_at{'vs; 's}; y. nil}}} =>
       exst vs: list{BTerm{0}}. ('X = inl{'vs} in list{BTerm{0}} + unit & "assert"{lmem{'a; nacc_at{'vs; 's}}})) }

interactive q6n_eff :
   sequent { <H> >- all F: (Operator -> list{BTerm{0}} -> BTerm{0} + unit). all dl: list{int}. all al: BTerm{0}. all s: Store. all T: BTerm{0}.
      all a: int. all x: BTerm.
      ((all o: Operator. all xs: list{BTerm{0}}. all T1: BTerm{0}. ("assert"{bor{is_same_op{'o; load_op}; is_same_op{'o; store_op}}} =>
          'F 'o 'xs = inl{'T1} in BTerm{0} + unit =>
          exst k: int. exst y: BTerm{0}. exst ys: list{BTerm{0}}. ('xs = 'y :: 'ys in list{BTerm{0}} & cvar_name{'y} = inl{'k} in int + unit &
             "assert"{lmem{'k; 'dl}}))) =>
       dest_bterm{unval4{'x}; l, r. inr{it}; d2, o, st2. decide{Virl2_typing!argl{unval4{'al}}; xs. 'F 'o 'xs; y. inr{it}}} = inl{'T} in BTerm{0} + unit =>
       "assert"{lmem{'a; dest_bterm{'x; l2, r2. nil; d2, o, st2.
          ifthenelse{bor{is_same_op{'o; load_op}; is_same_op{'o; store_op}}; decide{argev4{'al}; vs. nacc_at{'vs; 's}; y. nil}; nil}}}} =>
       exst p: int. exst i: int. ('a = 'p +@ 'i in int & "assert"{inb{'s; 'p; 'i}} & "assert"{lmem{'p; 'dl}})) }

interactive q6_hd0_wf :
   [wf] sequent { <H> >- 'l in list{BTerm{0}} } -->
   sequent { <H> >- 1 <= length{'l} } -->
   sequent { <H> >- hd{'l} in BTerm{0} }

interactive q6_hdtl0_wf :
   [wf] sequent { <H> >- 'l in list{BTerm{0}} } -->
   sequent { <H> >- 2 <= length{'l} } -->
   sequent { <H> >- hd{tl{'l}} in BTerm{0} }

interactive q6_hdtltl0_wf :
   [wf] sequent { <H> >- 'l in list{BTerm{0}} } -->
   sequent { <H> >- 3 <= length{'l} } -->
   sequent { <H> >- hd{tl{tl{'l}}} in BTerm{0} }

interactive q6_band_len 'b :
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'm in int } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- "assert"{band{beq_int{'l; 'm}; 'b}} } -->
   sequent { <H> >- 'l = 'm in int }

interactive q6_cons_eta :
   [wf] sequent { <H> >- 'xs in list{BTerm{0}} } -->
   sequent { <H> >- 1 <= length{'xs} } -->
   sequent { <H> >- 'xs = hd{'xs} :: tl{'xs} in list{BTerm{0}} }

interactive q6_eff_case 'bdepth 'op 'T 'n 'subterms :
   [wf] sequent { <H> >- 'bdepth in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'subterms in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- compatible_shapes{'bdepth; shape{'op}; 'subterms} } -->
   sequent { <H> >- 'bdepth = 0 in int } -->
   sequent { <H> >- "assert"{is_same_op{'op; eff_op}} } -->
   sequent { <H> >- tc4m{btrue; 'n; 'dl; unval4{mk_bterm{'bdepth; 'op; 'subterms}}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- "assert"{lmem{'a; dest_bterm{hd{tl{'subterms}}; l2, r2. nil; d2, o, st2.
      ifthenelse{bor{is_same_op{'o; load_op}; is_same_op{'o; store_op}}; decide{argev4{hd{tl{tl{'subterms}}}}; vs. nacc_at{'vs; 's}; y. nil}; nil}}}} } -->
   sequent { <H> >- exst p: int. exst i: int. ('a = 'p +@ 'i in int & "assert"{inb{'s; 'p; 'i}} & "assert"{lmem{'p; 'dl}}) }

interactive q6_tc_let 'bdepth 'op 'T :
   [wf] sequent { <H> >- 'bdepth in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'subterms in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- compatible_shapes{'bdepth; shape{'op}; 'subterms} } -->
   sequent { <H> >- 'bdepth = 0 in int } -->
   sequent { <H> >- "assert"{is_same_op{'op; let_op}} } -->
   sequent { <H> >- tc4m{btrue; 'n; 'dl; unval4{mk_bterm{'bdepth; 'op; 'subterms}}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- exst t1: BTerm{0}. tc4m{btrue; 'n +@ 1; lfilt{unval4{hd{tl{'subterms}}}; 'dl}; unval4{hd{tl{'subterms}}}} = inl{'t1} in BTerm{0} + unit }

interactive q6_hd_tl4_nth_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 5 <= length{'st} } -->
   sequent { <H> >- hd{tl{tl{tl{tl{'st}}}}} ~ nth{'st; 4} }

interactive q6_node_kidd4 'd 'op 'X 'k :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 'd = 0 in int } -->
   sequent { <H> >- 5 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 4} = 'k in int } -->
   sequent { <H> >- hd{tl{tl{tl{tl{'st}}}}} in BTerm{'k} }

interactive q6_hd_tl4_map_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 5 <= length{'st} } -->
   sequent { <H> >- hd{tl{tl{tl{tl{map{x. 'f['x]; 'st}}}}}} ~ 'f[hd{tl{tl{tl{tl{'st}}}}}] }

interactive q6_tc_par 'bdepth 'op 'T :
   [wf] sequent { <H> >- 'bdepth in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'subterms in list{BTerm} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- compatible_shapes{'bdepth; shape{'op}; 'subterms} } -->
   sequent { <H> >- 'bdepth = 0 in int } -->
   sequent { <H> >- "assert"{is_same_op{'op; par_op}} } -->
   sequent { <H> >- tc4m{btrue; 'n; 'dl; unval4{mk_bterm{'bdepth; 'op; 'subterms}}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- "assert"{is_nil{lfilt{unval4{hd{tl{tl{tl{'subterms}}}}}; lfilt{unval4{hd{tl{tl{'subterms}}}}; 'dl}}}} &
      ((exst t1: BTerm{0}. tc4m{btrue; 'n +@ 2; lfilt{unval4{hd{tl{tl{'subterms}}}}; 'dl}; unval4{hd{tl{tl{'subterms}}}}} = inl{'t1} in BTerm{0} + unit) &
       (exst t2: BTerm{0}. tc4m{btrue; 'n +@ 2; lfilt{unval4{hd{tl{tl{tl{'subterms}}}}}; 'dl}; unval4{hd{tl{tl{tl{'subterms}}}}}} = inl{'t2} in BTerm{0} + unit)) }

interactive q6_lmem_app :
   sequent { <H> >- all l1: list{int}. all l2: list{int}. all a: int.
      ("assert"{lmem{'a; append{'l1; 'l2}}} => ("assert"{lmem{'a; 'l1}} or "assert"{lmem{'a; 'l2}})) }

define unfold_q6nP : q6nP{'e} <-->
   all s: Store. all n: int. all dl: list{int}. all T: BTerm{0}.
      (tc4m{btrue; 'n; 'dl; unval4{'e}} = inl{'T} in BTerm{0} + unit =>
       all a: int. ("assert"{lmem{'a; nacc4{'e; 's}}} =>
          exst p: int. exst i: int. ('a = 'p +@ 'i in int & "assert"{inb{'s; 'p; 'i}} & "assert"{lmem{'p; 'dl}})))

interactive q6n_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- bdepth{'e} = 0 in int => q6nP{'e} }

interactive q6_lcommon_false :
   sequent { <H> >- all l1: list{int}. all l2: list{int}.
      ((all a: int. ("assert"{lmem{'a; 'l1}} => "not"{"assert"{lmem{'a; 'l2}}})) => lcommon{'l1; 'l2} = bfalse in bool) }

interactive q6_isnil_lmem :
   sequent { <H> >- all l: list{int}. all x: int. ("assert"{is_nil{'l}} => "assert"{lmem{'x; 'l}} => "false") }

interactive q6_par_nc 'dl 'm 't1 't2 :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'm in int } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 't2 in BTerm{0} } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- "assert"{is_nil{lfilt{unval4{'e2}; lfilt{unval4{'e1}; 'dl}}}} } -->
   sequent { <H> >- tc4m{btrue; 'm; lfilt{unval4{'e1}; 'dl}; unval4{'e1}} = inl{'t1} in BTerm{0} + unit } -->
   sequent { <H> >- tc4m{btrue; 'm; lfilt{unval4{'e2}; 'dl}; unval4{'e2}} = inl{'t2} in BTerm{0} + unit } -->
   sequent { <H> >- lcommon{nacc4{'e1; 's}; nacc4{'e2; 's}} = bfalse in bool }

(* Q6a, as declared. *)
define unfold_q6aP : q6aP{'e} <-->
   all s: Store. all k: top. all n: int. all dl: list{int}. all T: BTerm{0}.
      (tc4m{btrue; 'n; 'dl; unval4{'e}} = inl{'T} in BTerm{0} + unit => store_ok{'s} => race4{('e, ('s, 'k))} = bfalse in bool)

interactive q6a_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- bdepth{'e} = 0 in int => q6aP{'e} }

interactive q6a :
   sequent { <H> >- all e: BTerm{0}. q6aP{'e} }

(* Red control (declared 968ccd307): N2's shape at run time — a par whose two sides load the same capv cell. *)
define unfold_q6r_side : q6r_side <--> e_eff{ty_int; load_op; args_cons{capv{0}; args_cons{num_z; args_nil}}; y.
   e_eff{ty_cap; store_op; args_cons{capv{0}; args_cons{num_z; args_cons{a_prim{add_op; args_cons{'y; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; d. e_ret{'d}}}
define unfold_q6r_cfg : q6r_cfg <--> e_par{ty_cap; ty_cap; q6r_side; q6r_side; x1, x2.
   e_eff{ty_unit; free_op; args_cons{'x2; args_nil}; u1. e_eff{ty_unit; free_op; args_cons{'x1; args_nil}; u2. e_ret{num_z}}}}
define unfold_q6r_st : q6r_st <--> (((0, 0) :: nil), ((0, 1) :: nil))

interactive q6r_race :
   sequent { <H> >- race4{(q6r_cfg, (q6r_st, it))} = btrue in bool }

(* Closed terms under n vacuous binders: copies of virl4_trik's n1w_btn_aux/n1w_btn/n1w_btnb/n1w_dn (mojave's own, same arm), which virl4_sem does not extend. *)
interactive q6r_btn_aux :
   [wf] sequent { <H> >- 't in BTerm{0} } --> sequent { <H> >- all n: nat. bind{'n; l. 't} in BTerm{'n} }
interactive q6r_btn :
   [wf] sequent { <H> >- 't in BTerm{0} } --> [wf] sequent { <H> >- 'n in nat } --> sequent { <H> >- bind{'n; l. 't} in BTerm{'n} }
interactive q6r_btnb :
   [wf] sequent { <H> >- 't in BTerm{0} } --> [wf] sequent { <H> >- 'n in nat } --> sequent { <H> >- bind{'n; l. 't} in BTerm }
interactive q6r_dn :
   [wf] sequent { <H> >- 't in BTerm{0} } --> [wf] sequent { <H> >- 'n in nat } --> sequent { <H> >- 'n = bdepth{bind{'n; l. 't}} in int }

(* unval4 unfolded ONLY under occ (so a stepwise computation never opens a binder body occ does not read). *)
interactive_rw q6r_uv_occ : occ{'k; unval4{'t}} <-->
   occ{'k; fix{f. lambda{u. dest_bterm{'u; l, r. 'u; d, op, st.
      ifthenelse{is_same_op{'op; capv_op}; mk_bterm{'d; cvar_op; 'st}; mk_bterm{'d; 'op; map{x. 'f 'x; 'st}}}}}} 't}


interactive q6r_bt1 :
   [wf] sequent { <H> >- 't in BTerm{0} } --> sequent { <H> >- bind{1; l. 't} in BTerm{1} }
interactive q6r_bt1b :
   [wf] sequent { <H> >- 't in BTerm{0} } --> sequent { <H> >- bind{1; l. 't} in BTerm }
interactive q6r_d1 :
   [wf] sequent { <H> >- 't in BTerm{0} } --> sequent { <H> >- 1 = bdepth{bind{1; l. 't}} in int }
interactive q6r_side_wf0 : sequent { <H> >- q6r_side in BTerm{0} }
interactive q6r_cfg_wf0 : sequent { <H> >- q6r_cfg in BTerm{0} }

interactive q6r_side_wf {| intro [] |} : sequent { <H> >- q6r_side in BTerm }
interactive q6r_body_wf {| intro [] |} : sequent { <H> >- bind{x1. bind{x2. e_eff{ty_unit; free_op; args_cons{'x2; args_nil}; u1. e_eff{ty_unit; free_op; args_cons{'x1; args_nil}; u2. e_ret{num_z}}}}} in BTerm }
interactive q6r_cmp_par : sequent { <H> >- compatible_shapes{0; shape{par_op}; ty_cap :: ty_cap :: q6r_side :: q6r_side :: bind{x1. bind{x2. e_eff{ty_unit; free_op; args_cons{'x2; args_nil}; u1. e_eff{ty_unit; free_op; args_cons{'x1; args_nil}; u2. e_ret{num_z}}}}} :: nil} }

interactive q6r_uvl_par : sequent { <H> >- unval4{ty_cap} :: unval4{ty_cap} :: unval4{q6r_side} :: unval4{q6r_side} :: unval4{bind{x1. bind{x2. e_eff{ty_unit; free_op; args_cons{'x2; args_nil}; u1. e_eff{ty_unit; free_op; args_cons{'x1; args_nil}; u2. e_ret{num_z}}}}}} :: nil in list{BTerm} }
interactive q6r_uvc_par : sequent { <H> >- compatible_shapes{0; shape{par_op}; unval4{ty_cap} :: unval4{ty_cap} :: unval4{q6r_side} :: unval4{q6r_side} :: unval4{bind{x1. bind{x2. e_eff{ty_unit; free_op; args_cons{'x2; args_nil}; u1. e_eff{ty_unit; free_op; args_cons{'x1; args_nil}; u2. e_ret{num_z}}}}}} :: nil} }

(* Stepwise-computation rewrites: lfilt only at an explicit cons/nil; constructors unfolded only under unval4. *)
interactive_rw q6r_lfilt_cons : lfilt{'e; 'h :: 't} <--> ifthenelse{occ{'h; 'e}; 'h :: lfilt{'e; 't}; lfilt{'e; 't}}
interactive_rw q6r_lfilt_nil : lfilt{'e; nil} <--> nil
interactive_rw q6r_uv_eff : unval4{e_eff{'ty; 'o; 'args; x. 'e['x]}} <--> unval4{mk_term{eff_op; 'ty :: mk_term{'o; nil} :: 'args :: bind{x. 'e['x]} :: nil}}
interactive_rw q6r_uv_args : unval4{args_cons{'a; 'r}} <--> unval4{mk_term{cons_op; 'a :: 'r :: nil}}
interactive_rw q6r_uv_capv : unval4{capv{'p}} <--> unval4{mk_term{capv_op; venc{'p} :: nil}}
interactive_rw q6r_uv_tyint : unval4{ty_int} <--> unval4{mk_term{int_op; nil}}
interactive_rw q6r_uv_anil : unval4{args_nil} <--> unval4{mk_term{nil_op; nil}}

interactive q6r_bd_uv :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- 'n = bdepth{'t} in int } -->
   sequent { <H> >- 'n = bdepth{unval4{'t}} in int }

interactive q6r_args_wf : sequent { <H> >- args_cons{capv{0}; args_cons{mk_term{num_z_op; nil}; args_nil}} in BTerm }

(* Red control (i) (declared 968ccd307): tc4 refuses N2's shape after unval4 — both sides of the par name the cell 0 of Delta. *)
interactive q6r_tc :
   sequent { <H> >- tc4m{btrue; 1; 0 :: nil; unval4{q6r_cfg}} ~ inr{it} }
