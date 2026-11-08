(*
 * O95 VIR L4, the MetaPRL arm: the interleaving small-step semantics (OBJECT-L4 H3 (a); DECLARATIONS-L4 F2).
 *
 * A configuration is (e, (s, k)): e a BTerm (L4Run), s L2's Store (unchanged), k the lock table, three
 * association lists (Heap * (Heap * Heap)): fst k maps a lock id to the base of the region it guards,
 * fst (snd k) maps it to 0 (free) or 1 (held), and snd (snd k) maps it to the INVARIANT INDEX newlock was given
 * (F13, vir's (A) ruling 11-08 07:25: newlock(c, i), i a numeral naming an invariant in a table the triple is
 * parametric in; RECORDED here and READ by no step: the erasure lemmas l4succ_erase / fault4_erase say so).
 * Lock ids are never removed; a new one is lfresh (one past the largest).
 *
 * The step is a SUCCESSOR FUNCTION l4succ{c} : list{config}, one fix, one clause per form: every
 * configuration one step away, one per enabled redex (nondeterminism is the list).
 *    let x <- ret a in e2           [e2[v/x]]          (v = aeval4 a; [] if a is not a value)
 *    let x <- e1 in e2, e1 not ret  the congruence: each successor of e1, under the let
 *    par{t1; t2; e1; e2; x1, x2. e} each successor of e1 (e2 fixed), then each of e2 (e1 fixed); and when
 *                                   both sides are ret, the join e[v1/x1][v2/x2]
 *    app, if                        L1's rules, as L2 (s and k unchanged)
 *    let x <- o(args) in e (eff)    o an L2 operation: L2's effop on s, k unchanged;
 *                                   o = newlock / acquire / release: lockop on (s, k)
 *    anything else (ret included)   []
 * acquire on a HELD lock has no successor and is NOT a fault (it BLOCKS); a fault is fault4 (F2), a term
 * recursion through let and both sides of every par.  L2's step is not edited; CE (virl4_cons) relates the two.
 * reach4 is DEFINED from the successor function: l4reach{n; c} is the list of configurations n steps away.
 *)
extends Virl4_sig
extends Virl2_step

open Basic_tactics

(* The runtime lock <l>, its id, and the par former (two binder types, as let carries one). *)
define unfold_lockv : lockv{'l} <--> mk_term{lockv_op; venc{'l} :: nil}
define unfold_lockid : lockid{'c} <-->
   dest_bterm{'c; l, r. inr{it}; d, op, st.
      ifthenelse{is_same_op{'op; lockv_op};
         list_ind{'st; inr{it}; h, t, r. ifthenelse{is_num{'h}; inl{vdec{'h}}; inr{it}}}; inr{it}}}
define unfold_e_par : e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]} <-->
   mk_term{par_op; 't1 :: 't2 :: 'e1 :: 'e2 :: bind{x1. bind{x2. 'e['x1; 'x2]}} :: nil}

(* Values: a lock is one; otherwise aeval2. *)
define unfold_aeval4 : aeval4{'t} <-->
   dest_bterm{'t; l, r. inr{it}; d, op, st. ifthenelse{is_same_op{'op; lockv_op}; inl{'t}; aeval2{'t}}}

define unfold_argev4 : argev4{'al} <-->
   fix{f. lambda{al. dest_bterm{'al; l, r. inr{it}; d, c, st.
      ifthenelse{is_same_op{'c; nil_op}; inl{nil};
      ifthenelse{is_same_op{'c; cons_op};
         decide{aeval4{hd{'st}}; v. decide{'f hd{tl{'st}}; vs. inl{'v :: 'vs}; x. inr{it}}; x. inr{it}};
      inr{it}}}}}} 'al

(* The lock table. *)
define unfold_Locks : Locks <--> Heap * (Heap * Heap)
define unfold_lfresh : lfresh{'b} <--> list_ind{'b; 0; h, t, m. max{fst{'h} +@ 1; 'm}}

(* One lock operation on its argument values and (s, k): inl (the result value, (s, k')), or inr (no step). *)
define unfold_lockop : lockop{'o; 'vs; 's; 'k} <-->
   ifthenelse{is_same_op{'o; newlock_op};
      l2of{'vs; c, j. ifthenelse{is_num{'j}; decide{capbase{'c}; p. decide{lget{st_r{'s}; 'p}; n.
         inl{(lockv{lfresh{fst{'k}}}, ('s, ((lfresh{fst{'k}}, 'p) :: fst{'k},
            ((lfresh{fst{'k}}, 0) :: fst{snd{'k}}, (lfresh{fst{'k}}, vdec{'j}) :: snd{snd{'k}}))))};
         x. inr{it}}; x. inr{it}}; inr{it}}};
   ifthenelse{is_same_op{'o; acquire_op};
      l1of{'vs; l. decide{lockid{'l}; i. decide{lget{fst{'k}; 'i}; p. decide{lget{fst{snd{'k}}; 'i}; h.
         ifthenelse{beq_int{'h; 0}; inl{(capv{'p}, ('s, (fst{'k}, (lset{fst{snd{'k}}; 'i; 1}, snd{snd{'k}}))))}; inr{it}};
         x. inr{it}}; x. inr{it}}; x. inr{it}}};
   ifthenelse{is_same_op{'o; release_op};
      l2of{'vs; l, c. decide{lockid{'l}; i. decide{capbase{'c}; q. decide{lget{fst{'k}; 'i}; p.
         decide{lget{fst{snd{'k}}; 'i}; h.
            ifthenelse{band{beq_int{'h; 1}; beq_int{'p; 'q}}; inl{(a_unit, ('s, (fst{'k}, (lset{fst{snd{'k}}; 'i; 0}, snd{snd{'k}}))))}; inr{it}};
         x. inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}}};
   inr{it}}}}

define unfold_is_lockop : is_lockop{'o} <-->
   bor{is_same_op{'o; newlock_op}; bor{is_same_op{'o; acquire_op}; is_same_op{'o; release_op}}}

(* An acquire of a held lock: the one way to have no step that is not a fault. *)
define unfold_blocks4 : blocks4{'o; 'vs; 'k} <-->
   band{is_same_op{'o; acquire_op};
      l1of{'vs; l. decide{lockid{'l}; i. decide{lget{fst{snd{'k}}; 'i}; h. beq_int{'h; 1}; x. bfalse}; x. bfalse}}}

(* One effect on (s, k). *)
define unfold_effstep4 : effstep4{'o; 'vs; 'sk} <-->
   ifthenelse{is_lockop{'o}; lockop{'o; 'vs; fst{'sk}; snd{'sk}};
      decide{effop{'o; 'vs; fst{'sk}}; rs. inl{(fst{'rs}, (snd{'rs}, snd{'sk}))}; x. inr{it}}}

(* Option to list, and a map written by list_ind (no lambda). *)
define unfold_opt2l : opt2l{'x} <--> decide{'x; c. 'c :: nil; y. nil}
define unfold_lmap : lmap{'l; c. 'F['c]} <--> list_ind{'l; nil; h, t, r. 'F['h] :: 'r}
define unfold_cmap : cmap{'l; c. 'F['c]} <--> list_ind{'l; nil; h, t, r. append{'F['h]; 'r}}

(* The value a ret returns (L2's aeval2 one level up). *)
define unfold_retv4 : retv4{'e} <--> dest_bterm{'e; l, r. inr{it}; d, op, st. aeval4{hd{'st}}}

(* The join of a par whose two sides are ret: [e[v1/x1][v2/x2]], or [] if either side is not a value. *)
define unfold_join4 : join4{'e1; 'e2; 'b; 'sk} <-->
   ifthenelse{band{is_terminal{'e1}; is_terminal{'e2}};
      opt2l{decide{retv4{'e1}; v1. decide{retv4{'e2}; v2. inl{(subst{subst{'b; 'v1}; 'v2}, 'sk)}; x. inr{it}}; x. inr{it}}};
      nil}

define unfold_l4succ : l4succ{'c} <-->
   fix{f. lambda{c. spread{'c; e, sk. dest_bterm{'e; l, r. nil; d, op, st.
      ifthenelse{is_same_op{'op; let_op};
         dest_bterm{hd{tl{'st}}; l1, r1. nil; d1, op1, st1.
            ifthenelse{is_same_op{'op1; ret_op};
               opt2l{decide{aeval4{hd{'st1}}; v. inl{(subst{hd{tl{tl{'st}}}; 'v}, 'sk)}; x. inr{it}}};
               lmap{'f (hd{tl{'st}}, 'sk); c1.
                  (mk_term{let_op; hd{'st} :: fst{'c1} :: hd{tl{tl{'st}}} :: nil}, snd{'c1})}}};
      ifthenelse{is_same_op{'op; par_op};
         append{join4{hd{tl{tl{'st}}}; hd{tl{tl{tl{'st}}}}; hd{tl{tl{tl{tl{'st}}}}}; 'sk};
         append{lmap{'f (hd{tl{tl{'st}}}, 'sk); c1.
                   (mk_term{par_op; hd{'st} :: hd{tl{'st}} :: fst{'c1} :: hd{tl{tl{tl{'st}}}} :: hd{tl{tl{tl{tl{'st}}}}} :: nil},
                    snd{'c1})};
                lmap{'f (hd{tl{tl{tl{'st}}}}, 'sk); c2.
                   (mk_term{par_op; hd{'st} :: hd{tl{'st}} :: hd{tl{tl{'st}}} :: fst{'c2} :: hd{tl{tl{tl{tl{'st}}}}} :: nil},
                    snd{'c2})}}};
      ifthenelse{is_same_op{'op; app_op};
         opt2l{decide{aeval4{hd{'st}}; g. decide{aeval4{hd{tl{'st}}}; v.
            decide{app_val{'g; 'v}; e1. inl{('e1, 'sk)}; x. inr{it}}; x. inr{it}}; x. inr{it}}};
      ifthenelse{is_same_op{'op; if_op};
         opt2l{decide{aeval4{hd{'st}}; v.
            ifthenelse{is_true{'v}; inl{(hd{tl{'st}}, 'sk)};
            ifthenelse{is_false{'v}; inl{(hd{tl{tl{'st}}}, 'sk)}; inr{it}}}; x. inr{it}}};
      ifthenelse{is_same_op{'op; eff_op};
         dest_bterm{hd{tl{'st}}; l2, r2. nil; d2, o, st2.
            opt2l{decide{argev4{hd{tl{tl{'st}}}}; vs.
               decide{effstep4{'o; 'vs; 'sk}; rs. inl{(subst{hd{tl{tl{tl{'st}}}}; fst{'rs}}, snd{'rs})}; x. inr{it}};
               x. inr{it}}}};
      nil}}}}}}}}} 'c

(* A FAULT (F2): some redex is stuck for a reason other than an acquire of a held lock.  A term recursion,
 * through let's bound term and both sides of par (D10's lesson, at birth).  A ret is never a fault; a par
 * of two rets faults iff its join is stuck. *)
define unfold_fault4 : fault4{'c} <-->
   fix{g. lambda{c. spread{'c; e, sk. dest_bterm{'e; l, r. btrue; d, op, st.
      ifthenelse{is_same_op{'op; ret_op}; bfalse;
      ifthenelse{is_same_op{'op; let_op};
         ifthenelse{is_terminal{hd{tl{'st}}};
            decide{retv4{hd{tl{'st}}}; v. bfalse; x. btrue};
            'g (hd{tl{'st}}, 'sk)};
      ifthenelse{is_same_op{'op; par_op};
         ifthenelse{band{is_terminal{hd{tl{tl{'st}}}}; is_terminal{hd{tl{tl{tl{'st}}}}}};
            ifthenelse{is_nil{join4{hd{tl{tl{'st}}}; hd{tl{tl{tl{'st}}}}; hd{tl{tl{tl{tl{'st}}}}}; 'sk}}; btrue; bfalse};
            bor{band{bnot{is_terminal{hd{tl{tl{'st}}}}}; 'g (hd{tl{tl{'st}}}, 'sk)};
                band{bnot{is_terminal{hd{tl{tl{tl{'st}}}}}}; 'g (hd{tl{tl{tl{'st}}}}, 'sk)}}};
      ifthenelse{is_same_op{'op; eff_op};
         dest_bterm{hd{tl{'st}}; l2, r2. btrue; d2, o, st2.
            decide{argev4{hd{tl{tl{'st}}}}; vs.
               decide{effstep4{'o; 'vs; 'sk}; rs. bfalse; x. bnot{blocks4{'o; 'vs; snd{'sk}}}};
               x. btrue}};
      ifthenelse{is_same_op{'op; app_op};
         decide{aeval4{hd{'st}}; f. decide{aeval4{hd{tl{'st}}}; v.
            decide{app_val{'f; 'v}; e1. bfalse; x. btrue}; x. btrue}; x. btrue};
      ifthenelse{is_same_op{'op; if_op};
         decide{aeval4{hd{'st}}; v. ifthenelse{is_true{'v}; bfalse; ifthenelse{is_false{'v}; bfalse; btrue}}; x. btrue};
      btrue}}}}}}}}}} 'c

(* The configurations n steps away, and reachability. *)
define unfold_Cfg4 : Cfg4 <--> BTerm{0} * (Store * Locks)
define unfold_l4reach : l4reach{'n; 'c} <--> ind{'n; 'c :: nil; k, r. cmap{'r; c1. l4succ{'c1}}}
define unfold_reach4 : reach4{'c; 'c1} <--> (exst n: nat. mem{'c1; l4reach{'n; 'c}; Cfg4})

(* The empty lock table. *)
define unfold_lk0 : lk0 <--> (nil, (nil, nil))

(* The rules, one equation each. *)
interactive_rw step4_ret {| reduce |} : l4succ{(e_ret{'a}, 'sk)} <--> nil

interactive_rw step4_let_ret {| reduce |} :
   l4succ{(e_let{'ty; e_ret{'a}; x. 'e2['x]}, 'sk)} <-->
   opt2l{decide{aeval4{'a}; v. inl{(subst{bind{x. 'e2['x]}; 'v}, 'sk)}; x. inr{it}}}

interactive_rw step4_let_let {| reduce |} :
   l4succ{(e_let{'ty; e_let{'ty1; 'e1; y. 'e3['y]}; x. 'e2['x]}, 'sk)} <-->
   lmap{l4succ{(e_let{'ty1; 'e1; y. 'e3['y]}, 'sk)}; c1. (e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}

interactive_rw step4_let_app {| reduce |} :
   l4succ{(e_let{'ty; e_app{'a1; 'a2}; x. 'e2['x]}, 'sk)} <-->
   lmap{l4succ{(e_app{'a1; 'a2}, 'sk)}; c1. (e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}

interactive_rw step4_let_if {| reduce |} :
   l4succ{(e_let{'ty; e_if{'a; 'e1; 'e3}; x. 'e2['x]}, 'sk)} <-->
   lmap{l4succ{(e_if{'a; 'e1; 'e3}, 'sk)}; c1. (e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}

interactive_rw step4_let_eff {| reduce |} :
   l4succ{(e_let{'ty; e_eff{'ty1; 'o; 'al; y. 'e3['y]}; x. 'e2['x]}, 'sk)} <-->
   lmap{l4succ{(e_eff{'ty1; 'o; 'al; y. 'e3['y]}, 'sk)}; c1. (e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}

interactive_rw step4_let_par {| reduce |} :
   l4succ{(e_let{'ty; e_par{'t1; 't2; 'e1; 'e3; y1, y2. 'e4['y1; 'y2]}; x. 'e2['x]}, 'sk)} <-->
   lmap{l4succ{(e_par{'t1; 't2; 'e1; 'e3; y1, y2. 'e4['y1; 'y2]}, 'sk)}; c1. (e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}

interactive_rw step4_par {| reduce |} :
   l4succ{(e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]}, 'sk)} <-->
   append{join4{'e1; 'e2; bind{x1. bind{x2. 'e['x1; 'x2]}}; 'sk};
   append{lmap{l4succ{('e1, 'sk)}; c1. (e_par{'t1; 't2; fst{'c1}; 'e2; x1, x2. 'e['x1; 'x2]}, snd{'c1})};
          lmap{l4succ{('e2, 'sk)}; c2. (e_par{'t1; 't2; 'e1; fst{'c2}; x1, x2. 'e['x1; 'x2]}, snd{'c2})}}}

interactive_rw step4_app {| reduce |} :
   l4succ{(e_app{'a1; 'a2}, 'sk)} <-->
   opt2l{decide{aeval4{'a1}; g. decide{aeval4{'a2}; v. decide{app_val{'g; 'v}; e1. inl{('e1, 'sk)}; x. inr{it}}; x. inr{it}}; x. inr{it}}}

interactive_rw step4_if {| reduce |} :
   l4succ{(e_if{'a; 'e1; 'e2}, 'sk)} <-->
   opt2l{decide{aeval4{'a}; v. ifthenelse{is_true{'v}; inl{('e1, 'sk)}; ifthenelse{is_false{'v}; inl{('e2, 'sk)}; inr{it}}}; x. inr{it}}}

interactive_rw step4_eff {| reduce |} :
   ('o in Operator) -->
   l4succ{(e_eff{'ty; 'o; 'al; x. 'e['x]}, 'sk)} <-->
   opt2l{decide{argev4{'al}; vs. decide{effstep4{'o; 'vs; 'sk}; rs. inl{(subst{bind{x. 'e['x]}; fst{'rs}}, snd{'rs})}; x. inr{it}}; x. inr{it}}}

(* aeval4 on the two runtime values and the unit; every other atom is aeval2's. *)
interactive_rw aeval4_lockv {| reduce |} : aeval4{lockv{'l}} <--> inl{lockv{'l}}
interactive_rw aeval4_capv {| reduce |} : aeval4{capv{'p}} <--> inl{capv{'p}}
interactive_rw aeval4_unit {| reduce |} : aeval4{a_unit} <--> inl{a_unit}
interactive_rw retv4_ret {| reduce |} : retv4{e_ret{'a}} <--> aeval4{'a}
interactive_rw aeval4_true {| reduce |} : aeval4{a_true} <--> aeval2{a_true}
interactive_rw aeval4_false {| reduce |} : aeval4{a_false} <--> aeval2{a_false}
interactive_rw aeval4_num_z {| reduce |} : aeval4{num_z} <--> aeval2{num_z}
interactive_rw aeval4_num_b0 {| reduce |} : aeval4{num_b0{'n}} <--> aeval2{num_b0{'n}}
interactive_rw aeval4_num_b1 {| reduce |} : aeval4{num_b1{'n}} <--> aeval2{num_b1{'n}}
interactive_rw aeval4_num_neg {| reduce |} : aeval4{num_neg{'n}} <--> aeval2{num_neg{'n}}
interactive_rw aeval4_lam {| reduce |} : aeval4{a_lam{'ty; x. 'e['x]}} <--> aeval2{a_lam{'ty; x. 'e['x]}}
interactive_rw aeval4_fix {| reduce |} : aeval4{a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}} <--> aeval2{a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}}
interactive_rw aeval4_prim {| reduce |} : aeval4{a_prim{'p; 'al}} <--> aeval2{a_prim{'p; 'al}}
interactive_rw lockid_lockv {| reduce |} : ('l in int) --> lockid{lockv{'l}} <--> inl{'l}

interactive_rw argev4_nil {| reduce |} : argev4{args_nil} <--> inl{nil}
interactive_rw argev4_cons {| reduce |} :
   argev4{args_cons{'a; 'r}} <--> decide{aeval4{'a}; v. decide{argev4{'r}; vs. inl{'v :: 'vs}; x. inr{it}}; x. inr{it}}

(* The three lock operations, one equation each (inputs section 2). *)
interactive_rw lockop_newlock {| reduce |} :
   ('p in int) -->
   lockop{newlock_op; capv{'p} :: 'j :: nil; 's; 'k} <-->
   ifthenelse{is_num{'j}; decide{lget{st_r{'s}; 'p}; n.
      inl{(lockv{lfresh{fst{'k}}}, ('s, ((lfresh{fst{'k}}, 'p) :: fst{'k},
         ((lfresh{fst{'k}}, 0) :: fst{snd{'k}}, (lfresh{fst{'k}}, vdec{'j}) :: snd{snd{'k}}))))}; x. inr{it}}; inr{it}}

interactive_rw lockop_acquire {| reduce |} :
   ('i in int) -->
   lockop{acquire_op; lockv{'i} :: nil; 's; 'k} <-->
   decide{lget{fst{'k}; 'i}; p. decide{lget{fst{snd{'k}}; 'i}; h.
      ifthenelse{beq_int{'h; 0}; inl{(capv{'p}, ('s, (fst{'k}, (lset{fst{snd{'k}}; 'i; 1}, snd{snd{'k}}))))}; inr{it}}; x. inr{it}}; x. inr{it}}

interactive_rw lockop_release {| reduce |} :
   ('i in int) --> ('q in int) -->
   lockop{release_op; lockv{'i} :: capv{'q} :: nil; 's; 'k} <-->
   decide{lget{fst{'k}; 'i}; p. decide{lget{fst{snd{'k}}; 'i}; h.
      ifthenelse{band{beq_int{'h; 1}; beq_int{'p; 'q}}; inl{(a_unit, ('s, (fst{'k}, (lset{fst{snd{'k}}; 'i; 0}, snd{snd{'k}}))))}; inr{it}};
      x. inr{it}}; x. inr{it}}

(* effstep4: a lock operation goes to lockop; an L2 operation is L2's effop on the store, the lock table kept. *)
interactive_rw effstep4_newlock {| reduce |} : effstep4{newlock_op; 'vs; 'sk} <--> lockop{newlock_op; 'vs; fst{'sk}; snd{'sk}}
interactive_rw effstep4_acquire {| reduce |} : effstep4{acquire_op; 'vs; 'sk} <--> lockop{acquire_op; 'vs; fst{'sk}; snd{'sk}}
interactive_rw effstep4_release {| reduce |} : effstep4{release_op; 'vs; 'sk} <--> lockop{release_op; 'vs; fst{'sk}; snd{'sk}}
interactive_rw effstep4_alloc {| reduce |} :
   effstep4{alloc_op; 'vs; 'sk} <--> decide{effop{alloc_op; 'vs; fst{'sk}}; rs. inl{(fst{'rs}, (snd{'rs}, snd{'sk}))}; x. inr{it}}
interactive_rw effstep4_load {| reduce |} :
   effstep4{load_op; 'vs; 'sk} <--> decide{effop{load_op; 'vs; fst{'sk}}; rs. inl{(fst{'rs}, (snd{'rs}, snd{'sk}))}; x. inr{it}}
interactive_rw effstep4_store {| reduce |} :
   effstep4{store_op; 'vs; 'sk} <--> decide{effop{store_op; 'vs; fst{'sk}}; rs. inl{(fst{'rs}, (snd{'rs}, snd{'sk}))}; x. inr{it}}
interactive_rw effstep4_free {| reduce |} :
   effstep4{free_op; 'vs; 'sk} <--> decide{effop{free_op; 'vs; fst{'sk}}; rs. inl{(fst{'rs}, (snd{'rs}, snd{'sk}))}; x. inr{it}}

(* fault4, one equation per form. *)
interactive_rw fault4_ret {| reduce |} : fault4{(e_ret{'a}, 'sk)} <--> bfalse

interactive_rw fault4_let_ret {| reduce |} :
   fault4{(e_let{'ty; e_ret{'a}; x. 'e2['x]}, 'sk)} <--> decide{aeval4{'a}; v. bfalse; x. btrue}

interactive_rw fault4_let_let {| reduce |} :
   fault4{(e_let{'ty; e_let{'ty1; 'e1; y. 'e3['y]}; x. 'e2['x]}, 'sk)} <--> fault4{(e_let{'ty1; 'e1; y. 'e3['y]}, 'sk)}

interactive_rw fault4_let_app {| reduce |} :
   fault4{(e_let{'ty; e_app{'a1; 'a2}; x. 'e2['x]}, 'sk)} <--> fault4{(e_app{'a1; 'a2}, 'sk)}

interactive_rw fault4_let_if {| reduce |} :
   fault4{(e_let{'ty; e_if{'a; 'e1; 'e3}; x. 'e2['x]}, 'sk)} <--> fault4{(e_if{'a; 'e1; 'e3}, 'sk)}

interactive_rw fault4_let_eff {| reduce |} :
   ('o in Operator) -->
   fault4{(e_let{'ty; e_eff{'ty1; 'o; 'al; y. 'e3['y]}; x. 'e2['x]}, 'sk)} <--> fault4{(e_eff{'ty1; 'o; 'al; y. 'e3['y]}, 'sk)}

interactive_rw fault4_let_par {| reduce |} :
   fault4{(e_let{'ty; e_par{'t1; 't2; 'e1; 'e3; y1, y2. 'e4['y1; 'y2]}; x. 'e2['x]}, 'sk)} <-->
   fault4{(e_par{'t1; 't2; 'e1; 'e3; y1, y2. 'e4['y1; 'y2]}, 'sk)}

interactive_rw fault4_par {| reduce |} :
   fault4{(e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]}, 'sk)} <-->
   ifthenelse{band{is_terminal{'e1}; is_terminal{'e2}};
      ifthenelse{is_nil{join4{'e1; 'e2; bind{x1. bind{x2. 'e['x1; 'x2]}}; 'sk}}; btrue; bfalse};
      bor{band{bnot{is_terminal{'e1}}; fault4{('e1, 'sk)}}; band{bnot{is_terminal{'e2}}; fault4{('e2, 'sk)}}}}

interactive_rw fault4_eff {| reduce |} :
   ('o in Operator) -->
   fault4{(e_eff{'ty; 'o; 'al; x. 'e['x]}, 'sk)} <-->
   decide{argev4{'al}; vs. decide{effstep4{'o; 'vs; 'sk}; rs. bfalse; x. bnot{blocks4{'o; 'vs; snd{'sk}}}}; x. btrue}

interactive_rw fault4_app {| reduce |} :
   fault4{(e_app{'a1; 'a2}, 'sk)} <-->
   decide{aeval4{'a1}; f. decide{aeval4{'a2}; v. decide{app_val{'f; 'v}; e1. bfalse; x. btrue}; x. btrue}; x. btrue}
interactive_rw fault4_if {| reduce |} :
   fault4{(e_if{'a; 'e1; 'e2}, 'sk)} <-->
   decide{aeval4{'a}; v. ifthenelse{is_true{'v}; bfalse; ifthenelse{is_false{'v}; bfalse; btrue}}; x. btrue}

(* Trace tests (types are carried, not read, by the step), as virl2_step's l2t1..l2t3:
 *    l4t1  c <- alloc(1); l <- newlock(c, 0); d <- acquire(l); d2 <- acquire(l); ret 0
 *          after 3 steps it BLOCKS: not terminal, no successor, not a fault
 *    l4t2  the same with release(l, d) before the second acquire: after 5 steps it is terminal (l4t1's red control)
 *    l4t3  par{ret 1; ret 2; x1, x2. ret x2}: one step, the join, to a single terminal
 *    l4t4  par{(let x <- ret 1 in ret x); (let y <- ret 2 in ret y); x1, x2. ret x2}: two interleavings, so
 *          three steps reach exactly two configurations *)
define unfold_l4blk : l4blk{'c} <--> band{bnot{is_terminal{fst{'c}}}; band{is_nil{l4succ{'c}}; bnot{fault4{'c}}}}
define unfold_l4t1 : l4t1 <-->
   e_eff{ty_int; alloc_op; args_cons{lit1; args_nil}; c.
   e_eff{ty_int; newlock_op; args_cons{'c; args_cons{lit0; args_nil}}; l.
   e_eff{ty_int; acquire_op; args_cons{'l; args_nil}; d.
   e_eff{ty_int; acquire_op; args_cons{'l; args_nil}; d2. e_ret{lit0}}}}}
define unfold_l4t2 : l4t2 <-->
   e_eff{ty_int; alloc_op; args_cons{lit1; args_nil}; c.
   e_eff{ty_int; newlock_op; args_cons{'c; args_cons{lit0; args_nil}}; l.
   e_eff{ty_int; acquire_op; args_cons{'l; args_nil}; d.
   e_eff{ty_int; release_op; args_cons{'l; args_cons{'d; args_nil}}; u.
   e_eff{ty_int; acquire_op; args_cons{'l; args_nil}; d2. e_ret{lit0}}}}}}
define unfold_l4t3 : l4t3 <--> e_par{ty_int; ty_int; e_ret{lit1}; e_ret{lit2}; x1, x2. e_ret{'x2}}
define unfold_l4t4 : l4t4 <-->
   e_par{ty_int; ty_int; e_let{ty_int; e_ret{lit1}; x. e_ret{'x}}; e_let{ty_int; e_ret{lit2}; y. e_ret{'y}}; x1, x2. e_ret{'x2}}

interactive_rw l4t1_blocks : list_ind{l4reach{3; (l4t1, (st0, lk0))}; bfalse; h, t, r. l4blk{'h}} <--> btrue
interactive_rw l4t2_ends : list_ind{l4reach{5; (l4t2, (st0, lk0))}; bfalse; h, t, r. is_terminal{fst{'h}}} <--> btrue
interactive_rw l4t3_join : list_ind{l4reach{1; (l4t3, (st0, lk0))}; bfalse; h, t, r. band{is_terminal{fst{'h}}; is_nil{'t}}} <--> btrue
interactive_rw l4t4_two : length{l4reach{3; (l4t4, (st0, lk0))}} <--> 2
