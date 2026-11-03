(*
 * O95 VIR L2, the MetaPRL arm: the small-step semantics on configurations (OBJECT-L2 s3; DECLARATIONS-L2 D2).
 *
 * A configuration is a pair (e, s), e a BTerm (L2Run), s a Store (virl2_store).  The step is a TOTAL FUNCTION
 * l2step{c} : (BTerm * Store) + unit (inr = no step), one fix, one clause per form, in the style of l1step:
 *    let x <- ret a in e2          e2[v/x], s unchanged (v = aeval2 a)
 *    let x <- e1 in e2, e1 not ret  the congruence: step (e1, s) to (e1', s'), giving (let x <- e1' in e2, s')
 *    app a1 a2                     L1's app_val, s unchanged
 *    if a e1 e2                    L1's rule, s unchanged
 *    let x <- o(args) in e (e_eff) the args evaluated left to right; o in O2 by D1's operation:
 *        alloc(n)       st_alloc{n; s} = inl (p, s')      e[<p>/x], s'
 *        load(<p>, i)   st_load{p; i; s} = inl (v, s')    e[v/x], s'   (s' = s)
 *        store(<p>,i,v) st_store{p; i; v; s} = inl (p, s') e[<p>/x], s' (the cap is returned)
 *        free(<p>)      st_free{p; s} = inl (_, s')       e[()/x], s'
 *      any other operator, arity, or argument kind: no step.
 * L1's aeval is not edited: aeval2 adds the two L2 constants, () and <p>, as values and is aeval otherwise.
 * A FAULT is a non-terminal configuration with no step.  -->2* is DEFINED: l2iter{n; c} (n steps, stopping at a
 * terminal) and reach{c; c1} = exists n:nat. l2iter{n; c} = inl{c1}.
 *)
extends Virl2_store
extends Virl1_step

open Basic_tactics

(* The runtime capability <p> (one child: the numeral for p), the unit constant, and a capability's base. *)
define unfold_capv : capv{'p} <--> mk_term{capv_op; venc{'p} :: nil}
define unfold_a_unit : a_unit <--> mk_term{unit_val_op; nil}
(* (by list_ind on the children, not hd, so it is total on BTerm with no shape argument) *)
define unfold_capbase : capbase{'c} <-->
   dest_bterm{'c; l, r. inr{it}; d, op, st.
      ifthenelse{is_same_op{'op; capv_op};
         list_ind{'st; inr{it}; h, t, r. ifthenelse{is_num{'h}; inl{vdec{'h}}; inr{it}}}; inr{it}}}

define unfold_aeval2 : aeval2{'t} <-->
   dest_bterm{'t; l, r. inr{it}; d, op, st.
      ifthenelse{is_same_op{'op; unit_val_op}; inl{'t};
      ifthenelse{is_same_op{'op; capv_op}; inl{'t}; aeval{'t}}}}

(* The values of an argument list (al) args_cons{a1; ... args_nil}, left to right. *)
define unfold_argev : argev{'al} <-->
   fix{f. lambda{al. dest_bterm{'al; l, r. inr{it}; d, c, st.
      ifthenelse{is_same_op{'c; nil_op}; inl{nil};
      ifthenelse{is_same_op{'c; cons_op};
         decide{aeval2{hd{'st}}; v. decide{'f hd{tl{'st}}; vs. inl{'v :: 'vs}; x. inr{it}}; x. inr{it}};
      inr{it}}}}}} 'al

(* Exact-arity matches on a list, total (by list_ind, never hd): [a] / [a; b] / [a; b; c], else inr. *)
define unfold_l1of : l1of{'vs; a. 'F['a]} <--> list_ind{'vs; inr{it}; h, t, r. list_ind{'t; 'F['h]; h2, t2, r2. inr{it}}}
define unfold_l2of : l2of{'vs; a, b. 'F['a; 'b]} <--> list_ind{'vs; inr{it}; h, t, r. l1of{'t; b. 'F['h; 'b]}}
define unfold_l3of : l3of{'vs; a, b, c. 'F['a; 'b; 'c]} <--> list_ind{'vs; inr{it}; h, t, r. l2of{'t; b, c. 'F['h; 'b; 'c]}}

(* One O2 operation on its argument values: inl (the result value, the new store), or inr. *)
define unfold_effop : effop{'o; 'vs; 's} <-->
   ifthenelse{is_same_op{'o; alloc_op};
      l1of{'vs; n. ifthenelse{is_num{'n};
         decide{st_alloc{vdec{'n}; 's}; r. inl{(capv{fst{'r}}, snd{'r})}; x. inr{it}}; inr{it}}};
   ifthenelse{is_same_op{'o; load_op};
      l2of{'vs; c, i. ifthenelse{is_num{'i};
         decide{capbase{'c}; p. decide{st_load{'p; vdec{'i}; 's}; r. inl{(venc{fst{'r}}, snd{'r})}; x. inr{it}}; x. inr{it}};
         inr{it}}};
   ifthenelse{is_same_op{'o; store_op};
      l3of{'vs; c, i, v. ifthenelse{band{is_num{'i}; is_num{'v}};
         decide{capbase{'c}; p. decide{st_store{'p; vdec{'i}; vdec{'v}; 's}; r. inl{(capv{fst{'r}}, snd{'r})}; x. inr{it}};
            x. inr{it}}; inr{it}}};
   ifthenelse{is_same_op{'o; free_op};
      l1of{'vs; c. decide{capbase{'c}; p. decide{st_free{'p; 's}; r. inl{(a_unit, snd{'r})}; x. inr{it}}; x. inr{it}}};
   inr{it}}}}}

define unfold_l2step : l2step{'c} <-->
   fix{s. lambda{c. spread{'c; e, sg. dest_bterm{'e; l, r. inr{it}; d, op, st.
      ifthenelse{is_same_op{'op; let_op};
         dest_bterm{hd{tl{'st}}; l1, r1. inr{it}; d1, op1, st1.
            ifthenelse{is_same_op{'op1; ret_op};
               decide{aeval2{hd{'st1}}; v. inl{(subst{hd{tl{tl{'st}}}; 'v}, 'sg)}; x. inr{it}};
               decide{'s (hd{tl{'st}}, 'sg); c1.
                  inl{(mk_term{let_op; hd{'st} :: fst{'c1} :: hd{tl{tl{'st}}} :: nil}, snd{'c1})}; x. inr{it}}}};
      ifthenelse{is_same_op{'op; app_op};
         decide{aeval2{hd{'st}}; f. decide{aeval2{hd{tl{'st}}}; v.
            decide{app_val{'f; 'v}; e1. inl{('e1, 'sg)}; x. inr{it}}; x. inr{it}}; x. inr{it}};
      ifthenelse{is_same_op{'op; if_op};
         decide{aeval2{hd{'st}}; v.
            ifthenelse{is_true{'v}; inl{(hd{tl{'st}}, 'sg)};
            ifthenelse{is_false{'v}; inl{(hd{tl{tl{'st}}}, 'sg)}; inr{it}}}; x. inr{it}};
      ifthenelse{is_same_op{'op; eff_op};
         dest_bterm{hd{tl{'st}}; l2, r2. inr{it}; d2, o, st2.
            decide{argev{hd{tl{tl{'st}}}}; vs.
               decide{effop{'o; 'vs; 'sg}; rs. inl{(subst{hd{tl{tl{tl{'st}}}}; fst{'rs}}, snd{'rs})}; x. inr{it}};
            x. inr{it}}};
      inr{it}}}}}}}}} 'c

(* n steps from c, stopping at a terminal; reachability; a fault. *)
define unfold_l2iter : l2iter{'n; 'c} <-->
   ind{'n; inl{'c}; k, r. decide{'r; c1. ifthenelse{is_terminal{fst{'c1}}; inl{'c1}; l2step{'c1}}; x. inr{it}}}

define unfold_is_fault : is_fault{'c} <-->
   band{bnot{is_terminal{fst{'c}}}; decide{l2step{'c}; c1. bfalse; x. btrue}}

define unfold_reach : reach{'c; 'c1} <--> (exst n: nat. l2iter{'n; 'c} = inl{'c1} in (BTerm{0} * Store) + unit)

(* The empty store, and the value an n-step run returns. *)
define unfold_st0 : st0 <--> (nil, nil)
define unfold_l2run : l2run{'n; 'c} <-->
   decide{l2iter{'n; 'c}; c1. dest_bterm{fst{'c1}; l, r. inr{it}; d, op, st.
      ifthenelse{is_same_op{'op; ret_op}; aeval2{hd{'st}}; inr{it}}}; x. inr{it}}

(* A trace test pinning the four operations together (types are carried, not read, by the step):
 *    c <- alloc(1); c2 <- store(c, 0, 7); v <- load(c2, 0); u <- free(c2); ret v      returns 7 from st0. *)
define unfold_l2t1 : l2t1 <-->
   e_eff{ty_int; alloc_op; args_cons{lit1; args_nil}; c.
   e_eff{ty_int; store_op; args_cons{'c; args_cons{lit0; args_cons{lit7; args_nil}}}; c2.
   e_eff{ty_int; load_op; args_cons{'c2; args_cons{lit0; args_nil}}; v.
   e_eff{ty_int; free_op; args_cons{'c2; args_nil}; u. e_ret{'v}}}}}

(* Two FAULT traces: a load one past the region's end, and alloc(0) (L2-E2); each run is stuck, so it returns inr. *)
define unfold_l2t2 : l2t2 <-->
   e_eff{ty_int; alloc_op; args_cons{lit1; args_nil}; c.
   e_eff{ty_int; load_op; args_cons{'c; args_cons{lit1; args_nil}}; v. e_ret{'v}}}
define unfold_l2t3 : l2t3 <--> e_eff{ty_int; alloc_op; args_cons{lit0; args_nil}; c. e_ret{lit0}}

(* The rules, one equation each (OBJECT-L2 s3). *)
interactive_rw step2_ret {| reduce |} : l2step{(e_ret{'a}, 's)} <--> inr{it}

interactive_rw step2_let_ret {| reduce |} :
   l2step{(e_let{'ty; e_ret{'a}; x. 'e2['x]}, 's)} <-->
   decide{aeval2{'a}; v. inl{(subst{bind{x. 'e2['x]}; 'v}, 's)}; x. inr{it}}

interactive_rw step2_let_let {| reduce |} :
   l2step{(e_let{'ty; e_let{'ty1; 'e1; y. 'e3['y]}; x. 'e2['x]}, 's)} <-->
   decide{l2step{(e_let{'ty1; 'e1; y. 'e3['y]}, 's)}; c1. inl{(e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}; x. inr{it}}

interactive_rw step2_let_app {| reduce |} :
   l2step{(e_let{'ty; e_app{'a1; 'a2}; x. 'e2['x]}, 's)} <-->
   decide{l2step{(e_app{'a1; 'a2}, 's)}; c1. inl{(e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}; x. inr{it}}

interactive_rw step2_let_if {| reduce |} :
   l2step{(e_let{'ty; e_if{'a; 'e1; 'e3}; x. 'e2['x]}, 's)} <-->
   decide{l2step{(e_if{'a; 'e1; 'e3}, 's)}; c1. inl{(e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}; x. inr{it}}

interactive_rw step2_let_eff {| reduce |} :
   l2step{(e_let{'ty; e_eff{'ty1; 'o; 'al; y. 'e3['y]}; x. 'e2['x]}, 's)} <-->
   decide{l2step{(e_eff{'ty1; 'o; 'al; y. 'e3['y]}, 's)}; c1. inl{(e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}; x. inr{it}}

interactive_rw step2_app {| reduce |} :
   l2step{(e_app{'a1; 'a2}, 's)} <-->
   decide{aeval2{'a1}; f. decide{aeval2{'a2}; v. decide{app_val{'f; 'v}; e1. inl{('e1, 's)}; x. inr{it}}; x. inr{it}}; x. inr{it}}

interactive_rw step2_if {| reduce |} :
   l2step{(e_if{'a; 'e1; 'e2}, 's)} <-->
   decide{aeval2{'a}; v. ifthenelse{is_true{'v}; inl{('e1, 's)}; ifthenelse{is_false{'v}; inl{('e2, 's)}; inr{it}}}; x. inr{it}}

interactive_rw step2_eff {| reduce |} :
   ('o in Operator) -->
   l2step{(e_eff{'ty; 'o; 'al; x. 'e['x]}, 's)} <-->
   decide{argev{'al}; vs. decide{effop{'o; 'vs; 's}; rs. inl{(subst{bind{x. 'e['x]}; fst{'rs}}, snd{'rs})}; x. inr{it}}; x. inr{it}}

(* aeval2 on each atom form. *)
interactive_rw aeval2_unit {| reduce |} : aeval2{a_unit} <--> inl{a_unit}
interactive_rw aeval2_capv {| reduce |} : aeval2{capv{'p}} <--> inl{capv{'p}}
interactive_rw aeval2_true {| reduce |} : aeval2{a_true} <--> aeval{a_true}
interactive_rw aeval2_false {| reduce |} : aeval2{a_false} <--> aeval{a_false}
interactive_rw aeval2_num_z {| reduce |} : aeval2{num_z} <--> aeval{num_z}
interactive_rw aeval2_num_b0 {| reduce |} : aeval2{num_b0{'n}} <--> aeval{num_b0{'n}}
interactive_rw aeval2_num_b1 {| reduce |} : aeval2{num_b1{'n}} <--> aeval{num_b1{'n}}
interactive_rw aeval2_num_neg {| reduce |} : aeval2{num_neg{'n}} <--> aeval{num_neg{'n}}
interactive_rw aeval2_lam {| reduce |} : aeval2{a_lam{'ty; x. 'e['x]}} <--> aeval{a_lam{'ty; x. 'e['x]}}
interactive_rw aeval2_fix {| reduce |} : aeval2{a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}} <--> aeval{a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}}
interactive_rw aeval2_prim {| reduce |} : aeval2{a_prim{'p; 'al}} <--> aeval{a_prim{'p; 'al}}

(* aeval2 on an encoded integer (L1's aeval_vencn / aeval_venc, one level up), and a capability's base. *)
interactive_rw aeval2_vencn : ('n in nat) --> aeval2{vencn{'n}} <--> inl{vencn{'n}}
interactive_rw aeval2_venc {| reduce |} : ('i in int) --> aeval2{venc{'i}} <--> inl{venc{'i}}
interactive_rw capbase_capv {| reduce |} : ('p in int) --> capbase{capv{'p}} <--> inl{'p}

(* The argument list. *)
interactive_rw argev_nil {| reduce |} : argev{args_nil} <--> inl{nil}
interactive_rw argev_cons {| reduce |} :
   argev{args_cons{'a; 'r}} <--> decide{aeval2{'a}; v. decide{argev{'r}; vs. inl{'v :: 'vs}; x. inr{it}}; x. inr{it}}

interactive_rw is_terminal2_eff {| reduce |} : ('o in Operator) --> is_terminal{e_eff{'ty; 'o; 'al; x. 'e['x]}} <--> bfalse

interactive_rw l2t1_run : l2run{6; (l2t1, st0)} <--> inl{venc{7}}
interactive_rw l2t2_run : l2run{6; (l2t2, st0)} <--> inr{it}
interactive_rw l2t3_run : l2run{6; (l2t3, st0)} <--> inr{it}
