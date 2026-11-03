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
define unfold_capbase : capbase{'c} <-->
   dest_bterm{'c; l, r. inr{it}; d, op, st.
      ifthenelse{is_same_op{'op; capv_op}; ifthenelse{is_num{hd{'st}}; inl{vdec{hd{'st}}}; inr{it}}; inr{it}}}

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

(* One O2 operation on its argument values: inl (the result value, the new store), or inr. *)
define unfold_effop : effop{'o; 'vs; 's} <-->
   ifthenelse{is_same_op{'o; alloc_op};
      ifthenelse{beq_int{length{'vs}; 1}; ifthenelse{is_num{hd{'vs}};
         decide{st_alloc{vdec{hd{'vs}}; 's}; r. inl{(capv{fst{'r}}, snd{'r})}; x. inr{it}}; inr{it}}; inr{it}};
   ifthenelse{is_same_op{'o; load_op};
      ifthenelse{beq_int{length{'vs}; 2}; ifthenelse{is_num{hd{tl{'vs}}};
         decide{capbase{hd{'vs}}; p. decide{st_load{'p; vdec{hd{tl{'vs}}}; 's}; r. inl{(venc{fst{'r}}, snd{'r})}; x. inr{it}};
            x. inr{it}}; inr{it}}; inr{it}};
   ifthenelse{is_same_op{'o; store_op};
      ifthenelse{beq_int{length{'vs}; 3}; ifthenelse{band{is_num{hd{tl{'vs}}}; is_num{hd{tl{tl{'vs}}}}};
         decide{capbase{hd{'vs}}; p.
            decide{st_store{'p; vdec{hd{tl{'vs}}}; vdec{hd{tl{tl{'vs}}}}; 's}; r. inl{(capv{fst{'r}}, snd{'r})}; x. inr{it}};
            x. inr{it}}; inr{it}}; inr{it}};
   ifthenelse{is_same_op{'o; free_op};
      ifthenelse{beq_int{length{'vs}; 1};
         decide{capbase{hd{'vs}}; p. decide{st_free{'p; 's}; r. inl{(a_unit, snd{'r})}; x. inr{it}}; x. inr{it}}; inr{it}};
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

define unfold_reach : reach{'c; 'c1} <--> (exst n: nat. l2iter{'n; 'c} = inl{'c1} in (BTerm * Store) + unit)
